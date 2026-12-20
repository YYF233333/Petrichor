// Loads the checker's shared library as the extension will and checks each
// file on the main thread and on a thread of 8 MiB, the stack of the editor's
// main thread. Each verdict must equal the expected one.
//   host <library> <expected verdict> <file>...
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#ifdef _WIN32
#include <windows.h>
#define LOAD(p) (void *)LoadLibraryA(p)
#define SYM(l, n) (void *)GetProcAddress((HMODULE)(l), n)
#else
#include <dlfcn.h>
#include <pthread.h>
#define LOAD(p) dlopen(p, RTLD_NOW | RTLD_LOCAL)
#define SYM(l, n) dlsym(l, n)
#endif

static int (*ck_init)(void);
static void (*ck_thread_enter)(void), (*ck_thread_exit)(void);
static uint32_t (*ck_check)(const uint8_t *, size_t);
static uint8_t *text;
static size_t size;
static uint32_t verdict;

static void check(void) {
	verdict = ck_check(text, size);
}

static void check_on_thread(void) {
	ck_thread_enter();
	check();
	ck_thread_exit();
}

#ifdef _WIN32
static DWORD WINAPI thread_main(void *arg) {
	(void)arg;
	check_on_thread();
	return 0;
}
static void on_thread(void) {
	HANDLE t = CreateThread(NULL, 8 << 20, thread_main, NULL, STACK_SIZE_PARAM_IS_A_RESERVATION, NULL);
	WaitForSingleObject(t, INFINITE);
	CloseHandle(t);
}
#else
static void *thread_main(void *arg) {
	(void)arg;
	check_on_thread();
	return NULL;
}
static void on_thread(void) {
	pthread_attr_t a;
	pthread_t t;
	pthread_attr_init(&a);
	pthread_attr_setstacksize(&a, 8 << 20);
	pthread_create(&t, &a, thread_main, NULL);
	pthread_join(t, NULL);
}
#endif

int main(int argc, char **argv) {
	if (argc < 4) {
		fprintf(stderr, "usage: host <library> <expected verdict> <file>...\n");
		return 2;
	}
	void *lib = LOAD(argv[1]);
	if (!lib) {
		fprintf(stderr, "cannot load %s\n", argv[1]);
		return 2;
	}
	ck_init = (int (*)(void))SYM(lib, "ck_init");
	ck_thread_enter = (void (*)(void))SYM(lib, "ck_thread_enter");
	ck_thread_exit = (void (*)(void))SYM(lib, "ck_thread_exit");
	ck_check = (uint32_t (*)(const uint8_t *, size_t))SYM(lib, "ck_check");
	if (!ck_init || !ck_thread_enter || !ck_thread_exit || !ck_check || ck_init()) {
		fprintf(stderr, "cannot initialize %s\n", argv[1]);
		return 2;
	}
	uint32_t expected = (uint32_t)atoi(argv[2]);
	int failed = 0;
	for (int i = 3; i < argc; i++) {
		FILE *f = fopen(argv[i], "rb");
		if (!f) {
			fprintf(stderr, "cannot read %s\n", argv[i]);
			return 2;
		}
		fseek(f, 0, SEEK_END);
		size = (size_t)ftell(f);
		fseek(f, 0, SEEK_SET);
		text = malloc(size ? size : 1);
		size = fread(text, 1, size, f);
		fclose(f);
		check();
		uint32_t main_verdict = verdict;
		verdict = 99;
		on_thread();
		int ok = main_verdict == expected && verdict == expected;
		failed += !ok;
		printf("%s %s: %u on the main thread, %u on a thread\n", ok ? "ok  " : "FAIL", argv[i], main_verdict, verdict);
		free(text);
	}
	printf("%d/%d as expected\n", argc - 3 - failed, argc - 3);
	return failed != 0;
}
