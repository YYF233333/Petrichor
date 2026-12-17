#include "compiler/base/stack.h"

#include <climits>
#include <cstdint>

#ifdef _WIN32
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#ifndef NOMINMAX
#define NOMINMAX
#endif
#include <windows.h>

#include <process.h>
#else
#include <limits.h>
#include <pthread.h>
#include <unistd.h>
#endif

namespace petrichor::compiler::base {

namespace {

struct Start {
	void (*work)(void *p_context);
	void *context;
};

#ifdef _WIN32
unsigned __stdcall run(void *p_start) {
	const Start *start = static_cast<const Start *>(p_start);
	start->work(start->context);
	return 0;
}
#else
void *run(void *p_start) {
	const Start *start = static_cast<const Start *>(p_start);
	start->work(start->context);
	return nullptr;
}
#endif

} // namespace

bool run_on_stack(size_t p_stack_bytes, void (*p_work)(void *p_context), void *p_context) {
	Start start = { p_work, p_context };
#ifdef _WIN32
	if (p_stack_bytes > UINT_MAX) {
		return false;
	}
	const uintptr_t thread = _beginthreadex(nullptr, unsigned(p_stack_bytes), run, &start, STACK_SIZE_PARAM_IS_A_RESERVATION, nullptr);
	if (thread == 0) {
		return false;
	}
	WaitForSingleObject(reinterpret_cast<HANDLE>(thread), INFINITE);
	CloseHandle(reinterpret_cast<HANDLE>(thread));
	return true;
#else
	// macOS takes only whole pages.
	const size_t page = size_t(sysconf(_SC_PAGESIZE));
	size_t size = p_stack_bytes;
#ifdef PTHREAD_STACK_MIN
	if (size < size_t(PTHREAD_STACK_MIN)) {
		size = size_t(PTHREAD_STACK_MIN);
	}
#endif
	if (size > SIZE_MAX - page) {
		return false;
	}
	size = (size + page - 1) / page * page;
	pthread_attr_t attributes;
	if (pthread_attr_init(&attributes) != 0) {
		return false;
	}
	pthread_t thread;
	const bool made = pthread_attr_setstacksize(&attributes, size) == 0 && pthread_create(&thread, &attributes, run, &start) == 0;
	pthread_attr_destroy(&attributes);
	if (made) {
		pthread_join(thread, nullptr);
	}
	return made;
#endif
}

} // namespace petrichor::compiler::base
