// The C interface of the checker's shared library, for a host that does not
// see lean.h, initialized as Lean's FFI guide does (doc/dev/ffi.md).
#include <lean/lean.h>
#include <string.h>

#ifdef _WIN32
#define API __declspec(dllexport)
#else
#define API __attribute__((visibility("default")))
#endif

// The initializer that Lean names for Embed, which build.sh reads from Embed.c.
lean_object *EMBED_INIT(uint8_t builtin);
uint32_t corek_check_text(lean_obj_arg text);
void lean_initialize_runtime_module(void);
void lean_initialize_thread(void);
void lean_finalize_thread(void);

API int ck_init(void) {
	lean_initialize_runtime_module();
	lean_object *r = EMBED_INIT(1);
	if (!lean_io_result_is_ok(r)) {
		lean_io_result_show_error(r);
		lean_dec(r);
		return 1;
	}
	lean_dec_ref(r);
	lean_io_mark_end_initialization();
	return 0;
}

// Around the calls on each thread but the one that ran ck_init.
API void ck_thread_enter(void) {
	lean_initialize_thread();
}
API void ck_thread_exit(void) {
	lean_finalize_thread();
}

// 0 accepted, 1 rejected, 2 does not parse, 3 not UTF-8.
API uint32_t ck_check(const uint8_t *text, size_t n) {
	lean_object *a = lean_alloc_sarray(1, n, n);
	memcpy(lean_sarray_cptr(a), text, n);
	return corek_check_text(a);
}
