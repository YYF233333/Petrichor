// The Lean library's one entry (admit.h), over petrichor_admit_lean of
// lean/Admit.lean, called as Lean's FFI guide asks of a host's threads
// (doc/dev/ffi.md at v4.34.1).

#include "admit/admit.h"

#include <lean/lean.h>

#include <cstring>

#ifdef _WIN32
#define PETRICHOR_EXPORT __declspec(dllexport)
#else
#define PETRICHOR_EXPORT __attribute__((visibility("default")))
#endif

extern "C" {
lean_object *initialize_corek_Admit(uint8_t p_builtin);
lean_object *petrichor_admit_lean(lean_object *p_text);
void lean_initialize_runtime_module();
void lean_initialize_thread();
void lean_finalize_thread();
}

namespace {

bool start() {
	lean_initialize_runtime_module();
	lean_object *result = initialize_corek_Admit(1);
	const bool ok = lean_io_result_is_ok(result);
	if (!ok) {
		lean_io_result_show_error(result);
	}
	lean_dec(result);
	lean_io_mark_end_initialization();
	return ok;
}

} // namespace

extern "C" PETRICHOR_EXPORT void petrichor_admit(const uint8_t *p_text, size_t p_size, PetrichorAdmitResult p_result, void *p_context) noexcept {
	static const bool started = start();
	if (!started) {
		static const char why[] = "Lean's runtime did not start; its reason went to the standard error";
		p_result(p_context, 0, reinterpret_cast<const uint8_t *>(why), sizeof(why) - 1);
		return;
	}
	lean_initialize_thread();
	lean_object *text = lean_alloc_sarray(1, p_size, p_size);
	std::memcpy(lean_sarray_cptr(text), p_text, p_size);
	lean_object *result = petrichor_admit_lean(text);
	lean_object *value = lean_ctor_get(result, 0);
	// Except.error is constructor 0, Except.ok 1.
	if (lean_obj_tag(result) == 1) {
		p_result(p_context, 1, lean_sarray_cptr(value), lean_sarray_size(value));
	} else {
		p_result(p_context, 0, reinterpret_cast<const uint8_t *>(lean_string_cstr(value)), lean_string_size(value) - 1);
	}
	lean_dec(result);
	lean_finalize_thread();
}
