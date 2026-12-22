// The entry of the Lean library for Core-E texts (admit.h), over petrichor_admit_lean of
// lean/Admit.lean, called as Lean's FFI guide asks of a host's threads
// (doc/dev/ffi.md at v4.34.1).

#include "admit/admit.h"

#include "admit/lean_start.h"

#include <lean/lean.h>

#include <cstring>

extern "C" {
lean_object *petrichor_admit_lean(lean_object *p_text);
void lean_initialize_thread();
void lean_finalize_thread();
}

extern "C" PETRICHOR_EXPORT void petrichor_admit(const uint8_t *p_text, size_t p_size, PetrichorAdmitResult p_result, void *p_context) noexcept {
	if (!petrichor::admit::lean_started()) {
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
