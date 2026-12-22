// The entry of the Lean library for the front end (front.h), over petrichor_front_lean of
// lean/Front/Entry.lean.

#include "admit/front.h"

#include "admit/lean_start.h"
#include "admit/stack.h"

#include <lean/lean.h>

#include <cstring>

extern "C" {
lean_object *petrichor_front_lean(uint8_t p_job, lean_object *p_input, size_t p_host);
void lean_initialize_thread();
void lean_finalize_thread();
}

namespace {

struct Host {
	PetrichorFrontAsk ask;
	void *context;
};

lean_object *bytes_of(const uint8_t *p_data, size_t p_size) {
	lean_object *bytes = lean_alloc_sarray(1, p_size, p_size);
	if (p_size > 0) {
		std::memcpy(lean_sarray_cptr(bytes), p_data, p_size);
	}
	return bytes;
}

PetrichorBytes view_of(lean_object *p_bytes) {
	return { lean_sarray_cptr(p_bytes), lean_sarray_size(p_bytes) };
}

} // namespace

// Front.askHost
extern "C" lean_object *petrichor_front_ask(size_t p_host, b_lean_obj_arg p_question) {
	const Host &host = *reinterpret_cast<const Host *>(p_host);
	PetrichorBytes answer = { nullptr, 0 };
	host.ask(host.context, lean_sarray_cptr(p_question), lean_sarray_size(p_question), &answer);
	return bytes_of(answer.data, answer.size);
}

extern "C" PETRICHOR_EXPORT PetrichorFrontStatus petrichor_front(PetrichorFrontJob p_job, const uint8_t *p_input, size_t p_size, PetrichorFrontAsk p_ask, void *p_ask_context, PetrichorFrontResult p_result, void *p_result_context) noexcept {
	if (!petrichor::admit::has_front_stack()) {
		return PETRICHOR_FRONT_SMALL_STACK;
	}
	if (!petrichor::admit::lean_started()) {
		return PETRICHOR_FRONT_NO_RUNTIME;
	}
	lean_initialize_thread();
	const Host host = { p_ask, p_ask_context };
	lean_object *result = petrichor_front_lean(uint8_t(p_job), bytes_of(p_input, p_size), reinterpret_cast<size_t>(&host));
	// Option.none is a scalar, and Option.some a pair of byte arrays.
	const bool done = !lean_is_scalar(result);
	if (done) {
		lean_object *both = lean_ctor_get(result, 0);
		const PetrichorBytes answer = view_of(lean_ctor_get(both, 0));
		const PetrichorBytes said = view_of(lean_ctor_get(both, 1));
		p_result(p_result_context, &answer, &said);
	}
	lean_dec(result);
	lean_finalize_thread();
	return done ? PETRICHOR_FRONT_DONE : PETRICHOR_FRONT_BAD_INPUT;
}
