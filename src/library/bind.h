#pragma once

#include "exec/exec.h"
#include "library/value.h"

#include <initializer_list>
#include <string>
#include <vector>

// How a program's rows find their functions in src/library. gen_rows.py makes
// the table of src/ops/library.e, with the code that takes the operands out of
// the slots.

namespace petrichor::library {

// What a row's function is called with beside its operands, worked out once for
// each row of a program: its context.
struct Bound {
	std::vector<const Type *> types; // One for each type argument.
	std::vector<const Type *> operands;
	bool native_table = false;
	const Type *result = nullptr; // A single result written using its own layout.
	std::vector<uint32_t> offsets; // Of each operand among the arguments' slots.
	std::vector<uint32_t> results; // Of each result, and then the width of all.

	const Type &type(size_t p_index) const { return *types[p_index]; }
	const Type &operand(size_t p_index) const { return *operands[p_index]; }
	uint32_t at(size_t p_index) const { return offsets[p_index]; }
	uint32_t after(size_t p_results) const { return results[p_results]; }
};

using PrimCall = void (*)(void *p_context, const void *const *p_args, void *r_result);
using AskCall = uint32_t (*)(exec::Thread &p_thread, void *p_context, const Slot *p_args, Slot *r_payload);
using LoadCall = bool (*)(exec::Thread &p_thread, void *p_context, const Slot *p_locators, Slot *r_out);
using SwapCall = bool (*)(exec::Thread &p_thread, void *p_context, const Slot *p_locators, const Slot *p_new, Slot *r_out);

// A row of src/ops/library.e.
struct Entry {
	const char *name;
	const char *line; // As the library has it, with its letters.
	std::initializer_list<const char *> types;
	std::initializer_list<const char *> params;
	std::initializer_list<const char *> gives;
	PrimCall prim;
	AskCall ask;
	LoadCall load;
	SwapCall swap;
	const char *state; // "": it has a function. "elsewhere", or "later".
};
extern const Entry ENTRIES[];
extern const size_t ENTRIES_COUNT;
extern const char *const FAULT_NAMES[];

// Whether the run time answers the row here, or says that it is not
// implemented yet.
bool has_row(const std::string &p_name);
// Bind a program's row to its function, as exec::Host does: false, with why,
// for a row that is not the library's in every respect.
bool bind_storage(const exec::Image &p_image, uint32_t p_storage, const exec::Host::Types &p_types, exec::StorageFns &r_fns, std::string &r_error);
bool bind_request(const exec::Image &p_image, uint32_t p_request, const exec::Host::Types &p_types, exec::RequestFn &r_fn, std::string &r_error);
bool bind_prim(const exec::Image &p_image, uint32_t p_prim, const exec::Host::Types &p_types, exec::PrimFn &r_fn, std::string &r_error);

// value.decode has a site per program: the defaults it can enter also determine what to preload.
bool bind_decode(const exec::Image &p_image, uint32_t p_request, const exec::Host::Types &p_types, exec::RequestFn &r_fn, std::string &r_error);
std::vector<exec::EntryRef> decode_defaults(const exec::RequestFn &p_ask);
Slot field_default(exec::Thread &p_thread, exec::EntryRef p_entry, Slot *r_value);

} // namespace petrichor::library
