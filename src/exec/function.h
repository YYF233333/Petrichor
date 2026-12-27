#pragma once

#include "exec/exec.h"

#include <atomic>
#include <memory>
#include <utility>
#include <vector>

namespace petrichor::exec {

// A row func.new, func.bind, func.static or func.method of a program, and what a function
// that it makes enters (spec §8.2.1 第 3 点).
struct FunctionSite {
	enum Kind {
		CLOSURE, // Holds what it captured. A new function each time (spec §4.2.3 第 4 点).
		STATIC, // One function for each entry (第 3 点).
		METHOD, // One for each entry and receiver, which it does not hold (第 1 点).
	};
	const Image *image; // The program that has the row.
	EntryRef target; // Nowhere where `slot` says what to look into.
	const std::string *slot; // Of a method that can be overridden (Image::slots), else null.
	Kind kind;
	// What goes behind the Ctx, before the arguments of a call: what a closure
	// captured, or the receiver.
	std::vector<const TypeRecord *> bound;
	// The engine's method that `target` calls, else null. Each use has an entry of its own, so
	// this and the object are the identity. The receiver has no binding.
	const std::string *host = nullptr;
	bool binds = false; // A bind closure calls its first capture and has the same receiver (§5.3.5).
	void (*retain)(void *p_context, std::vector<std::shared_ptr<const void>> &r_held) = nullptr;
	void *retain_context = nullptr;
};

// What a value of a function type points to.
struct Function {
	std::atomic<uint32_t> holds{ 1 }; // One for each value.
	std::shared_ptr<const Image> image; // Keeps the site and all its dependencies.
	std::shared_ptr<const Image> implementation; // An override can belong to a different group.
	const FunctionSite *site;
	// What a call enters. It is nowhere for a method of a receiver whose binding
	// had ended, and no call through that one gets so far (rt.callable).
	EntryRef target;
	std::vector<Slot> bound;
	std::vector<std::shared_ptr<const void>> retained; // Released before image and implementation.
};

inline Function &function_of(Slot p_value) {
	return *reinterpret_cast<Function *>(uintptr_t(p_value));
}

// A function with one hold. A closure takes over what `p_bound` holds.
Slot make_function(const FunctionSite &p_site, const Slot *p_bound);

// TypeRecord::copy and drop of a function type.
bool hold_function(const TypeRecord &, const Slot *p_from, Slot *r_to);
void drop_function(const TypeRecord &, Slot *p_value);

// What a static function or a method enters, as its identity has it.
std::pair<const void *, uint32_t> entered(const Function &p_function);

// Identity (spec §4.2.3), and a hash that is the same for one function.
bool same_function(Slot p_a, Slot p_b);
uint64_t hash_function(Slot p_value);

// The receiver of a method, whose binding must hold when the function is
// called; null of any other function. That of an engine's method has the binding 0.
const BindingRef *receiver_of(Slot p_function);

// Calls it, as run_sync runs an entry. `p_args` are the Ctx and the arguments,
// slot after slot. Its receiver's binding holds, and somebody holds the
// function until the call ends.
Outcome run_function(Thread &p_thread, Slot p_function, const Slot *p_args);

} // namespace petrichor::exec
