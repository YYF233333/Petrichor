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
	// captured, or the receiver. The entry of a static function in a slot gets one
	// that has ended (spec §2.6.3 第 2 点).
	std::vector<const TypeRecord *> bound;
	const std::string *known = nullptr; // Says which function it is, for all entries: "Class.m" of the engine, whose receiver has the binding 0, or "new.C".
	const TypeRecord *optional = nullptr; // Its signature, if a call can leave arguments out.
	bool binds = false; // A bind closure calls its first capture and has the same receiver (§5.3.5).
	bool self = false; // A named closure receives itself before its captures (§2.3.2, §4.2.3).
	void (*retain)(void *p_context, std::vector<std::shared_ptr<const void>> &r_held) = nullptr;
	void *retain_context = nullptr;
};

// What a value of a function type points to.
struct Function {
	std::atomic<uint32_t> holds{ 1 }; // One for each value.
	std::shared_ptr<const Image> image; // Keeps the site and all its dependencies.
	std::shared_ptr<const Group> implementation; // An override can belong to a different group.
	const FunctionSite *site;
	// What a call enters. It is nowhere for a method of a receiver whose binding
	// had ended, and no call through that one gets so far (rt.callable).
	EntryRef target;
	EntryRef same; // Says which function it is, as Class::functions does.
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

// Identity (spec §4.2.3), and a hash that is the same for one function.
std::pair<const void *, uint32_t> entered(const Function &p_function);
bool same_function(Slot p_a, Slot p_b);
uint64_t hash_function(Slot p_value);
// What a signal knows a function by: the one that no `bind` has made (spec §4.2.3 第 5 点).
Slot connection_target(Slot p_function);

// The receiver of a method, whose binding must hold when the function is
// called; null of any other function.
const BindingRef *receiver_of(Slot p_function);

// A variadic argument segment Seg[W] (spec §8.2.1 point 3). Slot 0 is an empty segment.
struct Seg {
	const TypeRecord *elem;
	size_t count;
	std::vector<Slot> slots;
	std::vector<std::shared_ptr<const Place>> sites{};
};

inline Seg *seg_of(Slot p_value) {
	return reinterpret_cast<Seg *>(uintptr_t(p_value));
}

// TypeRecord::copy and drop of Seg[W].
bool copy_seg(const TypeRecord &p_type, const Slot *p_from, Slot *r_to);
void drop_seg(const TypeRecord &p_type, Slot *p_value);

// Whether the arguments stand one by one from `p_from` on, or where a call can leave some out, in
// one parameter together: the Args[G] of spec §8.2.1 第 3 点, whose case `Aj` has the first j of
// them, and the last arm ends with `Seg[W]` when variadic. No type that the source writes is a sum
// without a name: T? names Option[T].
bool takes_arguments(const Image &p_image, const std::vector<k::TyId> &p_inputs, size_t p_from);
// The Args[G] of a function type, which the loader has seen to be one, or null.
const TypeRecord *together(const TypeRecord &p_signature);
// The element type W if the Args[G] sum ends with Seg[W], or null.
const TypeRecord *rest_of(const TypeRecord &p_args);
// A function type by its parts.
struct Signature {
	std::vector<const TypeRecord *> params; // Those behind the first `least` can be left out.
	size_t least;
	const TypeRecord *rest; // Of an item of the tail, or null.
	const TypeRecord *result;

	explicit Signature(const TypeRecord &p_type);
};
class EngineFacts;
// Can a function handed out as p_given be used as p_wanted (§2.6.3 point 1)?
bool substitutes(TypeRecords &p_records, const EngineFacts &p_engine, const TypeRecord &p_given, const TypeRecord &p_wanted);
// Puts the arguments of a call by the signature `p_as` as a function of the signature `p_own` takes them.
void regroup(const TypeRecord &p_as, const TypeRecord &p_own, const Slot *p_args, Slot *r_args);

// Calls it, as run_sync runs an entry. `p_args` are the Ctx and the arguments,
// slot after slot, by the signature `p_as` or else its own. Its receiver's binding
// holds, and somebody holds the function until the call ends.
Outcome run_function(Thread &p_thread, Slot p_function, const Slot *p_args, const TypeRecord *p_as = nullptr);

} // namespace petrichor::exec
