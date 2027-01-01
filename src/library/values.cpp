#include "library/hold.h"
#include "library/item.h"
#include "library/rows.gen.h"
#include "library/walk.h"

// The rows on values of any type: value.* of src/ops/library.e, and the
// primitives that see into a handle or a Variant.

using namespace godot;

namespace petrichor::library {

bool rows::object_same(ObjectRef a0, ObjectRef a1) {
	return a0.id == a1.id;
}

// Two handles of one type: a task, a function or a signal.
bool rows::handle_same(const Type &T, Lent a0, Lent a1) {
	return same_handle(T, a0.at, a1.at);
}

bool rows::variant_isNil(const Variant &a0) {
	return type_of(a0) == Variant::NIL || (type_of(a0) == Variant::OBJECT && !*payload(a0));
}

int64_t rows::variant_kind(const Variant &a0) {
	return type_of(a0);
}

FaultKind rows::value_copy(const Type &T, Lent a0, Slot *r0) {
	return copy_value(T, a0.at, r0) ? FaultKind::NONE : FaultKind::HoldRefused;
}

void rows::value_drop(const Type &, Owned) {}

// The last step of C.new() and of instantiate(), which hand over an object that nobody has yet
// (spec §5.1.2 point 2).
Or<ObjectRef> rows::object_deliver(const Type &C, ObjectRef a0) {
	const auto object = [&]() { return gdextension_interface::object_get_instance_from_id(a0.id); };
	end_making(a0.id);
	FaultKind fault = FaultKind::NONE;
	if (C.kind == exec::ValueKind::OBJECT) {
		// Of an engine's class, such as the root of a scene: the object itself.
		fault = object() ? FaultKind::NONE : FaultKind::ObjectFreed;
	} else if (!binding_holds(a0.binding)) {
		fault = FaultKind::BindingTerminated;
	}
	if (fault == FaultKind::NONE && !is_complete(a0.id)) {
		fault = FaultKind::RequiredMissing;
	}
	if (fault == FaultKind::NONE) {
		return a0;
	}
	// Nobody gets it. Code that ran meanwhile can have freed it already.
	if (is_counted(a0.id)) {
		if (C.holds) {
			release_object(a0.id);
		}
	} else if (const GDExtensionObjectPtr left = object()) {
		gdextension_interface::object_destroy(left);
	}
	return fault;
}

Or<ObjectRef> rows::object_hold(const Type &, Lent a0) {
	if (!hold_object(*a0.at)) {
		return gdextension_interface::object_get_instance_from_id(*a0.at) ? FaultKind::HoldRefused : FaultKind::ObjectFreed;
	}
	return ObjectRef(a0.at);
}

Or<bool> rows::value_eq(const Type &T, Lent a0, Lent a1) {
	return equal(node_of(T, a0.at), node_of(T, a1.at));
}

Or<bool> rows::value_eq_to(const Type &T, const Type &S, Lent a0, Lent a1) {
	return equal(node_of(T, a0.at), node_of(S, a1.at));
}

int64_t rows::value_hash(const Type &T, Lent a0) {
	return hash_of(node_of(T, a0.at));
}

Or<bool> rows::value_less(const Type &T, Lent a0, Lent a1) {
	const Order order = less(node_of(T, a0.at), node_of(T, a1.at));
	if (order == Order::ENDLESS) {
		return FaultKind::CyclicOrder;
	}
	return order == Order::LESS;
}

Or<bool> rows::value_at_most(const Type &T, Lent a0, Lent a1) {
	const Or<bool> eq = equal(node_of(T, a0.at), node_of(T, a1.at));
	if (eq.fault || eq.value) {
		return eq;
	}
	return value_less(T, a0, a1);
}

Or<String> rows::value_text(const Type &T, Lent a0) {
	return text_of(node_of(T, a0.at));
}

} // namespace petrichor::library
