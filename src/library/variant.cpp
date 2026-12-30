#include "exec/exec.h"
#include "library/hold.h"
#include "library/item.h"
#include "library/rows.gen.h"
#include "ops/prims.gen.h"

#include <godot_cpp/classes/node.hpp>
#include <godot_cpp/classes/script.hpp>
#include <godot_cpp/classes/weak_ref.hpp>
#include <godot_cpp/core/object.hpp>
#include <godot_cpp/variant/utility_functions.hpp>

#include <algorithm>

// The rows on Variants, on objects by their class, and on nodes by their
// place: variant.*, container.bare, object.*, node.* of src/ops/library.e.

using namespace godot;

namespace petrichor::library {

namespace {

// Whether the type that the engine's container has for its items is as much as
// the language's says: a whole number can be of any enum, an array of arrays
// does not tell what is in the inner ones, nor one of scenes their roots, one
// of Callables their signatures or one of Objects an interface (spec §3.1.3
// point 3).
bool tag_proves(const Type &p_item) {
	const Type *inner = maybe_object(p_item);
	const Type &item = inner ? *inner : p_item;
	switch (item.kind) {
		case exec::ValueKind::ENUM:
		case exec::ValueKind::ARRAY:
		case exec::ValueKind::DICTIONARY:
		case exec::ValueKind::FUNC:
			return false;
		case exec::ValueKind::OBJECT:
			return item.args.empty();
		case exec::ValueKind::BINDING:
			return !item.iface;
		default:
			return true;
	}
}

bool copy_out(const Type &p_type, const Variant &p_value, Slot *r_slots, ItemUse p_use = ItemUse::PROBE) {
	Slot slots[MAX_NATIVE_WIDTH];
	if (is_gone(p_value) || !lend_item(p_type, p_value, slots, p_use)) {
		return false;
	}
	if (p_type.kind == exec::ValueKind::ARRAY || p_type.kind == exec::ValueKind::DICTIONARY) {
		if (p_use == ItemUse::PROBE && !std::all_of(p_type.args.begin(), p_type.args.end(), [](const Type *t) { return tag_proves(*t); })) {
			return false;
		}
		if (!is_sound(p_type, slots, p_use)) {
			return false;
		}
	}
	return copy_value(p_type, slots, r_slots);
}

// On success, the object as a C, held once more.
bool cast(const Type &p_class, uint64_t p_id, Slot *r_slots) {
	std::fill_n(r_slots, p_class.width, Slot(0));
	const Object *object = p_id ? ObjectDB::get_instance(p_id) : nullptr;
	return object && copy_out(p_class, Variant(object), r_slots);
}

Node *node(const ObjectRef &p_node) {
	return Object::cast_to<Node>(ObjectDB::get_instance(p_node.id));
}

// A missing node gives None. A present one of another type gives a fault.
FaultKind found(const Type &p_class, const Node *p_node, FaultKind p_other, OptionOut out) {
	if (p_node && !cast(p_class, p_node->get_instance_id(), out.slots)) {
		return p_other;
	}
	out.set(p_node != nullptr);
	return FaultKind::NONE;
}

// The pairs that Variant::construct takes and T(x) does not, as such an x does
// not go to what a constructor of T takes (src/ops/methods.txt, 3.1.2).
bool only_variant(Variant::Type p_to, Variant::Type p_from) {
	switch (p_to) {
		case Variant::COLOR:
			return p_from == Variant::INT;
		case Variant::TRANSFORM2D:
			return p_from == Variant::TRANSFORM3D;
		case Variant::TRANSFORM3D:
		case Variant::PROJECTION:
			return p_from == Variant::QUATERNION;
		default:
			return false;
	}
}

Variant::Type held_type(const Type &p_type) {
	switch (p_type.kind) {
		case exec::ValueKind::INT:
			return Variant::INT;
		case exec::ValueKind::BOOL:
			return Variant::BOOL;
		case exec::ValueKind::FLOAT:
			return Variant::FLOAT;
		default:
			return Variant::Type(p_type.engine);
	}
}

} // namespace

bool has_script(const Object *p_object, const Variant &p_script) {
	if (type_of(p_script) != Variant::OBJECT || !*payload(p_script)) {
		return false;
	}
	const Variant attached = p_object->get_script();
	if (type_of(attached) != Variant::OBJECT || !*payload(attached)) {
		return false;
	}
	const uint64_t want = *payload(p_script);
	if (*payload(attached) == want) {
		return true;
	}
	Ref<Script> script = attached;
	while (script.is_valid()) {
		script = script->get_base_script();
		if (script.is_valid() && script->get_instance_id() == want) {
			return true;
		}
	}
	return false;
}

Variant rows::variant_inspect(const Type &T, Owned a0) {
	if (is_option(T)) {
		const auto &now = T.case_of(a0.lend().at);
		return now.parts.empty() ? Variant() : to_item(*now.parts[0].type, a0.lend().at + now.parts[0].offset);
	}
	return to_item(T, a0.lend().at);
}

Or<Variant> rows::variant_of(const Type &T, Owned a0) {
	if (const FaultKind fault = check_item(a0.lend()); fault != FaultKind::NONE) {
		return fault;
	}
	return variant_inspect(T, std::move(a0));
}

// The same container without what the program knows of its items.
FaultKind rows::container_bare(const Type &, Owned a0, Slot *r0) {
	a0.into(r0);
	return FaultKind::NONE;
}

FaultKind rows::variant_as(const Type &T, const Variant &a1, OptionOut out) {
	out.set(copy_out(T, a1, out.slots, ItemUse::PROBE));
	return FaultKind::NONE;
}

void rows::func_from_callable(const Callable &a0, OptionOut out) {
	const auto function = granted_in(a0, *out.type.args[0]);
	out.set(function && copy_value(function->type, function->at, out.slots));
}

FaultKind rows::variant_item(const Type &T, const Variant &a1, OptionOut out) {
	out.set(copy_out(T, a1, out.slots, ItemUse::RECEIVE));
	return FaultKind::NONE;
}

// T(v): the conversion that T(x) is for an x of the type that v holds (spec
// §3.1.2).
FaultKind rows::variant_construct(const Type &T, const Variant &a1, Slot *r0) {
	const Variant::Type to = held_type(T), from = type_of(a1);
	if (to == Variant::INT && from == Variant::FLOAT) {
		const double value = float_of(*payload(a1));
		if (!pet_float_fits_int(value)) {
			return FaultKind::FloatToInt;
		}
		*r0 = pet_int_of_float(value);
		return FaultKind::NONE;
	}
	if (from == Variant::NIL || from == Variant::OBJECT || only_variant(to, from)) {
		return FaultKind::ConstructFailed;
	}
	if (is_packed(to) && from == Variant::ARRAY) {
		return packed_of(T, a1, r0) ? FaultKind::NONE : FaultKind::ElementType;
	}
	// The engine reads no number from a path (src/ops/methods.txt, 3.1.2).
	const bool path_to_number = from == Variant::NODE_PATH && (to == Variant::INT || to == Variant::FLOAT);
	const Variant given = path_to_number ? Variant(text_of_path(a1)) : a1;
	const Variant *args[] = { &given };
	Variant made;
	GDExtensionCallError error;
	gdextension_interface::variant_construct(GDExtensionVariantType(to), made._native_ptr(), reinterpret_cast<const GDExtensionConstVariantPtr *>(args), 1, &error);
	return error.error == GDEXTENSION_CALL_OK && take_item(T, made, r0) ? FaultKind::NONE : FaultKind::ConstructFailed;
}

bool rows::variant_has_script(const Variant &a0, ObjectRef a1) {
	const Object *object = type_of(a0) == Variant::OBJECT ? ObjectDB::get_instance(*payload(a0)) : nullptr;
	return object && has_script(object, ObjectDB::get_instance(a1.id));
}

void rows::object_as(const Type &C, ObjectRef a0, OptionOut out) {
	out.set(cast(C, a0.id, out.slots));
}

// Out of a reference that a script's class has formed: one whose script
// instance is gone is nothing any more (spec §4.2.2 point 2).
void rows::object_recast(const Type &, const Type &C, ObjectRef a0, OptionOut out) {
	out.set(binding_holds(a0.binding) && cast(C, a0.id, out.slots));
}

ObjectRef rows::object_weakref(ObjectRef a0) {
	const Variant made = UtilityFunctions::weakref(ObjectDB::get_instance(a0.id));
	const ObjectRef ref(*payload(made), 0);
	hold_object(ref.id);
	return ref;
}

void rows::object_weakref_get(const Type &C, ObjectRef a0, OptionOut out) {
	const WeakRef *ref = Object::cast_to<WeakRef>(ObjectDB::get_instance(a0.id));
	out.set(ref && copy_out(C, const_cast<WeakRef *>(ref)->get_ref(), out.slots));
}

// spec §6.6.2 point 2.
Or<ObjectRef> rows::node_get(const Type &C, ObjectRef a0, const NodePath &a1) {
	Slot slots[2] = {};
	const Node *at = node(a0);
	const Node *other = at ? at->get_node_or_null(a1) : nullptr;
	if (!other || !cast(C, other->get_instance_id(), slots)) {
		return FaultKind::NodeMissing;
	}
	return ObjectRef(slots);
}

FaultKind rows::node_find(const Type &C, ObjectRef a0, const NodePath &a1, OptionOut out) {
	const Node *at = node(a0);
	return found(C, at ? at->get_node_or_null(a1) : nullptr, FaultKind::NodeMissing, out);
}

FaultKind rows::node_parent(const Type &C, ObjectRef a0, OptionOut out) {
	const Node *at = node(a0);
	return found(C, at ? at->get_parent() : nullptr, FaultKind::ParentType, out);
}

FaultKind rows::node_owner(const Type &C, ObjectRef a0, OptionOut out) {
	const Node *at = node(a0);
	return found(C, at ? at->get_owner() : nullptr, FaultKind::ParentType, out);
}

void rows::rt_print(const String &a0) {
	UtilityFunctions::print(a0);
}

void rows::rt_print_debug(SiteRef a0, const String &a1) {
	const exec::Place *at = a0.value ? exec::Place::from(a0.value) : exec::this_thread().asking();
	if (at && at->located()) {
		rt_print(a1 + utf8("\n   At: " + at->image->path() + ":" + std::to_string(at->line) + ":" + at->function() + "()"));
	} else {
		rt_print(a1);
	}
}

int64_t rows::rand_below(int64_t a0) {
	return UtilityFunctions::randi_range(0, a0 - 1);
}

} // namespace petrichor::library
