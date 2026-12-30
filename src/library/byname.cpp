#include "library/handed.h"
#include "library/item.h"
#include "library/rows.gen.h"
#include "ops/prims.gen.h"

#include <godot_cpp/core/object.hpp>
#include <godot_cpp/variant/char_string.hpp>

#include <vector>

// What a program finds by a name or a value alone: bare dictionaries, bare
// Callables and the members of objects (spec §4.4.4 point 1, §6.3.2).

using namespace godot;

namespace petrichor::library {

namespace {

bool construct(Variant::Type p_type, Variant &r_value) {
	const Variant *args[] = { &r_value };
	Variant made;
	GDExtensionCallError error;
	gdextension_interface::variant_construct(GDExtensionVariantType(p_type), made._native_ptr(), reinterpret_cast<const GDExtensionConstVariantPtr *>(args), 1, &error);
	if (error.error != GDEXTENSION_CALL_OK) {
		return false;
	}
	r_value = std::move(made);
	return true;
}

} // namespace

// The conversion of a value into a typed place that nobody knows before it
// runs (spec §6.1.2 point 1): the implicit ones of §3.1.1 point 2, and a whole
// float for an int.
bool receive(const Tag &p_tag, Variant &r_value) {
	const Variant::Type want = Variant::Type(p_tag.type), have = type_of(r_value);
	if (want == Variant::NIL) {
		return true;
	}
	if (want == Variant::OBJECT) {
		if (have == Variant::NIL) {
			return true;
		}
		const Object *object = have == Variant::OBJECT ? ObjectDB::get_instance(*payload(r_value)) : nullptr;
		if (!object) {
			// None, or one that is gone, which may be handed on.
			return have == Variant::OBJECT;
		}
		return p_tag.class_name.is_empty() || (object->is_class(p_tag.class_name) && (!p_tag.script.booleanize() || has_script(object, p_tag.script)));
	}
	if (have == want) {
		return true;
	}
	const auto from = [&](std::initializer_list<Variant::Type> p_types) {
		for (const Variant::Type t : p_types) {
			if (have == t) {
				return construct(want, r_value);
			}
		}
		return false;
	};
	switch (want) {
		case Variant::INT: {
			const double value = have == Variant::FLOAT ? float_of(*payload(r_value)) : 0;
			if (have != Variant::FLOAT || !pet_float_fits_int(value) || !pet_eq_int_float(pet_int_of_float(value), value)) {
				return false;
			}
			r_value = int64_t(pet_int_of_float(value));
			return true;
		}
		case Variant::FLOAT:
			return from({ Variant::INT });
		case Variant::STRING:
			return from({ Variant::STRING_NAME, Variant::NODE_PATH });
		case Variant::STRING_NAME:
		case Variant::NODE_PATH:
			return from({ Variant::STRING });
		case Variant::VECTOR2:
			return from({ Variant::VECTOR2I });
		case Variant::VECTOR3:
			return from({ Variant::VECTOR3I });
		case Variant::VECTOR4:
			return from({ Variant::VECTOR4I });
		case Variant::RECT2:
			return from({ Variant::RECT2I });
		case Variant::TRANSFORM3D:
			return from({ Variant::BASIS, Variant::TRANSFORM2D });
		case Variant::PROJECTION:
			return from({ Variant::TRANSFORM3D });
		default:
			return false;
	}
}

namespace {

// A key of a bare dictionary: one that holds a container is frozen where the
// table gets it (spec §4.4.4 point 1).
Variant key_of(const Dictionary &p_table, const Variant &p_key) {
	const Variant::Type type = type_of(p_key);
	const bool container = type == Variant::ARRAY || type == Variant::DICTIONARY || is_packed(type);
	return container && !p_table.has(p_key) ? frozen_copy(p_key) : p_key;
}

Tag key_tag(const Dictionary &p_table) {
	Tag key;
	key.type = p_table.get_typed_key_builtin();
	if (key.type == Variant::OBJECT) {
		key.class_name = p_table.get_typed_key_class_name();
		key.script = p_table.get_typed_key_script();
	}
	return key;
}

// A pattern needs the converted key before lookup and a silent miss (Godot
// 6b1d992, core/variant/dictionary.cpp:228-232, core/variant/container_type_validate.cpp:33-46).
bool query_key(const Dictionary &p_table, Variant &r_key) {
	const Tag tag = key_tag(p_table);
	const auto want = Variant::Type(tag.type);
	const auto have = type_of(r_key);
	if (want == Variant::OBJECT) {
		return !is_gone(r_key) && receive(tag, r_key);
	}
	if (want == Variant::NIL || want == have) {
		return true;
	}
	if (want == Variant::COLOR && have == Variant::STRING) {
		// Color(String) uses the same fallback but reports unknown names
		// (Godot 6b1d992, core/math/color.h:277-283, color.cpp:396-409,450-456).
		r_key = Variant::call_static(Variant::COLOR, "from_string", r_key, Color());
		return true;
	}
	if (want == Variant::INT && have == Variant::FLOAT && !pet_float_fits_int(float_of(*payload(r_key)))) {
		return false;
	}
	return Variant::can_convert_strict(have, want) && construct(want, r_key);
}

FaultKind put(const Dictionary &p_table, Variant &r_key, Variant &r_value, bool p_replace) {
	Dictionary &table = const_cast<Dictionary &>(p_table);
	if (table.is_read_only()) {
		return FaultKind::ReadOnly;
	}
	Tag value;
	value.type = table.get_typed_value_builtin();
	if (value.type == Variant::OBJECT) {
		value.class_name = table.get_typed_value_class_name();
		value.script = table.get_typed_value_script();
	}
	const Tag key = key_tag(table);
	if (key.type == Variant::OBJECT && is_gone(r_key)) {
		return key.script.booleanize() ? FaultKind::BindingTerminated : FaultKind::ObjectFreed;
	}
	if (!receive(key, r_key) || !receive(value, r_value)) {
		return FaultKind::ElementType;
	}
	// A hidden key tag may make two inputs the same key. The value still
	// has to fit when the existing entry wins (§4.5.1).
	if (p_replace || !table.has(r_key)) {
		swap_stored(table, key_of(table, r_key), r_value);
	}
	return FaultKind::NONE;
}

} // namespace

void rows::dict_raw_key(const Dictionary &a0, const Variant &a1, OptionOut out) {
	Variant key = a1;
	const bool valid = query_key(a0, key);
	if (valid) {
		new (out.slots) Variant(std::move(key));
	}
	out.set(valid);
}

FaultKind rows::dict_raw_get(const Dictionary &a0, const Variant &a1, OptionOut out) {
	const bool found = !(is_gone(a1) && a0.get_typed_key_builtin() == Variant::OBJECT) && a0.has(a1);
	if (found) {
		Variant value = a0.get(a1, Variant());
		if (a0.is_read_only() && !hand_out(value)) {
			return FaultKind::HoldRefused;
		}
		new (out.slots) Variant(std::move(value));
	}
	out.set(found);
	return FaultKind::NONE;
}

FaultKind rows::dict_raw_set(const Dictionary &a0, Held<Variant> a1, Held<Variant> a2) {
	return put(a0, *a1, *a2, true);
}

FaultKind rows::dict_raw_insert(const Dictionary &a0, Held<Variant> a1, Held<Variant> a2) {
	return put(a0, *a1, *a2, false);
}

Or<bool> rows::dict_raw_has(const Dictionary &a0, const Variant &a1) {
	return a0.has(a1);
}

Or<bool> rows::dict_raw_erase(const Dictionary &a0, const Variant &a1) {
	if (a0.is_read_only()) {
		return FaultKind::ReadOnly;
	}
	return const_cast<Dictionary &>(a0).erase(a1);
}

namespace {

Or<Variant> call(const Variant &p_target, const StringName &p_method, const Handed &p_args) {
	Variant target = p_target, result;
	GDExtensionCallError error;
	target.callp(p_method, const_cast<const Variant **>(p_args.at.data()), int(p_args.at.size()), result, error);
	if (error.error != GDEXTENSION_CALL_OK) {
		return FaultKind::CallFailed;
	}
	return result;
}

// Of a call that the engine does not get.
Or<Variant> ended(Start p_how) {
	if (p_how == Start::DONE) {
		return Variant();
	}
	return p_how == Start::REFUSED ? FaultKind::FreeRefused : FaultKind::ObjectFreed;
}

Or<Variant> call(ObjectRef p_object, const StringName &p_method, Handed &r_args) {
	Object *object = ObjectDB::get_instance(p_object.id);
	const Start how = r_args.start(object, p_method);
	return how == Start::SEND ? call(Variant(object), p_method, r_args) : ended(how);
}

// A method of the object that takes the name of a member and what goes to that.
Or<Variant> pass(ObjectRef p_object, const StringName &p_method, const Variant &p_member, const Array &p_args) {
	Handed args;
	args.add(p_member);
	args.add(p_args);
	return call(p_object, p_method, args);
}

template <class F>
FaultKind set(ObjectRef p_object, const StringName &p_property, const Variant &p_value, F p_set) {
	Handed value;
	value.add(p_value);
	Object *object = ObjectDB::get_instance(p_object.id);
	return !object || p_set(object, *value.at[0]) ? FaultKind::NONE : FaultKind::ObjectFreed;
}

} // namespace

Or<Variant> rows::callable_call(const Callable &a0, const Array &a1) {
	Handed args(a1);
	Callable target = a0;
	const Start how = args.start(target);
	return how == Start::SEND ? call(Variant(target), "call", args) : ended(how);
}

Or<Variant> rows::callable_callv(const Callable &a0, const Array &a1) {
	Handed args(a1);
	Callable target = a0;
	const Start how = args.start(target);
	return how == Start::SEND ? Or<Variant>(target.callv(args.items(a1))) : ended(how);
}

FaultKind rows::callable_rpc(const Callable &a0, int64_t a1, const Array &a2) {
	// In release builds rpcp dereferences a dead target (6b1d992 core/variant/callable.cpp:94-115).
	if (a0.get_object_id() && !a0.get_object()) {
		return FaultKind::CallFailed;
	}
	const Variant peer = a1;
	Handed args(a2);
	Callable target = a0;
	if (!args.prepare(target, false)) {
		return FaultKind::ObjectFreed;
	}
	args.at.insert(args.at.begin(), &peer);
	return call(Variant(target), "rpc_id", args).fault ? FaultKind::CallFailed : FaultKind::NONE;
}

Or<Variant> rows::object_call(ObjectRef a0, const StringName &a1, const Array &a2) {
	Handed args(a2);
	return call(a0, a1, args);
}

Or<Variant> rows::object_call_deferred(ObjectRef a0, const StringName &a1, const Array &a2) {
	return pass(a0, "call_deferred", a1, a2);
}

Or<int64_t> rows::object_emit_signal(ObjectRef a0, const StringName &a1, const Array &a2) {
	const auto sent = pass(a0, "emit_signal", a1, a2);
	return sent.fault ? Or<int64_t>::raised(sent.fault) : Or<int64_t>(int64_t(sent.value));
}

Variant rows::object_get(ObjectRef a0, const StringName &a1) {
	const Object *object = ObjectDB::get_instance(a0.id);
	return object ? object->get(a1) : Variant();
}

FaultKind rows::object_set(ObjectRef a0, const StringName &a1, const Variant &a2) {
	return set(a0, a1, a2, [&](Object *p_object, const Variant &p_value) { return set_by_name(p_object, a1, p_value, true); });
}

FaultKind rows::object_set_deferred(ObjectRef a0, const StringName &a1, const Variant &a2) {
	return set(a0, a1, a2, [&](Object *p_object, const Variant &p_value) {
		if (is_gone(p_value) && sets_class(p_object, a1)) {
			return false;
		}
		p_object->set_deferred(a1, p_value);
		return true;
	});
}

bool rows::object_handles(ObjectRef a0, const StringName &a1) {
	bool valid = false;
	Variant(ObjectDB::get_instance(a0.id)).get_named(a1, valid);
	return valid;
}

} // namespace petrichor::library
