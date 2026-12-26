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
		return object->is_class(p_tag.class_name) && (!p_tag.script.booleanize() || has_script(object, p_tag.script));
	}
	if (have == want) {
		return true;
	}
	const auto from = [&](std::initializer_list<Variant::Type> p_types) {
		for (const Variant::Type t : p_types) {
			if (have == t) {
				const Variant *args[] = { &r_value };
				Variant made;
				GDExtensionCallError error;
				gdextension_interface::variant_construct(GDExtensionVariantType(want), made._native_ptr(), reinterpret_cast<const GDExtensionConstVariantPtr *>(args), 1, &error);
				r_value = made;
				return error.error == GDEXTENSION_CALL_OK;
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

FaultKind put(const Dictionary &p_table, Variant &r_key, Variant &r_value, bool p_replace) {
	Dictionary &table = const_cast<Dictionary &>(p_table);
	if (table.is_read_only()) {
		return FaultKind::ReadOnly;
	}
	Tag key, value;
	key.type = table.get_typed_key_builtin();
	value.type = table.get_typed_value_builtin();
	if (key.type == Variant::OBJECT) {
		key.class_name = table.get_typed_key_class_name();
		key.script = table.get_typed_key_script();
	}
	if (value.type == Variant::OBJECT) {
		value.class_name = table.get_typed_value_class_name();
		value.script = table.get_typed_value_script();
	}
	if (!receive(key, r_key) || !receive(value, r_value)) {
		return FaultKind::ElementType;
	}
	// A hidden key tag may make two inputs the same key. The value still
	// has to fit when the existing entry wins (§4.5.1).
	if (p_replace || !table.has(r_key)) {
		swap_entry(table, key_of(table, r_key), r_value);
	}
	return FaultKind::NONE;
}

} // namespace

FaultKind rows::dict_raw_get(const Dictionary &a0, const Variant &a1, Slot *r0) {
	const bool found = a0.has(a1);
	new (r0) Variant(found ? a0.get(a1, Variant()) : Variant());
	r0[sizeof(Variant) / sizeof(Slot)] = found;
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

// A call by name, with the items of the array as arguments.
Or<Variant> call(const Variant &p_target, const StringName &p_method, const Array &p_args) {
	std::vector<const Variant *> args;
	for (int64_t i = 0; i < p_args.size(); i++) {
		args.push_back(static_cast<const Variant *>(gdextension_interface::array_operator_index_const(&p_args, i)));
	}
	Variant target = p_target, result;
	GDExtensionCallError error;
	target.callp(p_method, args.data(), int(args.size()), result, error);
	switch (error.error) {
		case GDEXTENSION_CALL_OK:
			return result;
		case GDEXTENSION_CALL_ERROR_INVALID_ARGUMENT:
		case GDEXTENSION_CALL_ERROR_TOO_FEW_ARGUMENTS:
		case GDEXTENSION_CALL_ERROR_TOO_MANY_ARGUMENTS:
			return FaultKind::CallArgs;
		default:
			return FaultKind::CallFailed;
	}
}

} // namespace

Or<Variant> rows::callable_call(const Callable &a0, const Array &a1) {
	return call(a0, "call", a1);
}

Variant rows::callable_callv(const Callable &a0, const Array &a1) {
	return a0.callv(a1);
}

Or<Variant> rows::object_call(ObjectRef a0, const StringName &a1, const Array &a2) {
	return call(ObjectDB::get_instance(a0.id), a1, a2);
}

Variant rows::object_get(ObjectRef a0, const StringName &a1) {
	const Object *object = ObjectDB::get_instance(a0.id);
	return object ? object->get(a1) : Variant();
}

void rows::object_set(ObjectRef a0, const StringName &a1, const Variant &a2) {
	if (Object *object = ObjectDB::get_instance(a0.id)) {
		object->set(a1, a2);
	}
}

bool rows::object_handles(ObjectRef a0, const StringName &a1) {
	bool valid = false;
	Variant(ObjectDB::get_instance(a0.id)).get_named(a1, valid);
	return valid;
}

} // namespace petrichor::library
