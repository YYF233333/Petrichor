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
	if (key.type == Variant::NIL && is_gone(r_key)) {
		return dict_put_untyped_gone(table, r_key, r_value, p_replace) ? FaultKind::NONE : FaultKind::ElementType;
	}
	// A hidden key tag may make two inputs the same key. The value still
	// has to fit when the existing entry wins (§4.5.1).
	if (p_replace || !dict_has_key(table, r_key)) {
		swap_stored(table, key_of(table, r_key), r_value);
	}
	return FaultKind::NONE;
}

} // namespace

void rows::dict_raw_key(const Dictionary &a0, const Variant &a1, OptionOut out) {
	Variant converted;
	const Variant *key = nullptr;
	const bool valid = prepare_key(a0, a1, converted, key) != KeyLookup::MISS;
	if (valid) {
		new (out.slots) Variant(*key);
	}
	out.set(valid);
}

FaultKind rows::dict_raw_get(const Dictionary &a0, const Variant &a1, OptionOut out) {
	Variant value;
	const bool found = dict_get_key(a0, a1, value);
	if (found) {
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
	return dict_has_key(a0, a1);
}

Or<bool> rows::dict_raw_erase(const Dictionary &a0, const Variant &a1) {
	if (a0.is_read_only()) {
		return FaultKind::ReadOnly;
	}
	return dict_erase_key(const_cast<Dictionary &>(a0), a1);
}

Array unpack_array(const Array &p_items) {
	if (!p_items.is_read_only()) {
		return p_items;
	}
	bool copy = false;
	for (int64_t i = 0; i < p_items.size(); ++i) {
		const Variant &item = *static_cast<const Variant *>(gdextension_interface::array_operator_index_const(&p_items, i));
		if (is_packed(type_of(item))) {
			copy = true;
			break;
		}
	}
	if (!copy) {
		return p_items;
	}
	Array made;
	if (p_items.is_typed()) {
		made.set_typed(uint32_t(p_items.get_typed_builtin()), p_items.get_typed_class_name(), p_items.get_typed_script());
	}
	made.resize(p_items.size());
	for (int64_t i = 0; i < p_items.size(); ++i) {
		const Variant &item = *static_cast<const Variant *>(gdextension_interface::array_operator_index_const(&p_items, i));
		Variant placed = is_packed(type_of(item)) ? frozen_copy(item) : item;
		std::swap(*static_cast<Variant *>(gdextension_interface::array_operator_index(&made, i)), placed);
	}
	made.make_read_only();
	return made;
}

namespace {

std::vector<const Variant *> pointers(const Array &p_items, const Variant *p_first = nullptr) {
	std::vector<const Variant *> out;
	out.reserve(size_t(p_items.size()) + (p_first != nullptr));
	if (p_first) {
		out.push_back(p_first);
	}
	for (int64_t i = 0; i < p_items.size(); ++i) {
		out.push_back(static_cast<const Variant *>(gdextension_interface::array_operator_index_const(&p_items, i)));
	}
	return out;
}

Or<Variant> call(const Variant &p_target, const StringName &p_method, const Variant *const *p_args, int p_count) {
	Variant target = p_target, result;
	GDExtensionCallError error;
	target.callp(p_method, const_cast<const Variant **>(p_args), p_count, result, error);
	if (error.error != GDEXTENSION_CALL_OK) {
		return FaultKind::CallFailed;
	}
	return result;
}

Or<Variant> pass(ObjectRef p_object, const StringName &p_method, const Variant &p_member, const Array &p_args) {
	Object *object = ObjectDB::get_instance(p_object.id);
	if (!object) {
		return FaultKind::ObjectFreed;
	}
	const Array items = unpack_array(p_args);
	const auto args = pointers(items, &p_member);
	return call(Variant(object), p_method, args.data(), int(args.size()));
}

} // namespace

Or<Variant> rows::callable_call(const Callable &a0, const Array &a1) {
	const Array items = unpack_array(a1);
	const auto args = pointers(items);
	return call(Variant(a0), "call", args.data(), int(args.size()));
}

Variant rows::callable_callv(const Callable &a0, const Array &a1) {
	return a0.callv(unpack_array(a1));
}

FaultKind rows::callable_rpc(const Callable &a0, int64_t a1, const Array &a2) {
	if (a0.get_object_id() && !a0.get_object()) {
		return FaultKind::CallFailed;
	}
	const Variant peer = a1;
	const Array items = unpack_array(a2);
	const auto args = pointers(items, &peer);
	return call(Variant(a0), "rpc_id", args.data(), int(args.size())).fault ? FaultKind::CallFailed : FaultKind::NONE;
}

Or<Variant> rows::object_call(ObjectRef a0, const StringName &a1, const Array &a2) {
	Object *object = ObjectDB::get_instance(a0.id);
	if (!object) {
		return FaultKind::ObjectFreed;
	}
	const Array items = unpack_array(a2);
	const auto args = pointers(items);
	return call(Variant(object), a1, args.data(), int(args.size()));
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

void rows::object_set(ObjectRef a0, const StringName &a1, const Variant &a2) {
	if (Object *object = ObjectDB::get_instance(a0.id)) {
		set_by_name(object, a1, a2);
	}
}

void rows::object_set_deferred(ObjectRef a0, const StringName &a1, const Variant &a2) {
	if (Object *object = ObjectDB::get_instance(a0.id)) {
		object->set_deferred(a1, a2);
	}
}

bool rows::object_handles(ObjectRef a0, const StringName &a1) {
	bool valid = false;
	Variant(ObjectDB::get_instance(a0.id)).get_named(a1, valid);
	return valid;
}

} // namespace petrichor::library
