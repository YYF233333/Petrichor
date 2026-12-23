#include "library/item.h"

#include "library/hold.h"

#include <godot_cpp/classes/ref_counted.hpp>
#include <godot_cpp/core/object.hpp>

#include <algorithm>

using namespace godot;

namespace petrichor::library {

namespace {

using exec::ValueKind;

// The T of a T? of a class, which has the slots of T alone; null for another type.
const Type *maybe_object(const Type &p_type) {
	return is_option(p_type) && (p_type.kind == ValueKind::OBJECT || p_type.kind == ValueKind::BINDING) ? p_type.cases[1].parts[0].type : nullptr;
}

// An object that is gone comes out as the reference that it is, and using it is
// the error; its binding is one that has ended (spec §6.1.2 point 2).
bool lend_object(const Type &p_class, uint64_t p_id, Slot *r_slots) {
	if (p_class.kind == ValueKind::BINDING && gdextension_interface::object_get_instance_from_id(p_id)) {
		return lend_reference(p_class, p_id, r_slots);
	}
	const Object *object = ObjectDB::get_instance(p_id);
	if (object && (p_class.name != "Object" && !object->is_class(String::utf8(p_class.name.data(), int64_t(p_class.name.size()))))) {
		return false;
	}
	r_slots[0] = p_id;
	r_slots[1] = 0;
	return true;
}

// Two scripts of tags, where none can be the empty value or an empty object.
bool same_script(const Variant &a, const Variant &b) {
	const auto id = [](const Variant &p_script) { return type_of(p_script) == Variant::OBJECT ? *payload(p_script) : 0; };
	return id(a) == id(b);
}

} // namespace

bool is_native(const Type &p_type) {
	switch (p_type.kind) {
		case ValueKind::INT:
		case ValueKind::BOOL:
		case ValueKind::FLOAT:
		case ValueKind::ENUM:
		case ValueKind::ENGINE:
		case ValueKind::OBJECT:
		case ValueKind::BINDING:
			return true;
		case ValueKind::ARRAY:
		case ValueKind::DICTIONARY:
			return std::all_of(p_type.args.begin(), p_type.args.end(), [](const Type *p_arg) { return p_arg && is_native(*p_arg); });
		default:
			return false;
	}
}

namespace {

// Whether the engine's own table tells the keys apart as the language does
// (spec §6.1.2 point 3), and keeps them from changing.
bool is_native_key(const Type &p_type) {
	const Variant::Type held = Variant::Type(p_type.engine);
	return is_native(p_type) && p_type.kind != ValueKind::ARRAY && p_type.kind != ValueKind::DICTIONARY && !(p_type.kind == ValueKind::ENGINE && (held == Variant::NIL || held == Variant::ARRAY || held == Variant::DICTIONARY || is_packed(held)));
}

} // namespace

bool is_ready(const Type &p_type, std::string &r_why) {
	const bool table = p_type.kind == ValueKind::DICTIONARY;
	if (table || p_type.kind == ValueKind::ARRAY) {
		// A container of a script's objects is typed with the script, which the
		// run time does not find by its class yet.
		const bool of_script = std::any_of(p_type.args.begin(), p_type.args.end(), [](const Type *p_arg) { return p_arg && p_arg->kind == ValueKind::BINDING; });
		if (of_script || !is_native(p_type) || (table && !is_native_key(*p_type.args[0]))) {
			r_why = p_type.text;
			return false;
		}
	}
	for (const auto &now : p_type.cases) {
		for (const auto &part : now.parts) {
			if (!is_ready(*part.type, r_why)) {
				return false;
			}
		}
	}
	return true;
}

bool lend_item(const Type &p_type, const Variant &p_value, Slot *r_slots) {
	const Variant::Type held = type_of(p_value);
	const Slot *at = payload(p_value);
	const bool none = held == Variant::NIL || (held == Variant::OBJECT && !*at);
	if (const Type *inner = maybe_object(p_type)) {
		std::fill_n(r_slots, p_type.width, Slot(0));
		return none || (held == Variant::OBJECT && lend_object(*inner, *at, r_slots));
	}
	switch (p_type.kind) {
		case ValueKind::INT:
			*r_slots = *at;
			return held == Variant::INT;
		case ValueKind::ENUM:
			*r_slots = *at;
			return held == Variant::INT && std::any_of(p_type.cases.begin(), p_type.cases.end(), [&](const auto &p_case) { return p_case.value == int64_t(*at); });
		case ValueKind::BOOL:
			*r_slots = *reinterpret_cast<const uint8_t *>(at);
			return held == Variant::BOOL;
		case ValueKind::FLOAT:
			*r_slots = *at;
			return held == Variant::FLOAT;
		case ValueKind::ENGINE: {
			if (p_type.engine == Variant::NIL) {
				std::memcpy(r_slots, &p_value, sizeof(Variant));
				return true;
			}
			if (held != Variant::Type(p_type.engine)) {
				return false;
			}
			// A packed array is its pointer (src/exec/widths.txt).
			std::memcpy(r_slots, is_packed(held) ? at : inside(p_value), p_type.width * sizeof(Slot));
			return true;
		}
		case ValueKind::ARRAY: {
			if (held != Variant::ARRAY) {
				return false;
			}
			const Array &array = *reinterpret_cast<const Array *>(at);
			const Tag tag = tag_of(*p_type.args[0]);
			*r_slots = *at;
			return array.get_typed_builtin() == tag.type && array.get_typed_class_name() == tag.class_name && same_script(array.get_typed_script(), tag.script);
		}
		case ValueKind::DICTIONARY: {
			if (held != Variant::DICTIONARY) {
				return false;
			}
			const Dictionary &table = *reinterpret_cast<const Dictionary *>(at);
			const Tag key = tag_of(*p_type.args[0]), value = tag_of(*p_type.args[1]);
			*r_slots = *at;
			return table.get_typed_key_builtin() == key.type && table.get_typed_key_class_name() == key.class_name && same_script(table.get_typed_key_script(), key.script) && table.get_typed_value_builtin() == value.type && table.get_typed_value_class_name() == value.class_name && same_script(table.get_typed_value_script(), value.script);
		}
		case ValueKind::OBJECT:
		case ValueKind::BINDING:
			return !none && held == Variant::OBJECT && lend_object(p_type, *at, r_slots);
		default:
			return false;
	}
}

Variant to_item(const Type &p_type, const Slot *p_slots) {
	switch (p_type.kind) {
		case ValueKind::INT:
		case ValueKind::ENUM:
			return int64_t(*p_slots);
		case ValueKind::BOOL:
			return *p_slots != 0;
		case ValueKind::FLOAT:
			return float_of(*p_slots);
		case ValueKind::ENGINE: {
			const Variant::Type type = Variant::Type(p_type.engine);
			if (type == Variant::NIL) {
				return lent<Variant>(p_slots);
			}
			if (is_packed(type)) {
				return packed_view(type, p_slots);
			}
			Variant made;
			native(type).to_variant(made._native_ptr(), const_cast<Slot *>(p_slots));
			return made;
		}
		case ValueKind::ARRAY:
			return lent<Array>(p_slots);
		case ValueKind::DICTIONARY:
			return lent<Dictionary>(p_slots);
		case ValueKind::OBJECT:
		case ValueKind::BINDING: {
			if (!*p_slots) {
				return Variant();
			}
			if (Object *object = ObjectDB::get_instance(*p_slots)) {
				return object;
			}
			// One that is gone keeps its ObjectID, and the engine sees an empty
			// object: it follows the pointer, not the id
			// (core/variant/variant.h:174-176; 6b1d992).
			Variant gone = static_cast<Object *>(nullptr);
			std::memcpy(reinterpret_cast<char *>(&gone) + PAYLOAD, p_slots, sizeof(Slot));
			return gone;
		}
		default:
			return Variant();
	}
}

bool is_gone(const Variant &p_value) {
	return type_of(p_value) == Variant::OBJECT && *payload(p_value) && !gdextension_interface::object_get_instance_from_id(*payload(p_value));
}

Variant into_item(Owned &&p_value) {
	const Owned value = std::move(p_value);
	return to_item(value.type, value.lend().at);
}

bool take_item(const Type &p_type, Variant &r_value, Slot *r_slots) {
	Slot lend[MAX_NATIVE_WIDTH];
	if (!lend_item(p_type, r_value, lend)) {
		return false;
	}
	// A hold that the engine refuses is one on an object that is being
	// destroyed, which the Variant would not have held.
	copy_value(p_type, lend, r_slots);
	r_value = Variant();
	return true;
}

namespace {

// Whether an item can be wrong though the container is typed for it.
bool can_be_unsound(const Type &p_type) {
	switch (p_type.kind) {
		case ValueKind::ENUM:
		case ValueKind::OBJECT:
		case ValueKind::BINDING:
			return true;
		case ValueKind::ARRAY:
		case ValueKind::DICTIONARY: // It has a type of its own, which the outer one does not say.
			return true;
		default:
			return false;
	}
}

bool is_sound_item(const Type &p_type, const Variant &p_item) {
	Slot slots[MAX_NATIVE_WIDTH];
	return lend_item(p_type, p_item, slots) && ((p_type.kind != ValueKind::ARRAY && p_type.kind != ValueKind::DICTIONARY) || is_sound(p_type, slots));
}

} // namespace

bool is_sound(const Type &p_type, const Slot *p_container) {
	if (p_type.kind == ValueKind::ARRAY) {
		const Type &item = *p_type.args[0];
		const Array &array = lent<Array>(p_container);
		for (int64_t i = 0; can_be_unsound(item) && i < array.size(); i++) {
			if (!is_sound_item(item, *static_cast<const Variant *>(gdextension_interface::array_operator_index_const(&array, i)))) {
				return false;
			}
		}
		return true;
	}
	const Type &key = *p_type.args[0], &value = *p_type.args[1];
	const Dictionary &table = lent<Dictionary>(p_container);
	if (!can_be_unsound(key) && !can_be_unsound(value)) {
		return true;
	}
	const Array keys = table.keys();
	int empty = 0;
	for (int64_t i = 0; i < keys.size(); i++) {
		const Variant &name = *static_cast<const Variant *>(gdextension_interface::array_operator_index_const(&keys, i));
		empty += type_of(name) == Variant::NIL || (type_of(name) == Variant::OBJECT && !*payload(name));
		const Variant &held = *static_cast<const Variant *>(gdextension_interface::dictionary_operator_index_const(&table, name._native_ptr()));
		// Two kinds of None are two keys for the engine and one for the language.
		if (empty > 1 || !is_sound_item(key, name) || !is_sound_item(value, held)) {
			return false;
		}
	}
	return true;
}

Tag tag_of(const Type &p_type) {
	const auto typed = [](int64_t p_builtin) {
		Tag tag;
		tag.type = p_builtin;
		return tag;
	};
	if (const Type *inner = maybe_object(p_type)) {
		return class_tag(*inner);
	}
	switch (p_type.kind) {
		case ValueKind::INT:
		case ValueKind::ENUM:
			return typed(Variant::INT);
		case ValueKind::BOOL:
			return typed(Variant::BOOL);
		case ValueKind::FLOAT:
			return typed(Variant::FLOAT);
		case ValueKind::ENGINE:
			return typed(p_type.engine);
		case ValueKind::ARRAY:
			return typed(Variant::ARRAY);
		case ValueKind::DICTIONARY:
			return typed(Variant::DICTIONARY);
		case ValueKind::OBJECT:
		case ValueKind::BINDING:
			return class_tag(p_type);
		default:
			return {};
	}
}

} // namespace petrichor::library
