#include "library/item.h"

#include "exec/function.h"
#include "library/hold.h"
#include "library/walk.h"

#include <godot_cpp/classes/class_db_singleton.hpp>
#include <godot_cpp/classes/ref_counted.hpp>
#include <godot_cpp/core/object.hpp>
#include <godot_cpp/variant/callable_custom.hpp>

#include <algorithm>
#include <functional>
#include <unordered_set>

using namespace godot;

namespace petrichor::library {

namespace {

using exec::ValueKind;

bool boxed(const Type &p_type) {
	switch (p_type.kind) {
		case ValueKind::TUPLE:
		case ValueKind::SUM:
		case ValueKind::TASK:
		case ValueKind::SIGNAL:
		case ValueKind::FUNC:
			return !crosses(p_type, Place::ITEM);
		default:
			return false;
	}
}

// The private handle shares one immutable value across copies of the Variant.
// Its last owner releases the fields (6b1d992 core/variant/callable.cpp:424-444).
class Element : public CallableCustom {
	std::vector<Slot> slots;
	Lent value;

	static bool equal(const CallableCustom *p_a, const CallableCustom *p_b) { return p_a == p_b; }
	static bool less(const CallableCustom *p_a, const CallableCustom *p_b) { return std::less<>()(p_a, p_b); }

public:
	explicit Element(Owned &&p_value) :
			slots(std::max(1u, p_value.type.width)), value(p_value.type, slots.data()) {
		p_value.into(slots.data());
	}
	explicit Element(Lent p_value) :
			value(p_value) {}
	~Element() override {
		if (!slots.empty()) {
			Owned::release(value.type, slots.data());
		}
	}

	Lent lend() const { return value; }
	uint32_t hash() const override { return uint32_t(uintptr_t(this)); }
	String get_as_text() const override { return "<Petrichor value>"; }
	CompareEqualFunc get_compare_equal_func() const override { return equal; }
	CompareLessFunc get_compare_less_func() const override { return less; }
	ObjectID get_object() const override { return ObjectID(); }
	bool is_valid() const override { return false; }
	void call(const Variant **, int, Variant &, GDExtensionCallError &r_error) const override {
		r_error = { GDEXTENSION_CALL_ERROR_INVALID_METHOD, 0, 0 };
	}
};

// Only a lookup borrows its slots. A stored key owns the frozen graph.
class Key final : public Element {
	Node node() const { return node_of(lend().type, lend().at); }
	static bool equal(const CallableCustom *p_a, const CallableCustom *p_b) {
		return same_key(static_cast<const Key *>(p_a)->node(), static_cast<const Key *>(p_b)->node());
	}

public:
	using Element::Element;
	uint32_t hash() const override { return hash_of(node()); }
	CompareEqualFunc get_compare_equal_func() const override { return equal; }
};

// Dictionary lookup exposes only the value. Keep the original key reachable
// through it, including on a hit with a different spelling (§4.4.4).
class Mapped final : public Element {
public:
	const Variant key;
	Mapped(const Variant &p_key, Owned &&p_value) :
			Element(std::move(p_value)), key(p_key) {}
};

// An object that is gone comes out as the reference that it is, and using it is
// the error; its binding is one that has ended (spec §6.1.2 point 2).
bool lend_object(const Type &p_class, uint64_t p_id, Slot *r_slots, ItemUse p_use) {
	if (p_class.kind == ValueKind::BINDING && gdextension_interface::object_get_instance_from_id(p_id)) {
		return lend_reference(p_class, p_id, r_slots);
	}
	const Object *object = ObjectDB::get_instance(p_id);
	if (object && (p_class.name != "Object" && !object->is_class(String::utf8(p_class.name.data(), int64_t(p_class.name.size()))))) {
		return false;
	}
	if (object && (p_use == ItemUse::PROBE || p_use == ItemUse::DECODE) && !p_class.args.empty() && !has_root(p_id, *p_class.args[0])) {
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

bool is_container(const Type &p_type) {
	return p_type.kind == ValueKind::ARRAY || p_type.kind == ValueKind::DICTIONARY;
}

} // namespace

bool is_callable(const Type &p_function, bool p_returns) {
	const auto passes = [](const Type *p_part) { return p_part && crosses(*p_part); };
	const exec::Signature all(p_function);
	return std::all_of(all.params.begin(), all.params.end(), passes) && (!all.rest || passes(all.rest)) &&
			(!p_returns || (all.result && all.result->text == "()") || passes(all.result));
}

// The engine's own table has to tell the keys apart as the language does, and to keep them from
// changing (spec §6.1.2 point 3). It knows two functions with one target as one (§6.3.3 point 1).
bool crosses(const Type &p_type, Place p_place) {
	const bool key = p_place == Place::KEY;
	switch (p_type.kind) {
		case ValueKind::INT:
		case ValueKind::BOOL:
		case ValueKind::FLOAT:
		case ValueKind::ENUM:
		case ValueKind::OBJECT:
		case ValueKind::BINDING:
			return true;
		case ValueKind::ENGINE: {
			const Variant::Type held = Variant::Type(p_type.engine);
			return !key || (held != Variant::NIL && held != Variant::SIGNAL && held != Variant::ARRAY && held != Variant::DICTIONARY && !is_packed(held));
		}
		case ValueKind::SUM: {
			const Type *inner = is_option(p_type) ? p_type.args[0] : nullptr;
			return maybe_object(p_type) || (p_place == Place::VALUE && inner && !can_be_nil(*inner) && crosses(*inner));
		}
		case ValueKind::ARRAY:
			return !key && p_type.args[0] && crosses(*p_type.args[0], Place::ITEM);
		case ValueKind::DICTIONARY:
			return !key && p_type.args[0] && p_type.args[1] && is_native_table(*p_type.args[0], *p_type.args[1]);
		case ValueKind::FUNC: {
			using Answer = Type::Answer;
			if (p_place != Place::ITEM) {
				return false;
			}
			// Each read and write of an item asks.
			Answer known = p_type.callable.load(std::memory_order_relaxed);
			if (known == Answer::NONE) {
				known = is_callable(p_type, true) ? Answer::YES : Answer::NO;
				p_type.callable.store(known, std::memory_order_relaxed);
			}
			return known == Answer::YES;
		}
		default:
			return false;
	}
}

static bool is_ready(const Type &p_type, std::string &r_why, std::unordered_set<const Type *> &r_seen) {
	if (p_type.body && !r_seen.insert(&p_type).second) {
		return true;
	}
	if (is_container(p_type)) {
		// A class of another file has no program here yet.
		for (const Type *item : p_type.args) {
			if (item && boxed(*item)) {
				continue;
			}
			if (item && (is_container(*item) || item->kind == ValueKind::FUNC)) {
				if (!is_ready(*item, r_why, r_seen)) {
					return false;
				}
			} else if (!item || !crosses(*item, Place::ITEM) || !knows_class(*item)) {
				r_why = p_type.text;
				return false;
			}
		}
	}
	if (p_type.kind == ValueKind::FUNC) {
		// What a call from the host passes.
		const exec::Signature all(p_type);
		std::vector<const Type *> parts = all.params;
		parts.insert(parts.end(), { all.rest, all.result });
		return std::all_of(parts.begin(), parts.end(), [&](const Type *p_part) { return !p_part || !crosses(*p_part) || is_ready(*p_part, r_why, r_seen); });
	}
	for (const auto &now : p_type.cases) {
		for (const auto &part : now.parts) {
			if (!is_ready(*part.type, r_why, r_seen)) {
				return false;
			}
		}
	}
	return true;
}

bool is_ready(const Type &p_type, std::string &r_why) {
	std::unordered_set<const Type *> seen;
	return is_ready(p_type, r_why, seen);
}

bool lend_item(const Type &p_type, const Variant &p_value, Slot *r_slots, ItemUse p_use) {
	const Variant::Type held = type_of(p_value);
	const Slot *at = payload(p_value);
	switch (p_type.kind) {
		case ValueKind::SUM: {
			const Type *inner = maybe_object(p_type);
			if (!inner) {
				return false;
			}
			const bool none = held == Variant::NIL || (held == Variant::OBJECT && !*at);
			OptionOut{ p_type, r_slots }.set(!none);
			return none || (held == Variant::OBJECT && lend_object(*inner, *at, r_slots, p_use));
		}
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
			const Type &item = *p_type.args[0];
			const Tag tag = tag_of(item);
			if (array.get_typed_builtin() != tag.type) {
				return false;
			}
			*r_slots = *at;
			const StringName name = array.get_typed_class_name();
			const Variant script = array.get_typed_script();
			if (name == tag.class_name && same_script(script, tag.script)) {
				return true;
			}
			// Only an existing typed view can keep find_children's Node label (§6.2).
			return p_use == ItemUse::TYPED && (item.kind == ValueKind::OBJECT || item.kind == ValueKind::BINDING) &&
					name == StringName("Node") && same_script(script, Variant()) && ClassDBSingleton::get_singleton()->is_parent_class(tag.class_name, name);
		}
		case ValueKind::DICTIONARY: {
			if (held != Variant::DICTIONARY) {
				return false;
			}
			if (p_use == ItemUse::TYPED && !crosses(p_type, Place::ITEM)) {
				*r_slots = *at;
				return true;
			}
			const Dictionary &table = *reinterpret_cast<const Dictionary *>(at);
			const Tag key = tag_of(*p_type.args[0]), value = tag_of(*p_type.args[1]);
			*r_slots = *at;
			return table.get_typed_key_builtin() == key.type && table.get_typed_key_class_name() == key.class_name && same_script(table.get_typed_key_script(), key.script) && table.get_typed_value_builtin() == value.type && table.get_typed_value_class_name() == value.class_name && same_script(table.get_typed_value_script(), value.script);
		}
		case ValueKind::OBJECT:
		case ValueKind::BINDING:
			return held == Variant::OBJECT && *at && lend_object(p_type, *at, r_slots, p_use);
		case ValueKind::FUNC: {
			const auto own = held == Variant::CALLABLE ? granted_in(*static_cast<const Callable *>(inside(p_value))) : std::nullopt;
			if (!own || &own->type != &p_type) {
				return false;
			}
			*r_slots = *own->at;
			return true;
		}
		default:
			return false;
	}
}

// A freed object keeps its ID except as a new key, which the engine can refuse
// (6b1d992 core/variant/container_type_validate.cpp:53-65).
FaultKind check_item(Lent p_value, bool p_key) {
	const Type *inner = maybe_object(p_value.type);
	if (inner && p_value.type.case_of(p_value.at).parts.empty()) {
		return FaultKind::NONE;
	}
	const auto kind = inner ? inner->kind : p_value.type.kind;
	if (kind == ValueKind::BINDING && p_value.at[0] && !binding_holds(p_value.at[1])) {
		if (p_key || gdextension_interface::object_get_instance_from_id(p_value.at[0])) {
			return FaultKind::BindingTerminated;
		}
	}
	if (p_key && kind == ValueKind::OBJECT && p_value.at[0] && !gdextension_interface::object_get_instance_from_id(p_value.at[0])) {
		return FaultKind::ObjectFreed;
	}
	return FaultKind::NONE;
}

Variant to_item(const Type &p_type, const Slot *p_slots) {
	switch (p_type.kind) {
		case ValueKind::SUM:
			if (const Type *inner = maybe_object(p_type)) {
				return p_type.case_of(p_slots).parts.empty() ? Variant() : to_item(*inner, p_slots);
			}
			return Variant();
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
			return gone_item(*p_slots);
		}
		case ValueKind::FUNC:
			return callable_of(Lent(p_type, p_slots));
		default:
			return Variant();
	}
}

Variant gone_item(Slot p_id) {
	Variant gone = static_cast<Object *>(nullptr);
	std::memcpy(reinterpret_cast<char *>(&gone) + PAYLOAD, &p_id, sizeof(Slot));
	return gone;
}

bool is_gone(const Variant &p_value) {
	return type_of(p_value) == Variant::OBJECT && *payload(p_value) && !gdextension_interface::object_get_instance_from_id(*payload(p_value));
}

std::optional<Lent> boxed_item(const Variant &p_value) {
	if (type_of(p_value) == Variant::CALLABLE) {
		const auto &handle = *static_cast<const Callable *>(inside(p_value));
		if (const auto *item = dynamic_cast<const Element *>(handle.get_custom())) {
			return item->lend();
		}
	}
	return std::nullopt;
}

Variant probe_key(Lent p_value) {
	return Callable(memnew(Key(p_value)));
}

Variant stored_key(Owned &&p_value) {
	return Callable(memnew(Key(std::move(p_value))));
}

Variant mapped_value(const Variant &p_key, Owned &&p_value) {
	return Callable(memnew(Mapped(p_key, std::move(p_value))));
}

const Variant &key_of_entry(const Variant &p_value) {
	return static_cast<const Mapped *>(static_cast<const Callable *>(inside(p_value))->get_custom())->key;
}

Variant into_element(Owned &&p_value) {
	if (boxed(p_value.type)) {
		return Callable(memnew(Element(std::move(p_value))));
	}
	const Owned value = std::move(p_value);
	return to_item(value.type, value.lend().at);
}

bool lend_element(const Type &p_type, const Variant &p_value, Slot *r_slots) {
	if (!boxed(p_type)) {
		return lend_item(p_type, p_value, r_slots, ItemUse::TYPED);
	}
	const auto item = boxed_item(p_value);
	if (!item || &item->type != &p_type) {
		return false;
	}
	std::copy_n(item->at, p_type.width, r_slots);
	return true;
}

bool take_element(const Type &p_type, Variant &r_value, Slot *r_slots) {
	if (!boxed(p_type)) {
		return take_item(p_type, r_value, r_slots, ItemUse::TYPED);
	}
	const auto item = boxed_item(r_value);
	if (!item || &item->type != &p_type || !copy_value(p_type, item->at, r_slots)) {
		return false;
	}
	r_value = Variant();
	return true;
}

bool take_item(const Type &p_type, Variant &r_value, Slot *r_slots, ItemUse p_use) {
	Slot lend[MAX_NATIVE_WIDTH];
	if (!lend_item(p_type, r_value, lend, p_use)) {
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
	if (maybe_object(p_type)) {
		return true;
	}
	switch (p_type.kind) {
		case ValueKind::ENUM:
		case ValueKind::OBJECT:
		case ValueKind::BINDING:
		case ValueKind::FUNC:
			return true;
		case ValueKind::ARRAY:
		case ValueKind::DICTIONARY: // It has a type of its own, which the outer one does not say.
			return true;
		default:
			return false;
	}
}

} // namespace

bool is_sound_item(const Type &p_type, const Variant &p_item, ItemUse p_use) {
	Slot slots[MAX_NATIVE_WIDTH];
	return (p_use != ItemUse::PROBE || !is_gone(p_item)) && lend_item(p_type, p_item, slots, p_use) && (!is_container(p_type) || is_sound(p_type, slots, p_use));
}

bool is_sound(const Type &p_type, const Slot *p_container, ItemUse p_use) {
	if (p_type.kind == ValueKind::ARRAY) {
		const Type &item = *p_type.args[0];
		const Array &array = lent<Array>(p_container);
		for (int64_t i = 0; can_be_unsound(item) && i < array.size(); i++) {
			if (!is_sound_item(item, *static_cast<const Variant *>(gdextension_interface::array_operator_index_const(&array, i)), p_use)) {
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
	const Entries entries(table);
	int empty = 0;
	for (int64_t i = 0; i < entries.size; i++) {
		const Variant &name = entries.key(i);
		empty += type_of(name) == Variant::NIL || (type_of(name) == Variant::OBJECT && !*payload(name));
		// Two kinds of None are two keys for the engine and one for the language.
		if (empty > 1 || !is_sound_item(key, name, p_use) || !is_sound_item(value, entries.value(i), p_use)) {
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
		case ValueKind::FUNC:
			return crosses(p_type, Place::ITEM) ? typed(Variant::CALLABLE) : Tag();
		default:
			return {};
	}
}

} // namespace petrichor::library
