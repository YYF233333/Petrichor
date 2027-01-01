#include "library/hold.h"
#include "library/item.h"
#include "library/rows.gen.h"

#include <godot_cpp/core/object.hpp>

#include <algorithm>
#include <utility>
#include <vector>

using namespace godot;

namespace petrichor::library {

namespace {

const Variant &at(const Dictionary &p_table, const Variant &p_key) {
	return *static_cast<const Variant *>(gdextension_interface::dictionary_operator_index_const(&p_table, p_key._native_ptr()));
}

Variant &at(Dictionary &r_table, const Variant &p_key) {
	return *static_cast<Variant *>(gdextension_interface::dictionary_operator_index(&r_table, p_key._native_ptr()));
}

Dictionary &shared(const Table &p_table) {
	return const_cast<Dictionary &>(p_table.shared());
}

bool object_is_class(const Object *p_object, const StringName &p_class) {
	static const StringName root("Object");
	return p_class.is_empty() || p_class == root || p_object->is_class(p_class);
}

struct NativeKey {
	Variant value;
	bool found = false;

	NativeKey(const Table &p_table, Lent p_key) :
			value(to_item(p_key.type, p_key.at)),
			found(p_table.shared().has(value)) {}
};

Or<Container> listed(const Type &p_type, const Array &p_items, bool p_protect) {
	Array result = new_array(p_type);
	result.resize(p_items.size());
	std::vector<Slot> slots(p_protect ? 0 : std::max(1u, p_type.width));
	for (int64_t i = 0; i < p_items.size(); ++i) {
		Variant item = p_items[i];
		if (p_protect) {
			if (!hand_out(item)) {
				return FaultKind::HoldRefused;
			}
		} else {
			const Lent v = *boxed_item(item);
			if (!copy_value(p_type, v.at, slots.data())) {
				return FaultKind::HoldRefused;
			}
			item = into_element(Owned(p_type, slots.data()));
		}
		std::swap(result[i], item);
	}
	return Container(std::move(result));
}

Or<Container> references(const Type &p_type, const Type &p_result, const Array &p_items, bool p_protect) {
	const Type &record = *p_result.args[0];
	Array refs;
	refs.resize(p_items.size());
	std::vector<Slot> slots(std::max(1u, p_type.width));
	for (int64_t i = 0; i < p_items.size(); ++i) {
		if (!copy_value(p_type, boxed_item(p_items[i])->at, slots.data())) {
			return FaultKind::HoldRefused;
		}
		refs[i] = into_element(Owned(record, slots.data()));
	}
	if (p_protect) {
		refs.make_read_only();
	}
	return Container(std::move(refs));
}

bool hand_out_values(Dictionary &r_copy) {
	const Array keys = r_copy.keys();
	for (int64_t i = 0; i < keys.size(); i++) {
		const Variant &key = *static_cast<const Variant *>(gdextension_interface::array_operator_index_const(&keys, i));
		Variant &value = at(r_copy, key);
		if (boxed_item(key)) {
			auto copy = copy_entry(key, value);
			if (!copy) {
				return false;
			}
			value = std::move(*copy);
		} else if (!hand_out(value)) {
			return false;
		}
	}
	return true;
}

} // namespace

Dictionary same_typed_dictionary(const Dictionary &p_from) {
	Dictionary made;
	if (p_from.is_typed()) {
		made.set_typed(uint32_t(p_from.get_typed_key_builtin()), p_from.get_typed_key_class_name(), p_from.get_typed_key_script(),
				uint32_t(p_from.get_typed_value_builtin()), p_from.get_typed_value_class_name(), p_from.get_typed_value_script());
	}
	return made;
}

bool prepare_key(const Dictionary &p_table, const Variant &p_key, Variant &r_converted, const Variant *&r_out) {
	r_out = &p_key;
	const Variant::Type want = Variant::Type(p_table.get_typed_key_builtin());
	const Variant::Type have = type_of(p_key);
	if (want == Variant::NIL) {
		return true;
	}
	if (want == Variant::OBJECT) {
		if (have == Variant::NIL) {
			return true;
		}
		if (have != Variant::OBJECT) {
			return false;
		}
		const uint64_t id = *payload(p_key);
		if (!id) {
			return true;
		}
		const StringName cls = p_table.get_typed_key_class_name();
		const Variant script = p_table.get_typed_key_script();
		if (script.booleanize() && pet_matches_tag(id, cls, script)) {
			return true;
		}
		const Object *object = ObjectDB::get_instance(id);
		if (!object) {
			return false;
		}
		return object_is_class(object, cls) && (!script.booleanize() || has_script(object, script));
	}
	if (have == want) {
		return true;
	}
	r_converted = p_key;
	if (!receive({ want, {}, {} }, r_converted)) {
		return false;
	}
	r_out = &r_converted;
	return true;
}

bool dict_has_key(const Dictionary &p_table, const Variant &p_key) {
	Variant converted;
	const Variant *key = nullptr;
	return prepare_key(p_table, p_key, converted, key) && p_table.has(*key);
}

bool dict_get_key(const Dictionary &p_table, const Variant &p_key, Variant &r_value) {
	Variant converted;
	const Variant *key = nullptr;
	if (!prepare_key(p_table, p_key, converted, key) || !p_table.has(*key)) {
		return false;
	}
	r_value = at(p_table, *key);
	return true;
}

bool dict_erase_key(Dictionary &r_table, const Variant &p_key) {
	Variant converted;
	const Variant *key = nullptr;
	return prepare_key(r_table, p_key, converted, key) && r_table.erase(*key);
}

void swap_stored(Dictionary &r_table, const Variant &p_key, Variant &r_value) {
	std::swap(r_value, at(r_table, p_key));
}

Dictionary new_dictionary(const Type &p_key, const Type &p_value) {
	Dictionary made;
	if (!is_native_table(p_key, p_value)) {
		return made;
	}
	const Tag key = tag_of(p_key), value = tag_of(p_value);
	if (key.type != Variant::NIL || value.type != Variant::NIL) {
		made.set_typed(uint32_t(key.type), key.class_name, key.script, uint32_t(value.type), value.class_name, value.script);
	}
	return made;
}

int64_t rows::dict_size(const Type &, const Type &, Table a0) {
	return a0.shared().size();
}

bool rows::dict_writable(const Type &, const Type &, Table a0) {
	return !a0.shared().is_read_only();
}

bool rows::dict_value(const Type &, const Type &V, Table a0, Lent a1, OptionOut out) {
	if (!a0.native) {
		const Variant entry = a0.shared().get(probe_key(a1), Variant());
		const auto value = boxed_item(entry);
		out.set(value.has_value());
		if (value) {
			std::copy_n(value->at, V.width, out.slots);
		}
		return true;
	}
	const NativeKey key(a0, a1);
	if (!key.found) {
		out.set(false);
		return true;
	}
	out.set(true);
	return lend_item(V, at(a0.shared(), key.value), out.slots, ItemUse::TYPED);
}

bool rows::dict_has(const Type &, const Type &, Table a0, Lent a1) {
	if (!a0.native) {
		return a0.shared().has(probe_key(a1));
	}
	return NativeKey(a0, a1).found;
}

FaultKind rows::dict_key(const Type &K, const Type &, Table a0, Lent a1, OptionOut out) {
	if (!a0.native) {
		const Variant entry = a0.shared().get(probe_key(a1), Variant());
		const bool found = type_of(entry) != Variant::NIL;
		out.set(found);
		if (found && !copy_value(K, boxed_item(key_of_entry(entry))->at, out.slots)) {
			return FaultKind::HoldRefused;
		}
		return FaultKind::NONE;
	}
	const NativeKey key(a0, a1);
	if (!key.found) {
		out.set(false);
		return FaultKind::NONE;
	}
	out.set(true);
	if (!copy_value(K, a1.at, out.slots)) {
		return FaultKind::HoldRefused;
	}
	if (type_of(key.value) == Variant::FLOAT && float_of(*a1.at) == 0) {
		const Array keys = a0.shared().keys();
		for (int64_t i = 0; i < keys.size(); i++) {
			if (type_of(keys[i]) == Variant::FLOAT && double(keys[i]) == 0) {
				out.slots[0] = bits_of(double(keys[i]));
			}
		}
	}
	return FaultKind::NONE;
}

FaultKind rows::dict_check_key(const Type &K, const Type &, Table a0, Lent a1) {
	if (!a0.native) {
		return FaultKind::NONE;
	}
	const FaultKind fault = check_item(a1, true);
	if (fault == FaultKind::BindingTerminated) {
		const Type *inner = maybe_object(K);
		Slot current[exec::width::BINDING];
		if (lend_reference(inner ? *inner : K, a1.at[0], current) && a0.shared().has(to_item(K, a1.at))) {
			return FaultKind::NONE;
		}
	}
	return fault;
}

FaultKind rows::dict_put(const Type &, const Type &V, Table a0, Lent a1, Owned a2, OptionOut out) {
	if (!a0.native) {
		const Variant entry = a0.shared().get(probe_key(a1), Variant());
		const auto old = boxed_item(entry);
		if (old) {
			if (!copy_value(V, old->at, out.slots)) {
				return FaultKind::HoldRefused;
			}
			const Variant &key = key_of_entry(entry);
			at(shared(a0), key) = mapped_value(key, std::move(a2));
		} else {
			std::vector<Slot> slots(std::max(1u, a1.type.width));
			if (!copy_value(a1.type, a1.at, slots.data())) {
				return FaultKind::HoldRefused;
			}
			const Variant key = stored_key(Owned(a1.type, slots.data()));
			at(shared(a0), key) = mapped_value(key, std::move(a2));
		}
		out.set(old.has_value());
		return FaultKind::NONE;
	}
	if (const FaultKind fault = check_item(a2.lend()); fault != FaultKind::NONE) {
		return fault;
	}
	const NativeKey key(a0, a1);
	Dictionary &table = shared(a0);
	Variant value = to_item(V, a2.lend().at);
	swap_stored(table, key.value, value);
	out.set(key.found && take_item(V, value, out.slots, ItemUse::TYPED));
	return FaultKind::NONE;
}

FaultKind rows::dict_take(const Type &K, const Type &V, Table a0, Lent a1, OptionOut out) {
	const auto &pair = out.type.args[0]->cases[0].parts;
	const OptionOut key_out{ *pair[0].type, out.slots + pair[0].offset };
	const OptionOut value_out{ *pair[1].type, out.slots + pair[1].offset };
	if (!a0.native) {
		const Variant entry = a0.shared().get(probe_key(a1), Variant());
		const auto value = boxed_item(entry);
		out.set(value.has_value());
		if (value) {
			const Variant name = key_of_entry(entry);
			if (!copy_value(K, boxed_item(name)->at, key_out.slots)) {
				return FaultKind::HoldRefused;
			}
			if (!copy_value(V, value->at, value_out.slots)) {
				Owned::release(K, key_out.slots);
				return FaultKind::HoldRefused;
			}
			key_out.set(true);
			value_out.set(true);
			shared(a0).erase(name);
		}
		return FaultKind::NONE;
	}
	const NativeKey key(a0, a1);
	out.set(key.found);
	if (!key.found) {
		return FaultKind::NONE;
	}
	Dictionary &table = shared(a0);
	Variant held = std::exchange(at(table, key.value), Variant());
	Variant name = key.value;
	table.erase(key.value);
	key_out.set(take_item(K, name, key_out.slots));
	value_out.set(take_item(V, held, value_out.slots, ItemUse::TYPED));
	return FaultKind::NONE;
}

Or<Container> rows::dict_key_refs(const Type &K, const Type &, const Type &result, Table a0) {
	return references(K, result, a0.shared().keys(), a0.shared().is_read_only());
}

Or<Container> rows::dict_value_refs(const Type &, const Type &V, const Type &result, Table a0) {
	return references(V, result, a0.shared().values(), a0.shared().is_read_only());
}

static Or<Array> hand_out_items(Array p_items, bool p_read_only) {
	if (p_read_only) {
		for (int64_t i = 0; i < p_items.size(); i++) {
			if (!hand_out(p_items[i])) {
				return FaultKind::HoldRefused;
			}
		}
	}
	return p_items;
}

Or<Array> rows::dict_raw_keys(const Dictionary &a0) {
	return hand_out_items(a0.keys(), a0.is_read_only());
}

Or<Container> rows::dict_keys(const Type &K, const Type &, Table a0) {
	if (!a0.native) {
		return listed(K, a0.shared().keys(), a0.shared().is_read_only());
	}
	auto keys = dict_raw_keys(a0.shared());
	if (keys.fault) {
		return Or<Container>::raised(keys.fault);
	}
	return Container(std::move(keys.value));
}

Or<Array> rows::dict_raw_values(const Dictionary &a0) {
	return hand_out_items(a0.values(), a0.is_read_only());
}

Or<Container> rows::dict_values(const Type &, const Type &V, Table a0) {
	if (!a0.native) {
		return listed(V, a0.shared().values(), a0.shared().is_read_only());
	}
	auto values = dict_raw_values(a0.shared());
	if (values.fault) {
		return Or<Container>::raised(values.fault);
	}
	return Container(std::move(values.value));
}

Or<Dictionary> rows::dict_raw_duplicate(const Dictionary &a0) {
	Dictionary copy = same_typed_dictionary(a0);
	copy.assign(a0);
	if (a0.is_read_only() && !hand_out_values(copy)) {
		return FaultKind::HoldRefused;
	}
	return copy;
}

Container rows::dict_new(const Type &K, const Type &V) {
	return new_dictionary(K, V);
}

Or<Container> rows::dict_duplicate(const Type &, const Type &, Table a0) {
	Dictionary copy = same_typed_dictionary(a0.shared());
	copy.assign(a0.shared());
	if (a0.shared().is_read_only() && !hand_out_values(copy)) {
		return FaultKind::HoldRefused;
	}
	return Container(std::move(copy));
}

Container rows::dict_swap_all(const Type &K, const Type &V, Table a0, Owned a1) {
	Container old = dict_duplicate(K, V, a0).value;
	shared(a0).assign(lent<Dictionary>(a1.lend().at));
	return old;
}

void rows::dict_freeze(const Type &, const Type &, Table a0) {
	shared(a0).make_read_only();
}

} // namespace petrichor::library
