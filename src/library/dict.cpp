#include "library/hold.h"
#include "library/item.h"
#include "library/rows.gen.h"

#include <algorithm>
#include <utility>

// Shared dictionaries keep the engine's own keys and values. Private ones
// use the same ordered map with the two handles in item.cpp (§6.1.2).

using namespace godot;

namespace petrichor::library {

namespace {

const Variant &at(const Dictionary &p_table, const Variant &p_key) {
	return *static_cast<const Variant *>(gdextension_interface::dictionary_operator_index_const(&p_table, p_key._native_ptr()));
}

Variant &at(Dictionary &r_table, const Variant &p_key) {
	return *static_cast<Variant *>(gdextension_interface::dictionary_operator_index(&r_table, p_key._native_ptr()));
}

// The entries may be read and changed through each reference to the table.
Dictionary &shared(const Table &p_table) {
	return const_cast<Dictionary &>(p_table.shared());
}

// The key as the table has it. None is the empty value or an empty object,
// whichever is there: one entry, and an error where others have put in both
// (spec §6.1.2 point 3).
struct NativeKey {
	Variant value;
	bool found = false;
	bool twice = false;

	NativeKey(const Table &p_table, Lent p_key) :
			value(to_item(p_key.type, p_key.at)) {
		const Dictionary &table = p_table.shared();
		found = table.has(value);
		if (type_of(value) == Variant::NIL) {
			const Variant empty = static_cast<Object *>(nullptr);
			if (table.has(empty)) {
				twice = found;
				found = true;
				value = empty;
			}
		}
	}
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

// Only of a table that is not shared: `columnItem?` in lean/Front/Build/Emit/Rows.lean asks for these.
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
		Variant &value = at(r_copy, keys[i]);
		if (boxed_item(keys[i])) {
			auto copy = copy_entry(keys[i], value);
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

void swap_stored(Dictionary &r_table, const Variant &p_key, Variant &r_value) {
	// Dictionary::set would reject an already checked reference to a node
	// that is gone (§4.2.2, 6b1d992 core/variant/dictionary.cpp:207-216).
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
	if (key.twice) {
		return false;
	}
	if (!key.found) {
		out.set(false);
		return true;
	}
	out.set(true);
	return lend_item(V, at(a0.shared(), key.value), out.slots, ItemUse::TYPED);
}

std::optional<bool> rows::dict_has(const Type &, const Type &, Table a0, Lent a1) {
	if (!a0.native) {
		return a0.shared().has(probe_key(a1));
	}
	const NativeKey key(a0, a1);
	if (key.twice) {
		return std::nullopt;
	}
	return key.found;
}

bool rows::dict_key(const Type &K, const Type &, Table a0, Lent a1, OptionOut out) {
	if (!a0.native) {
		const Variant entry = a0.shared().get(probe_key(a1), Variant());
		const bool found = type_of(entry) != Variant::NIL;
		out.set(found);
		if (found) {
			std::copy_n(boxed_item(key_of_entry(entry))->at, K.width, out.slots);
		}
		return true;
	}
	const NativeKey key(a0, a1);
	if (key.twice) {
		return false;
	}
	if (!key.found) {
		out.set(false);
		return true;
	}
	out.set(true);
	std::copy_n(a1.at, K.width, out.slots);
	// The one difference that two keys of one entry can have here is the sign
	// of a zero, and the table keeps the one that it has (spec §4.4.2).
	if (type_of(key.value) == Variant::FLOAT && float_of(*a1.at) == 0) {
		const Array keys = a0.shared().keys();
		for (int64_t i = 0; i < keys.size(); i++) {
			if (type_of(keys[i]) == Variant::FLOAT && double(keys[i]) == 0) {
				out.slots[0] = bits_of(double(keys[i]));
			}
		}
	}
	return true;
}

FaultKind rows::dict_check_key(const Type &K, const Type &, Table a0, Lent a1) {
	if (!a0.native) {
		return FaultKind::NONE;
	}
	const FaultKind fault = check_item(a1, true);
	if (fault == FaultKind::BindingTerminated) {
		// A hit keeps the stored key. Check the current script before asking
		// the engine, which reports an error for a key outside its tag.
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
			auto key = freeze_key(a1);
			if (!key) {
				return FaultKind::HoldRefused;
			}
			at(shared(a0), *key) = mapped_value(*key, std::move(a2));
		}
		out.set(old.has_value());
		return FaultKind::NONE;
	}
	if (const FaultKind fault = check_item(a2.lend()); fault != FaultKind::NONE) {
		return fault;
	}
	const NativeKey key(a0, a1);
	if (key.twice) {
		return FaultKind::ElementType;
	}
	Dictionary &table = shared(a0);
	Variant value = to_item(V, a2.lend().at);
	swap_stored(table, key.value, value);
	out.set(key.found && take_item(V, value, out.slots, ItemUse::TYPED));
	return FaultKind::NONE;
}

// (K?, V?)? distinguishes a missing entry from an item that did not fit.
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
	if (key.twice) {
		return FaultKind::ElementType;
	}
	out.set(key.found);
	if (!key.found) {
		return FaultKind::NONE;
	}
	Dictionary &table = shared(a0);
	Variant held = std::exchange(at(table, key.value), Variant());
	// The program gets the last hold on both, so nothing runs in here.
	Variant name = key.value;
	table.erase(key.value);
	key_out.set(take_item(K, name, key_out.slots));
	value_out.set(take_item(V, held, value_out.slots, ItemUse::TYPED));
	return FaultKind::NONE;
}

Or<Container> rows::dict_key_refs(const Type &K, const Type &, const Type &result, Table a0) {
	return references(K, result, a0.shared().keys(), true);
}

Or<Container> rows::dict_value_refs(const Type &, const Type &V, const Type &result, Table a0) {
	return references(V, result, a0.shared().values(), a0.shared().is_read_only());
}

Or<Container> rows::dict_keys(const Type &K, const Type &, Table a0) {
	if (!a0.native) {
		return listed(K, a0.shared().keys(), true);
	}
	return Container(a0.shared().keys());
}

Or<Array> rows::dict_raw_values(const Dictionary &a0) {
	Array values = a0.values();
	if (a0.is_read_only()) {
		for (int64_t i = 0; i < values.size(); i++) {
			if (!hand_out(values[i])) {
				return FaultKind::HoldRefused;
			}
		}
	}
	return values;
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
	Dictionary copy = a0.duplicate(false);
	if (a0.is_read_only() && !hand_out_values(copy)) {
		return FaultKind::HoldRefused;
	}
	return copy;
}

Container rows::dict_new(const Type &K, const Type &V) {
	return new_dictionary(K, V);
}

// With matching tags assign copies the map, keeping freed keys (6b1d992 core/variant/dictionary.cpp:441-454,648-651).
Or<Container> rows::dict_duplicate(const Type &K, const Type &V, Table a0) {
	Dictionary copy = new_dictionary(K, V);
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
