#include "library/item.h"
#include "library/rows.gen.h"

#include <algorithm>
#include <utility>

// The rows on dictionaries: dict.* of src/ops/library.e. A Dictionary[K, V]
// whose keys the engine tells apart as the language does is the engine's own
// (spec §6.1.2 point 3).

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
struct Key {
	Variant value;
	bool found = false;
	bool twice = false;

	Key(const Table &p_table, const Slot *p_key) :
			value(to_item(p_table.key(), p_key)) {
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

bool hand_out_values(Dictionary &r_copy) {
	const Array keys = r_copy.keys();
	for (int64_t i = 0; i < keys.size(); i++) {
		if (!hand_out(at(r_copy, keys[i]))) {
			return false;
		}
	}
	return true;
}

} // namespace

void swap_entry(Dictionary &r_table, const Variant &p_key, Variant &r_value) {
	// Dictionary::set would reject an already checked reference to a node
	// that is gone (§4.2.2, 6b1d992 core/variant/dictionary.cpp:207-216).
	std::swap(r_value, at(r_table, p_key));
}

Dictionary new_dictionary(const Type &p_key, const Type &p_value) {
	Dictionary made;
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
	const Key key(a0, a1.at);
	if (key.twice) {
		return false;
	}
	if (!key.found) {
		out.set(false);
		return true;
	}
	out.set(true);
	return lend_element(V, at(a0.shared(), key.value), out.slots);
}

bool rows::dict_key(const Type &K, const Type &, Table a0, Lent a1, OptionOut out) {
	const Key key(a0, a1.at);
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

FaultKind rows::dict_put(const Type &, const Type &V, Table a0, Lent a1, Owned a2, OptionOut out) {
	const Key key(a0, a1.at);
	if (key.twice) {
		return FaultKind::ElementType;
	}
	Dictionary &table = shared(a0);
	Variant value = into_element(std::move(a2));
	swap_entry(table, key.value, value);
	out.set(key.found && take_element(V, value, out.slots));
	return FaultKind::NONE;
}

// (K?, V?)? distinguishes a missing entry from an item that did not fit.
FaultKind rows::dict_take(const Type &K, const Type &V, Table a0, Lent a1, OptionOut out) {
	const Key key(a0, a1.at);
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
	const auto &pair = out.type.args[0]->cases[0].parts;
	const OptionOut key_out{ *pair[0].type, out.slots + pair[0].offset };
	const OptionOut value_out{ *pair[1].type, out.slots + pair[1].offset };
	key_out.set(take_item(K, name, key_out.slots));
	value_out.set(take_element(V, held, value_out.slots));
	return FaultKind::NONE;
}

Or<Container> rows::dict_keys(const Type &, const Type &, Table a0) {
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

Or<Container> rows::dict_values(const Type &, const Type &, Table a0) {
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
