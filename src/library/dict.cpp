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

// A T? in slots: the T's, then the tag, unless the T has a value to spare for
// None.
uint32_t option_width(const Type &p_type) {
	return p_type.width + (p_type.spare ? 0 : 1);
}

void none(const Type &p_type, Slot *r_slots) {
	r_slots[p_type.spare ? 0 : p_type.width] = 0;
}

void some(const Type &p_type, Slot *r_slots) {
	if (!p_type.spare) {
		r_slots[p_type.width] = 1;
	}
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

bool rows::dict_value(const Type &, const Type &V, Table a0, Lent a1, Slot *r0) {
	const Key key(a0, a1.at);
	if (key.twice) {
		return false;
	}
	if (!key.found) {
		none(V, r0);
		return true;
	}
	some(V, r0);
	return lend_item(V, at(a0.shared(), key.value), r0);
}

bool rows::dict_key(const Type &K, const Type &, Table a0, Lent a1, Slot *r0) {
	const Key key(a0, a1.at);
	if (key.twice) {
		return false;
	}
	if (!key.found) {
		none(K, r0);
		return true;
	}
	some(K, r0);
	std::copy_n(a1.at, K.width, r0);
	// The one difference that two keys of one entry can have here is the sign
	// of a zero, and the table keeps the one that it has (spec §4.4.2).
	if (type_of(key.value) == Variant::FLOAT && float_of(*a1.at) == 0) {
		const Array keys = a0.shared().keys();
		for (int64_t i = 0; i < keys.size(); i++) {
			if (type_of(keys[i]) == Variant::FLOAT && double(keys[i]) == 0) {
				r0[0] = bits_of(double(keys[i]));
			}
		}
	}
	return true;
}

FaultKind rows::dict_put(const Type &, const Type &V, Table a0, Lent a1, Owned a2, Slot *r0) {
	const Key key(a0, a1.at);
	if (key.twice) {
		return FaultKind::ElementType;
	}
	Dictionary &table = shared(a0);
	Variant value = into_item(std::move(a2));
	none(V, r0);
	swap_entry(table, key.value, value);
	if (key.found && take_item(V, value, r0)) {
		some(V, r0);
	}
	return FaultKind::NONE;
}

// ((K?, V?)?): the pair, then its tag.
FaultKind rows::dict_take(const Type &K, const Type &V, Table a0, Lent a1, Slot *r0) {
	const Key key(a0, a1.at);
	if (key.twice) {
		return FaultKind::ElementType;
	}
	Slot *r_value = r0 + option_width(K);
	r_value[option_width(V)] = key.found;
	if (!key.found) {
		return FaultKind::NONE;
	}
	Dictionary &table = shared(a0);
	Variant held = std::exchange(at(table, key.value), Variant());
	// The program gets the last hold on both, so nothing runs in here.
	Variant name = key.value;
	table.erase(key.value);
	none(K, r0);
	if (take_item(K, name, r0)) {
		some(K, r0);
	}
	none(V, r_value);
	if (take_item(V, held, r_value)) {
		some(V, r_value);
	}
	return FaultKind::NONE;
}

Or<Container> rows::dict_keys(const Type &, const Type &, Table a0) {
	return Container(a0.shared().keys());
}

Or<Container> rows::dict_values(const Type &, const Type &, Table a0) {
	return Container(a0.shared().values());
}

Container rows::dict_new(const Type &K, const Type &V) {
	return new_dictionary(K, V);
}

Container rows::dict_swap_all(const Type &, const Type &, Table a0, Owned a1) {
	Dictionary &table = shared(a0);
	Dictionary old = table.duplicate(false);
	table.assign(lent<Dictionary>(a1.lend().at));
	return old;
}

Container rows::dict_duplicate(const Type &, const Type &, Table a0) {
	return a0.shared().duplicate(false);
}

void rows::dict_freeze(const Type &, const Type &, Table a0) {
	shared(a0).make_read_only();
}

} // namespace petrichor::library
