#include "library/hold.h"
#include "library/item.h"
#include "library/rows.gen.h"

#include <godot_cpp/core/object.hpp>

#include <algorithm>
#include <mutex>
#include <thread>
#include <unordered_map>
#include <utility>
#include <vector>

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

// Verified once against core/templates/pair.h:64-66 (KeyValue: key before value).
bool key_before_value() {
	static const bool ok = []() {
		Dictionary probe;
		constexpr int64_t first = 0x506574726963686fLL;
		constexpr int64_t second = 0x4b65795377617032LL;
		constexpr int64_t stored = 0x56616c7565536c74LL;
		Variant &slot = at(probe, Variant(first));
		slot = stored;
		Variant *key = &slot - 1;
		if (type_of(*key) != Variant::INT || int64_t(*key) != first) {
			return false;
		}
		*key = second;
		Dictionary check;
		check.assign(probe);
		return check.size() == 1 && check.has(second) && !check.has(first) && int64_t(check[second]) == stored;
	}();
	return ok;
}

int64_t find_object_index(const Array &p_keys, uint64_t p_id) {
	const int64_t count = p_keys.size();
	for (int64_t i = 0; i < count; i++) {
		const Variant &entry = *static_cast<const Variant *>(gdextension_interface::array_operator_index_const(&p_keys, i));
		if (type_of(entry) == Variant::OBJECT && *payload(entry) == p_id) {
			return i;
		}
	}
	return -1;
}

int64_t find_object_index(const Entries &p_entries, uint64_t p_id) {
	for (int64_t i = 0; i < p_entries.size; i++) {
		const Variant &entry = p_entries.key(i);
		if (type_of(entry) == Variant::OBJECT && *payload(entry) == p_id) {
			return i;
		}
	}
	return -1;
}

bool has_both_empty(const Dictionary &p_table) {
	const Variant::Type want = Variant::Type(p_table.get_typed_key_builtin());
	if (want != Variant::NIL && want != Variant::OBJECT) {
		return false;
	}
	return p_table.has(Variant()) && p_table.has(Variant(static_cast<Object *>(nullptr)));
}

bool is_object_key(const Type &p_type) {
	const Type *inner = maybe_object(p_type);
	const Type &key = inner ? *inner : p_type;
	return key.kind == exec::ValueKind::OBJECT || key.kind == exec::ValueKind::BINDING;
}

bool owns_unshared_heap(Variant::Type p_type) {
	return p_type == Variant::TRANSFORM2D || p_type == Variant::AABB || p_type == Variant::BASIS ||
			p_type == Variant::TRANSFORM3D || p_type == Variant::PROJECTION;
}

std::mutex stash_mutex;
std::unordered_map<std::thread::id, Variant> bypass_stash;

const Variant &stash_variant(const Variant &p_value) {
	std::lock_guard<std::mutex> lock(stash_mutex);
	Variant &slot = bypass_stash[std::this_thread::get_id()];
	slot = p_value;
	return slot;
}

bool erase_at(Dictionary &r_table, int64_t p_index, Variant *r_key, Variant *r_value) {
	const Entries entries(r_table);
	if (p_index < 0 || p_index >= entries.size) {
		return false;
	}
	if (r_key) {
		*r_key = entries.key(p_index);
	}
	if (r_value) {
		*r_value = entries.value(p_index);
	}
	std::vector<std::pair<Variant, Variant>> kept;
	kept.reserve(size_t(entries.size - 1));
	for (int64_t i = 0; i < entries.size; i++) {
		if (i != p_index) {
			kept.emplace_back(entries.key(i), entries.value(i));
		}
	}
	return populate_typed(r_table, kept);
}

bool is_unhashable_gone(const Variant &p_key) {
	if (!is_gone(p_key)) {
		return false;
	}
	static const int64_t zero_hash = Variant(static_cast<Object *>(nullptr)).hash();
	return !payload(p_key)[1] || p_key.hash() == zero_hash;
}

// The engine finds a freed object by its old address, which another freed key can share. Only a hit
// with the same ObjectID counts. No validation runs on a table without a type for its keys.
bool finds_gone(const Dictionary &p_table, const Variant &p_key) {
	if (is_unhashable_gone(p_key) || !key_before_value() || !p_table.has(p_key)) {
		return false;
	}
	const Variant &stored = *(&at(p_table, p_key) - 1);
	return type_of(stored) == Variant::OBJECT && *payload(stored) == *payload(p_key);
}

bool append_untyped_gone(Dictionary &r_table, const Variant &p_key, Variant &r_value) {
	if (!key_before_value()) {
		return false;
	}
	static const int64_t zero_hash = Variant(static_cast<Object *>(nullptr)).hash();
	static const int64_t nil_hash = Variant().hash();
	int64_t probe = int64_t(payload(p_key)[0]) ^ 0x506574726963686fLL;
	while (Variant(probe).hash() == zero_hash || Variant(probe).hash() == nil_hash || r_table.has(probe)) {
		probe++;
	}
	const int64_t before = r_table.size();
	Variant &slot = at(r_table, Variant(probe));
	Variant *key_slot = &slot - 1;
	if (r_table.size() != before + 1 || type_of(*key_slot) != Variant::INT || int64_t(*key_slot) != probe) {
		return false;
	}
	*key_slot = p_key;
	std::swap(slot, r_value);
	return true;
}

bool has_untyped_gone(const Dictionary &p_table) {
	if (p_table.get_typed_key_builtin() != Variant::NIL || p_table.is_empty()) {
		return false;
	}
	const Array keys = p_table.keys();
	const int64_t count = keys.size();
	for (int64_t i = 0; i < count; i++) {
		const Variant &k = *static_cast<const Variant *>(gdextension_interface::array_operator_index_const(&keys, i));
		if (is_gone(k)) {
			return true;
		}
	}
	return false;
}

void copy_bare_entries(Dictionary &r_dst, const Dictionary &p_src) {
	if (r_dst.get_typed_key_builtin() == Variant::NIL && has_untyped_gone(p_src)) {
		const Entries entries(p_src);
		std::vector<std::pair<Variant, Variant>> pairs;
		pairs.reserve(size_t(entries.size));
		for (int64_t i = 0; i < entries.size; i++) {
			pairs.emplace_back(entries.key(i), entries.value(i));
		}
		if (populate_typed(r_dst, pairs)) {
			return;
		}
	}
	r_dst.assign(p_src);
}

bool object_is_class(const Object *p_object, const StringName &p_class) {
	static const StringName root("Object");
	return p_class.is_empty() || p_class == root || p_object->is_class(p_class);
}

// The key as the table has it. None is the empty value or an empty object,
// whichever is there: one entry, and an error where others have put in both
// (spec §6.1.2 point 3).
struct NativeKey {
	Variant value;
	bool found = false;
	bool twice = false;
	bool bypass = false;
	int64_t index = -1;

	NativeKey(const Table &p_table, Lent p_key) {
		const Dictionary &table = p_table.shared();
		if (!is_object_key(p_key.type)) {
			value = to_item(p_key.type, p_key.at);
			found = table.has(value);
			return;
		}
		const Type *inner = maybe_object(p_key.type);
		const Type &cls = inner ? *inner : p_key.type;
		if ((inner && p_key.type.case_of(p_key.at).parts.empty()) || !p_key.at[0]) {
			found = table.has(value);
			const Variant empty = static_cast<Object *>(nullptr);
			if (table.has(empty)) {
				twice = found;
				found = true;
				value = empty;
			}
			return;
		}
		const uint64_t id = p_key.at[0];
		Object *object = ObjectDB::get_instance(id);
		if (!object) {
			bypass = true;
			index = find_object_index(table.keys(), id);
			found = index >= 0;
			return;
		}
		if (cls.kind == exec::ValueKind::BINDING && !cls.iface && !binding_holds(p_key.at[1])) {
			const Variant script = table.get_typed_key_script();
			if (script.booleanize() && !has_script(object, script)) {
				bypass = true;
				index = find_object_index(table.keys(), id);
				found = index >= 0;
				return;
			}
		}
		value = object;
		found = table.has(value);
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
	const Entries entries(r_copy);
	bool needs = false;
	for (int64_t i = 0; i < entries.size; i++) {
		if (is_packed(type_of(entries.value(i))) || boxed_item(entries.key(i)) || boxed_item(entries.value(i))) {
			needs = true;
			break;
		}
	}
	if (!needs) {
		return true;
	}
	bool bypass = false;
	for (int64_t i = 0; i < entries.size; i++) {
		if (needs_key_bypass(r_copy, entries.key(i))) {
			bypass = true;
			break;
		}
	}
	if (!bypass) {
		for (int64_t i = 0; i < entries.size; i++) {
			Variant &value = at(r_copy, entries.key(i));
			if (boxed_item(entries.key(i))) {
				auto copy = copy_entry(entries.key(i), value);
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
	std::vector<std::pair<Variant, Variant>> rebuilt;
	rebuilt.reserve(size_t(entries.size));
	for (int64_t i = 0; i < entries.size; i++) {
		Variant val = entries.value(i);
		if (!hand_out(val)) {
			return false;
		}
		rebuilt.emplace_back(entries.key(i), std::move(val));
	}
	return populate_typed(r_copy, rebuilt);
}

} // namespace

void clear_dict_stash() {
	std::lock_guard<std::mutex> lock(stash_mutex);
	bypass_stash.clear();
}

Dictionary same_typed_dictionary(const Dictionary &p_from) {
	Dictionary made;
	if (p_from.is_typed()) {
		made.set_typed(uint32_t(p_from.get_typed_key_builtin()), p_from.get_typed_key_class_name(), p_from.get_typed_key_script(),
				uint32_t(p_from.get_typed_value_builtin()), p_from.get_typed_value_class_name(), p_from.get_typed_value_script());
	}
	return made;
}

bool needs_key_bypass(const Dictionary &p_table, const Variant &p_key) {
	if (type_of(p_key) != Variant::OBJECT) {
		return false;
	}
	const Variant::Type want = Variant::Type(p_table.get_typed_key_builtin());
	if (want == Variant::NIL) {
		return is_gone(p_key);
	}
	if (want != Variant::OBJECT) {
		return false;
	}
	const uint64_t id = *payload(p_key);
	if (!id) {
		return false;
	}
	const Object *object = ObjectDB::get_instance(id);
	if (!object) {
		return true;
	}
	if (!object_is_class(object, p_table.get_typed_key_class_name())) {
		return true;
	}
	const Variant script = p_table.get_typed_key_script();
	return script.booleanize() && !has_script(object, script);
}

bool store_untyped_entry(Dictionary &r_table, const Variant &p_key, Variant &r_value) {
	if (is_unhashable_gone(p_key) || (is_gone(p_key) && r_table.has(p_key))) {
		return append_untyped_gone(r_table, p_key, r_value);
	}
	swap_stored(r_table, p_key, r_value);
	return true;
}

bool dict_put_untyped_gone(Dictionary &r_table, const Variant &p_key, Variant &r_value, bool p_replace) {
	if (finds_gone(r_table, p_key)) {
		if (p_replace) {
			swap_stored(r_table, p_key, r_value);
		}
		return true;
	}
	const Entries entries(r_table);
	const int64_t idx = find_object_index(entries, *payload(p_key));
	if (idx >= 0) {
		if (!p_replace) {
			return true;
		}
		std::vector<std::pair<Variant, Variant>> updated;
		updated.reserve(size_t(entries.size));
		for (int64_t i = 0; i < entries.size; i++) {
			updated.emplace_back(entries.key(i), i == idx ? r_value : entries.value(i));
		}
		return populate_typed(r_table, updated);
	}
	return store_untyped_entry(r_table, p_key, r_value);
}

bool populate_typed(Dictionary &r_target, const std::vector<std::pair<Variant, Variant>> &p_entries) {
	if (p_entries.empty()) {
		r_target.assign(same_typed_dictionary(r_target));
		return true;
	}
	if (r_target.get_typed_key_builtin() == Variant::NIL) {
		const bool has_gone = std::any_of(p_entries.begin(), p_entries.end(),
				[](const auto &p_entry) { return is_gone(p_entry.first); });
		if (has_gone && !key_before_value()) {
			return false;
		}
		const Entries keep(r_target);
		r_target.clear();
		for (const auto &entry : p_entries) {
			Variant v = entry.second;
			if (!store_untyped_entry(r_target, entry.first, v)) {
				return false;
			}
		}
		return true;
	}
	if (!key_before_value()) {
		return false;
	}
	Dictionary stage = same_typed_dictionary(r_target);
	const Variant empty_object = static_cast<Object *>(nullptr);
	Variant *saved_nil = nullptr;
	Variant *saved_empty = nullptr;
	for (const auto &entry : p_entries) {
		const Variant &k = entry.first;
		Variant v = entry.second;
		const bool is_nil = type_of(k) == Variant::NIL;
		const bool is_empty = type_of(k) == Variant::OBJECT && !*payload(k);
		if (!is_nil && !is_empty && !needs_key_bypass(stage, k)) {
			swap_stored(stage, k, v);
			continue;
		}
		const int64_t before = stage.size();
		Variant &slot = at(stage, Variant());
		Variant *key_slot = &slot - 1;
		if (stage.size() != before + 1 || type_of(*key_slot) != Variant::NIL) {
			return false;
		}
		if (is_nil) {
			*key_slot = false;
			saved_nil = key_slot;
		} else if (is_empty) {
			*key_slot = false;
			saved_empty = key_slot;
		} else {
			*key_slot = k;
		}
		std::swap(slot, v);
	}
	if (saved_nil) {
		*saved_nil = Variant();
	}
	if (saved_empty) {
		*saved_empty = empty_object;
	}
	r_target.assign(stage);
	return true;
}

KeyLookup prepare_key(const Dictionary &p_table, const Variant &p_key, Variant &r_converted, const Variant *&r_out) {
	r_out = &p_key;
	const Variant::Type want = Variant::Type(p_table.get_typed_key_builtin());
	const Variant::Type have = type_of(p_key);
	if (want == Variant::NIL) {
		return have == Variant::OBJECT && is_gone(p_key) && !finds_gone(p_table, p_key) ? KeyLookup::BYPASS : KeyLookup::DIRECT;
	}
	if (want == Variant::OBJECT) {
		if (have == Variant::NIL) {
			return KeyLookup::DIRECT;
		}
		if (have != Variant::OBJECT) {
			return KeyLookup::MISS;
		}
		const uint64_t id = *payload(p_key);
		if (!id) {
			return KeyLookup::DIRECT;
		}
		const StringName cls = p_table.get_typed_key_class_name();
		const Variant script = p_table.get_typed_key_script();
		if (script.booleanize() && pet_matches_tag(id, cls, script)) {
			return KeyLookup::DIRECT;
		}
		const Object *object = ObjectDB::get_instance(id);
		if (!object) {
			return KeyLookup::BYPASS;
		}
		if (!object_is_class(object, cls)) {
			return KeyLookup::MISS;
		}
		return script.booleanize() && !has_script(object, script) ? KeyLookup::BYPASS : KeyLookup::DIRECT;
	}
	if (have == want) {
		return KeyLookup::DIRECT;
	}
	r_converted = p_key;
	if (!receive({ want, {}, {} }, r_converted)) {
		return KeyLookup::MISS;
	}
	r_out = &r_converted;
	return KeyLookup::DIRECT;
}

bool dict_has_key(const Dictionary &p_table, const Variant &p_key) {
	Variant converted;
	const Variant *key = nullptr;
	switch (prepare_key(p_table, p_key, converted, key)) {
		case KeyLookup::MISS:
			return false;
		case KeyLookup::DIRECT:
			return p_table.has(*key);
		case KeyLookup::BYPASS:
			return find_object_index(p_table.keys(), *payload(*key)) >= 0;
	}
	return false;
}

bool dict_get_key(const Dictionary &p_table, const Variant &p_key, Variant &r_value) {
	Variant converted;
	const Variant *key = nullptr;
	switch (prepare_key(p_table, p_key, converted, key)) {
		case KeyLookup::MISS:
			return false;
		case KeyLookup::DIRECT:
			if (!p_table.has(*key)) {
				return false;
			}
			r_value = at(p_table, *key);
			return true;
		case KeyLookup::BYPASS: {
			const Entries entries(p_table);
			const int64_t idx = find_object_index(entries, *payload(*key));
			if (idx < 0) {
				return false;
			}
			r_value = entries.value(idx);
			return true;
		}
	}
	return false;
}

bool dict_erase_key(Dictionary &r_table, const Variant &p_key, Variant *r_key, Variant *r_value) {
	Variant converted;
	const Variant *key = nullptr;
	switch (prepare_key(r_table, p_key, converted, key)) {
		case KeyLookup::MISS:
			return false;
		case KeyLookup::DIRECT:
			if (!r_table.has(*key)) {
				return false;
			}
			if (r_value) {
				*r_value = std::exchange(at(r_table, *key), Variant());
			}
			if (r_key) {
				*r_key = *key;
			}
			return r_table.erase(*key);
		case KeyLookup::BYPASS:
			return erase_at(r_table, find_object_index(r_table.keys(), *payload(*key)), r_key, r_value);
	}
	return false;
}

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
	if (key.bypass) {
		const Array values = a0.shared().values();
		const Variant &val = *static_cast<const Variant *>(gdextension_interface::array_operator_index_const(&values, key.index));
		if (V.kind == exec::ValueKind::ENGINE && V.engine == Variant::NIL && owns_unshared_heap(type_of(val))) {
			return lend_item(V, stash_variant(val), out.slots, ItemUse::TYPED);
		}
		return lend_item(V, val, out.slots, ItemUse::TYPED);
	}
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
		if (lend_reference(inner ? *inner : K, a1.at[0], current) && dict_has_key(a0.shared(), to_item(K, a1.at))) {
			return FaultKind::NONE;
		}
	}
	return fault;
}

FaultKind rows::dict_check_empty(const Type &K, const Type &, Table a0) {
	return a0.native && maybe_object(K) && has_both_empty(a0.shared()) ? FaultKind::ElementType : FaultKind::NONE;
}

FaultKind rows::dict_check_source(const Type &K, const Type &, Table, const Dictionary &a1) {
	return maybe_object(K) && has_both_empty(a1) ? FaultKind::ElementType : FaultKind::NONE;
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
	Variant name;
	Variant held;
	if (key.bypass) {
		if (!erase_at(table, key.index, &name, &held)) {
			out.set(false);
			return FaultKind::NONE;
		}
	} else {
		held = std::exchange(at(table, key.value), Variant());
		// The program gets the last hold on both, so nothing runs in here.
		name = key.value;
		table.erase(key.value);
	}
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

Or<Container> rows::dict_keys(const Type &K, const Type &, Table a0) {
	if (!a0.native) {
		return listed(K, a0.shared().keys(), a0.shared().is_read_only());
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
	Dictionary copy = same_typed_dictionary(a0);
	copy_bare_entries(copy, a0);
	if (a0.is_read_only() && !hand_out_values(copy)) {
		return FaultKind::HoldRefused;
	}
	return copy;
}

void rows::dict_raw_assign(const Dictionary &a0, const Dictionary &a1) {
	copy_bare_entries(const_cast<Dictionary &>(a0), a1);
}

Container rows::dict_new(const Type &K, const Type &V) {
	return new_dictionary(K, V);
}

// With matching tags assign copies the map, keeping freed keys (6b1d992 core/variant/dictionary.cpp:441-454,648-651).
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
