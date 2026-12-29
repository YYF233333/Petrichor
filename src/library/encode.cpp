#include "library/item.h"
#include "library/rows.gen.h"

#include <godot_cpp/core/object.hpp>

#include <unordered_set>

// Values of the language as data of the engine: value.encode* of
// src/ops/library.e (spec §6.4.1).

using namespace godot;

namespace petrichor::library {

namespace {

using exec::ValueKind;

// Whether the empty value can stand for a value of the type itself, so that a
// T? cannot use it for None.
bool can_be_nil(const Type &p_type) {
	return is_option(p_type) || (p_type.kind == ValueKind::ENGINE && p_type.engine == Variant::NIL);
}

struct Encoder {
	std::unordered_set<Slot> active;

	bool element(const Type &p_type, const Variant &p_item, Variant &r_value) {
		if (const auto boxed = boxed_item(p_item)) {
			return &boxed->type == &p_type && encode(p_type, boxed->at, r_value);
		}
		// The only non-native items kept without a box are containers.
		Slot handle;
		return (p_type.kind == ValueKind::ARRAY || p_type.kind == ValueKind::DICTIONARY) &&
				lend_item(p_type, p_item, &handle, ItemUse::TYPED) && encode(p_type, &handle, r_value);
	}

	bool container(const Type &p_type, const Slot *p_at, Variant &r_value) {
		if (p_type.kind == ValueKind::ARRAY) {
			const Array items = lent<Array>(p_at).duplicate(false);
			Array result;
			for (int64_t i = 0; i < items.size(); i++) {
				Variant value;
				if (!element(*p_type.args[0], items[i], value)) {
					return false;
				}
				result.push_back(value);
			}
			r_value = result;
		} else {
			const Entries entries(lent<Dictionary>(p_at));
			Dictionary result;
			for (int64_t i = 0; i < entries.size; i++) {
				Variant key, value;
				if (!element(*p_type.args[0], entries.key(i), key) || result.has(key) || !element(*p_type.args[1], entries.value(i), value)) {
					return false;
				}
				swap_stored(result, frozen_copy(key), value);
			}
			r_value = result;
		}
		return true;
	}

	bool encode(const Type &p_type, const Slot *p_at, Variant &r_value) {
		const bool many = p_type.kind == ValueKind::ARRAY || p_type.kind == ValueKind::DICTIONARY;
		if (p_type.kind == ValueKind::SIGNAL) {
			const TypedSignal &signal = lent<TypedSignal>(p_at);
			Object *source = ObjectDB::get_instance(signal.object);
			if (!source || !signal_visible(signal)) {
				return false;
			}
			r_value = Signal(source, signal.name);
			return true;
		}
		if (p_type.kind == ValueKind::BINDING && !binding_holds(p_at[1])) {
			return false;
		}
		if (is_native(p_type) && !is_option(p_type)) {
			if (many && !is_sound(p_type, p_at, ItemUse::TYPED)) {
				return false;
			}
			r_value = to_item(p_type, p_at);
			return true;
		}
		if (many) {
			if (!active.insert(*p_at).second) {
				return false;
			}
			const bool ok = container(p_type, p_at, r_value);
			active.erase(*p_at);
			return ok;
		}
		if (p_type.cases.empty()) {
			return false;
		}
		const exec::Case &now = p_type.case_of(p_at);
		const auto part = [&](size_t p_index, Variant &r_part) { return encode(*now.parts[p_index].type, p_at + now.parts[p_index].offset, r_part); };
		if (is_option(p_type)) {
			if (now.parts.empty()) {
				r_value = Variant();
				return true;
			}
			if (!can_be_nil(*now.parts[0].type)) {
				return part(0, r_value);
			}
			Dictionary some;
			some["$variant"] = "Some";
			Variant inner;
			if (!part(0, inner)) {
				return false;
			}
			some["value"] = inner;
			r_value = some;
			return true;
		}
		Dictionary all;
		if (p_type.kind == ValueKind::SUM) {
			all["$variant"] = utf8(now.tag);
		}
		for (size_t i = 0; i < now.parts.size(); i++) {
			Variant value;
			if (!part(i, value)) {
				return false;
			}
			// The cases of Result name no fields.
			all[now.parts[i].name.empty() ? String(now.tag == "Err" ? "error" : "value") : utf8(now.parts[i].name)] = value;
		}
		r_value = all;
		return true;
	}
};

} // namespace

Or<Variant> rows::value_encode(const Type &T, Owned a0) {
	Variant value;
	if (!Encoder{}.encode(T, a0.lend().at, value)) {
		return FaultKind::EncodeFailed;
	}
	return value;
}

Or<Array> rows::value_encode_array(const Type &T, Owned a0) {
	Variant value;
	if (!Encoder{}.encode(T, a0.lend().at, value) || value.get_type() != Variant::ARRAY) {
		return FaultKind::EncodeFailed;
	}
	return Array(value);
}

Or<Dictionary> rows::value_encode_dict(const Type &T, Owned a0) {
	Variant value;
	if (!Encoder{}.encode(T, a0.lend().at, value) || value.get_type() != Variant::DICTIONARY) {
		return FaultKind::EncodeFailed;
	}
	return Dictionary(value);
}

} // namespace petrichor::library
