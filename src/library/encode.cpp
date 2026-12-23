#include "library/item.h"
#include "library/rows.gen.h"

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

// False where the value has no such form: a task, a function without one.
bool encode(const Type &p_type, const Slot *p_at, Variant &r_value) {
	if (is_native(p_type)) {
		r_value = to_item(p_type, p_at);
		return true;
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

} // namespace

Or<Variant> rows::value_encode(const Type &T, Owned a0) {
	Variant value;
	if (!encode(T, a0.lend().at, value)) {
		return FaultKind::EncodeFailed;
	}
	return value;
}

Or<Array> rows::value_encode_array(const Type &T, Owned a0) {
	Variant value;
	if (!encode(T, a0.lend().at, value) || value.get_type() != Variant::ARRAY) {
		return FaultKind::EncodeFailed;
	}
	return Array(value);
}

Or<Dictionary> rows::value_encode_dict(const Type &T, Owned a0) {
	Variant value;
	if (!encode(T, a0.lend().at, value) || value.get_type() != Variant::DICTIONARY) {
		return FaultKind::EncodeFailed;
	}
	return Dictionary(value);
}

} // namespace petrichor::library
