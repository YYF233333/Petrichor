#include "library/hold.h"
#include "library/item.h"
#include "library/rows.gen.h"

#include <algorithm>
#include <unordered_map>
#include <utility>

// Copies of a value and of the containers in it, level by level: value.freeze,
// value.deep_copy, value.deep_copy_resources (spec §4.4.4, §4.5.1).

using namespace godot;

namespace petrichor::library {

namespace {

struct Copier {
	bool freeze;
	int64_t resources; // The mode of duplicate_deep(), or -1: resources are shared.
	// The copy of each container by its identity, so that what the value
	// shares, or holds of itself, the copy does too.
	std::unordered_map<Slot, Variant> made;
	Copier *keys = nullptr; // Of the keys of a table that is not frozen itself.

	std::optional<Variant> array(const Variant &p_value) {
		const Array &from = *reinterpret_cast<const Array *>(payload(p_value));
		Array to;
		if (from.is_typed()) {
			to.set_typed(uint32_t(from.get_typed_builtin()), from.get_typed_class_name(), from.get_typed_script());
		}
		made.emplace(*payload(p_value), to);
		const int64_t size = from.size();
		to.resize(size);
		for (int64_t i = 0; i < size && i < from.size(); i++) {
			// Into its place without a check: it is of the type that the item has.
			auto item = copy(*static_cast<const Variant *>(gdextension_interface::array_operator_index_const(&from, i)));
			if (!item) {
				return std::nullopt;
			}
			std::swap(*static_cast<Variant *>(gdextension_interface::array_operator_index(&to, i)), *item);
		}
		if (freeze) {
			to.make_read_only();
		}
		return to;
	}

	std::optional<Variant> dictionary(const Variant &p_value) {
		const Dictionary &from = *reinterpret_cast<const Dictionary *>(payload(p_value));
		Dictionary to;
		if (from.is_typed()) {
			to.set_typed(uint32_t(from.get_typed_key_builtin()), from.get_typed_key_class_name(), from.get_typed_key_script(), uint32_t(from.get_typed_value_builtin()), from.get_typed_value_class_name(), from.get_typed_value_script());
		}
		made.emplace(*payload(p_value), to);
		// Keys stay frozen in a copy that is not (spec §4.4.4 point 2).
		Copier frozen{ true, -1, {}, nullptr };
		Copier &of_keys = freeze ? *this : (keys ? *keys : *(keys = &frozen));
		const Entries entries(from);
		for (int64_t i = 0; i < entries.size; i++) {
			const auto name = of_keys.copy(entries.key(i));
			if (!name) {
				return std::nullopt;
			}
			const Variant &key = *name;
			if (from.get_typed_key_builtin() == Variant::OBJECT && type_of(key) == Variant::OBJECT && *payload(key) && !gdextension_interface::object_get_instance_from_id(*payload(key))) {
				// A debug build of the engine puts no object that is gone into a
				// typed dictionary, so that its duplicate() leaves the entry out
				// too (core/variant/container_type_validate.cpp:53-64; 6b1d992).
				continue;
			}
			auto value = copy(entries.value(i));
			if (!value) {
				return std::nullopt;
			}
			swap_entry(to, key, *value);
		}
		if (keys == &frozen) {
			keys = nullptr;
		}
		if (freeze) {
			to.make_read_only();
		}
		return to;
	}

	std::optional<Variant> copy(const Variant &p_value) {
		if (const auto item = boxed_item(p_value)) {
			std::vector<Slot> slots(std::max(1u, item->type.width));
			if (!copy(item->type, item->at, slots.data())) {
				return std::nullopt;
			}
			return into_element(Owned(item->type, slots.data()));
		}
		const Variant::Type type = type_of(p_value);
		if (type == Variant::ARRAY || type == Variant::DICTIONARY) {
			if (const auto found = made.find(*payload(p_value)); found != made.end()) {
				return found->second;
			}
			return type == Variant::ARRAY ? array(p_value) : dictionary(p_value);
		}
		if (is_packed(type)) {
			Variant own;
			native(type).to_variant(own._native_ptr(), const_cast<void *>(inside(p_value)));
			return own;
		}
		if (type == Variant::OBJECT && resources >= 0) {
			// As the engine takes a resource in an array.
			Array one;
			one.push_back(p_value);
			return one.duplicate_deep(resources)[0];
		}
		return p_value;
	}

	// A value in slots: its parts, or the containers that it is.
	bool copy(const Type &p_type, const Slot *p_from, Slot *r_to) {
		if (!p_type.holds) {
			std::copy_n(p_from, p_type.width, r_to);
			return true;
		}
		if (!p_type.cases.empty()) {
			std::copy_n(p_from, p_type.width, r_to);
			const auto &parts = p_type.case_of(p_from).parts;
			for (size_t i = 0; i < parts.size(); i++) {
				if (copy(*parts[i].type, p_from + parts[i].offset, r_to + parts[i].offset)) {
					continue;
				}
				while (i-- > 0) {
					Owned::release(*parts[i].type, r_to + parts[i].offset);
				}
				return false;
			}
			return true;
		}
		if (p_type.kind == exec::ValueKind::ENGINE || p_type.kind == exec::ValueKind::ARRAY || p_type.kind == exec::ValueKind::DICTIONARY || resources >= 0) {
			auto value = copy(to_item(p_type, p_from));
			return value && take_item(p_type, *value, r_to, ItemUse::TYPED);
		}
		return copy_value(p_type, p_from, r_to);
	}
};

FaultKind copied(Copier &&p_copier, const Type &p_type, const Slot *p_from, Slot *r_to) {
	return p_copier.copy(p_type, p_from, r_to) ? FaultKind::NONE : FaultKind::HoldRefused;
}

} // namespace

Variant frozen_copy(const Variant &p_value) {
	// A key of a bare dictionary contains only native values.
	return *Copier{ true, -1, {}, nullptr }.copy(p_value);
}

FaultKind rows::value_freeze(const Type &T, Lent a0, Slot *r0) {
	return copied({ true, -1, {}, nullptr }, T, a0.at, r0);
}

FaultKind rows::value_deep_copy(const Type &T, Lent a0, Slot *r0) {
	return copied({ false, -1, {}, nullptr }, T, a0.at, r0);
}

FaultKind rows::value_deep_copy_resources(const Type &T, Lent a0, int64_t a1, Slot *r0) {
	return copied({ false, a1, {}, nullptr }, T, a0.at, r0);
}

FaultKind rows::enum_of(const Type &E, int64_t a0, Slot *r0) {
	*r0 = Slot(a0);
	const bool is = std::any_of(E.cases.begin(), E.cases.end(), [&](const exec::Case &p_case) { return p_case.value == a0; });
	return is ? FaultKind::NONE : FaultKind::EnumValue;
}

} // namespace petrichor::library
