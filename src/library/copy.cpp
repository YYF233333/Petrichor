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

using exec::ValueKind;

bool through_variant(ValueKind p_kind) {
	return p_kind == ValueKind::ENGINE || p_kind == ValueKind::ARRAY || p_kind == ValueKind::DICTIONARY;
}

bool object_reference(ValueKind p_kind) {
	return p_kind == ValueKind::OBJECT || p_kind == ValueKind::BINDING;
}

Variant packed_copy(const Variant &p_value) {
	Variant own;
	native(type_of(p_value)).to_variant(own._native_ptr(), const_cast<void *>(inside(p_value)));
	return own;
}

// Take the inputs before duplicating resources can run user code (§4.1.2).
// Only the objects go to Godot, in one array so they share its subresource
// map (6b1d992 core/io/resource.cpp:565-603, core/variant/array.cpp:563-577).
struct Inputs {
	std::unordered_map<Slot, Array> arrays;
	std::unordered_map<Slot, Entries> tables;
	std::unordered_map<Slot, Variant> packed;

	bool complete = false;

	Inputs(Lent p_source, int64_t p_mode) {
		collect(p_source.type, p_source.at);
		Copying copies;
		objects = objects.duplicate_deep(p_mode);
		complete = copies.is_complete();
	}

	const Variant *replacement(Slot p_id) const {
		const auto found = index.find(p_id);
		if (found == index.end()) {
			return nullptr;
		}
		const Variant &object = objects[found->second];
		return type_of(object) == Variant::OBJECT && *payload(object) == p_id ? nullptr : &object;
	}

private:
	std::unordered_map<Slot, int64_t> index;
	Array objects;

	void collect(const Variant &p_value) {
		const Variant::Type type = type_of(p_value);
		if (type == Variant::ARRAY) {
			const Slot id = *payload(p_value);
			if (arrays.find(id) == arrays.end()) {
				const Array &items = arrays.emplace(id, Array(p_value).duplicate()).first->second;
				for (int64_t i = 0; i < items.size(); i++) {
					collect(items[i]);
				}
			}
		} else if (type == Variant::DICTIONARY) {
			const auto [at, fresh] = tables.try_emplace(*payload(p_value), Dictionary(p_value));
			if (fresh) {
				const Entries &entries = at->second;
				for (int64_t i = 0; i < entries.size; i++) {
					collect(entries.key(i));
					collect(entries.value(i));
				}
			}
		} else if (is_packed(type)) {
			if (auto [at, fresh] = packed.try_emplace(*payload(p_value)); fresh) {
				at->second = packed_copy(p_value);
			}
		} else if (type == Variant::OBJECT && is_counted(*payload(p_value))) {
			if (index.emplace(*payload(p_value), objects.size()).second) {
				objects.push_back(p_value);
			}
		} else if (const auto item = boxed_item(p_value)) {
			collect(item->type, item->at);
		}
	}

	void collect(const Type &p_type, const Slot *p_from) {
		if (!p_type.holds) {
			return;
		}
		if (!p_type.cases.empty()) {
			for (const auto &part : p_type.case_of(p_from).parts) {
				collect(*part.type, p_type.data(p_from) + part.offset);
			}
		} else if (through_variant(p_type.kind) || object_reference(p_type.kind)) {
			collect(to_item(p_type, p_from));
		}
	}
};

struct Copier {
	enum Mode { COPY,
		FREEZE,
		CONSTANT,
		HAND_OUT } mode;
	const Inputs *inputs = nullptr;
	// The copy of each container by its identity, so that what the value
	// shares, or holds of itself, the copy does too.
	std::unordered_map<Slot, Variant> made{};
	bool freezing() const { return mode == FREEZE || mode == CONSTANT; }
	Copier *keys = nullptr; // Of the keys of a table that is not frozen itself.

	std::optional<Variant> array(const Variant &p_value) {
		const Array &from = inputs ? inputs->arrays.at(*payload(p_value)) : *reinterpret_cast<const Array *>(payload(p_value));
		if (mode == HAND_OUT || (mode == CONSTANT && from.is_read_only())) {
			return p_value;
		}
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
		if (freezing()) {
			to.make_read_only();
		}
		return to;
	}

	std::optional<Variant> dictionary(const Variant &p_value) {
		const Dictionary &from = *reinterpret_cast<const Dictionary *>(payload(p_value));
		if (mode == HAND_OUT || (mode == CONSTANT && from.is_read_only())) {
			return p_value;
		}
		Dictionary to = same_typed_dictionary(from);
		made.emplace(*payload(p_value), to);
		// Keys stay frozen in a copy that is not (spec §4.4.4 point 2).
		Copier frozen{ FREEZE, inputs };
		Copier &of_keys = freezing() ? *this : (keys ? *keys : *(keys = &frozen));
		const Entries &entries = inputs ? inputs->tables.at(*payload(p_value)) : Entries(from);
		const bool object_keys = from.get_typed_key_builtin() == Variant::OBJECT;
		std::vector<std::pair<Variant, Variant>> built;
		bool bypass = false;
		if (object_keys) {
			built.reserve(size_t(entries.size));
		}
		for (int64_t i = 0; i < entries.size; i++) {
			const auto stored = boxed_item(entries.key(i));
			const auto name = stored ? of_keys.box(*stored, stored_key) : of_keys.copy(entries.key(i));
			if (!name) {
				return std::nullopt;
			}
			const Variant &key = *name;
			auto value = stored ? box(*boxed_item(entries.value(i)), [&](Owned &&v) { return mapped_value(key, std::move(v)); }) : copy(entries.value(i));
			if (!value) {
				return std::nullopt;
			}
			if (object_keys) {
				bypass = bypass || needs_key_bypass(to, key);
				built.emplace_back(key, std::move(*value));
			} else if (to.get_typed_key_builtin() == Variant::NIL && is_gone(key)) {
				if (!store_untyped_entry(to, key, *value)) {
					return std::nullopt;
				}
			} else {
				swap_stored(to, key, *value);
			}
		}
		if (object_keys) {
			if (bypass) {
				if (!populate_typed(to, built)) {
					return std::nullopt;
				}
			} else {
				for (auto &item : built) {
					swap_stored(to, item.first, item.second);
				}
			}
		}
		if (keys == &frozen) {
			keys = nullptr;
		}
		if (freezing()) {
			to.make_read_only();
		}
		return to;
	}

	template <typename Make>
	std::optional<Variant> box(Lent p_item, Make p_make) {
		std::vector<Slot> slots(std::max(1u, p_item.type.width));
		if (!copy(p_item.type, p_item.at, slots.data())) {
			return std::nullopt;
		}
		return p_make(Owned(p_item.type, slots.data()));
	}

	std::optional<Variant> copy(const Variant &p_value) {
		if (const auto item = boxed_item(p_value)) {
			return box(*item, into_element);
		}
		const Variant::Type type = type_of(p_value);
		if (type == Variant::ARRAY || type == Variant::DICTIONARY || is_packed(type)) {
			const Slot id = *payload(p_value);
			if (const auto found = made.find(id); found != made.end()) {
				return found->second;
			}
			if (is_packed(type)) {
				Variant own = packed_copy(inputs ? inputs->packed.at(id) : p_value);
				made.emplace(id, own);
				return own;
			}
			return type == Variant::ARRAY ? array(p_value) : dictionary(p_value);
		}
		if (inputs && type == Variant::OBJECT) {
			if (const Variant *other = inputs->replacement(*payload(p_value))) {
				return *other;
			}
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
			const Slot *src = p_type.data(p_from);
			Slot *dst = p_type.init(r_to);
			std::copy_n(src, p_type.body ? p_type.body : p_type.width, dst);
			const auto &parts = p_type.case_of(p_from).parts;
			for (size_t i = 0; i < parts.size(); i++) {
				if (copy(*parts[i].type, src + parts[i].offset, dst + parts[i].offset)) {
					continue;
				}
				while (i-- > 0) {
					Owned::release(*parts[i].type, dst + parts[i].offset);
				}
				p_type.discard(r_to);
				return false;
			}
			return true;
		}
		if (through_variant(p_type.kind)) {
			auto value = copy(to_item(p_type, p_from));
			return value && take_item(p_type, *value, r_to, ItemUse::TYPED);
		}
		if (inputs && object_reference(p_type.kind)) {
			// Only a new object needs a new binding (§4.2.2).
			if (const Variant *other = inputs->replacement(*p_from)) {
				Variant value = *other;
				return take_item(p_type, value, r_to, ItemUse::TYPED);
			}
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
	return *Copier{ Copier::FREEZE }.copy(p_value);
}

std::optional<Variant> freeze_key(Lent p_key) {
	return Copier{ Copier::FREEZE }.box(p_key, stored_key);
}

std::optional<Variant> copy_entry(const Variant &p_key, const Variant &p_value) {
	return Copier{ Copier::HAND_OUT }.box(*boxed_item(p_value), [&](Owned &&v) { return mapped_value(p_key, std::move(v)); });
}

bool hand_out(Variant &r_item) {
	if (is_packed(type_of(r_item)) || boxed_item(r_item)) {
		auto copy = Copier{ Copier::HAND_OUT }.copy(r_item);
		if (!copy) {
			return false;
		}
		r_item = std::move(*copy);
	}
	return true;
}

FaultKind rows::value_freeze(const Type &T, Lent a0, Slot *r0) {
	return copied({ Copier::FREEZE }, T, a0.at, r0);
}

// Only a constant initializer knows that every read-only input is
// already frozen all the way through (§3.6.3, §4.4.4).
FaultKind rows::value_constant(const Type &T, Lent a0, Slot *r0) {
	return copied({ Copier::CONSTANT }, T, a0.at, r0);
}

FaultKind rows::value_hand_out(const Type &T, Owned a0, bool p_writable, Slot *r0) {
	if (p_writable) {
		a0.into(r0);
		return FaultKind::NONE;
	}
	return copied({ Copier::HAND_OUT }, T, a0.lend().at, r0);
}

FaultKind rows::value_deep_copy(const Type &T, Lent a0, Slot *r0) {
	return copied({ Copier::COPY }, T, a0.at, r0);
}

FaultKind rows::value_deep_copy_resources(const Type &T, Lent a0, int64_t a1, Slot *r0) {
	if (a1 == 0) {
		return value_deep_copy(T, a0, r0);
	}
	const Inputs inputs(a0, a1);
	if (!inputs.complete) {
		return FaultKind::RequiredMissing;
	}
	return copied({ Copier::COPY, &inputs }, T, a0.at, r0);
}

FaultKind rows::enum_of(const Type &E, int64_t a0, Slot *r0) {
	*r0 = Slot(a0);
	const bool is = std::any_of(E.cases.begin(), E.cases.end(), [&](const exec::Case &p_case) { return p_case.value == a0; });
	return is ? FaultKind::NONE : FaultKind::EnumValue;
}

} // namespace petrichor::library
