#include "library/item.h"
#include "library/rows.gen.h"

#include <godot_cpp/core/type_info.hpp>
#include <godot_cpp/variant/packed_byte_array.hpp>
#include <godot_cpp/variant/packed_color_array.hpp>
#include <godot_cpp/variant/packed_float32_array.hpp>
#include <godot_cpp/variant/packed_float64_array.hpp>
#include <godot_cpp/variant/packed_int32_array.hpp>
#include <godot_cpp/variant/packed_int64_array.hpp>
#include <godot_cpp/variant/packed_string_array.hpp>
#include <godot_cpp/variant/packed_vector2_array.hpp>
#include <godot_cpp/variant/packed_vector3_array.hpp>
#include <godot_cpp/variant/packed_vector4_array.hpp>

// The rows on packed arrays: packed.* of src/ops/library.e. All that have one
// see its changes (spec §4.2.1): the array lies where the Variants that share
// it point to (packed_at).

using namespace godot;

namespace petrichor::library {

namespace {

// Calls `p_do` with the array as godot-cpp has its type.
template <class F>
auto visit(Variant::Type p_type, void *p_at, F p_do) {
	switch (p_type) {
		case Variant::PACKED_BYTE_ARRAY:
			return p_do(*static_cast<PackedByteArray *>(p_at));
		case Variant::PACKED_INT32_ARRAY:
			return p_do(*static_cast<PackedInt32Array *>(p_at));
		case Variant::PACKED_INT64_ARRAY:
			return p_do(*static_cast<PackedInt64Array *>(p_at));
		case Variant::PACKED_FLOAT32_ARRAY:
			return p_do(*static_cast<PackedFloat32Array *>(p_at));
		case Variant::PACKED_FLOAT64_ARRAY:
			return p_do(*static_cast<PackedFloat64Array *>(p_at));
		case Variant::PACKED_STRING_ARRAY:
			return p_do(*static_cast<PackedStringArray *>(p_at));
		case Variant::PACKED_VECTOR2_ARRAY:
			return p_do(*static_cast<PackedVector2Array *>(p_at));
		case Variant::PACKED_VECTOR3_ARRAY:
			return p_do(*static_cast<PackedVector3Array *>(p_at));
		case Variant::PACKED_COLOR_ARRAY:
			return p_do(*static_cast<PackedColorArray *>(p_at));
		default:
			return p_do(*static_cast<PackedVector4Array *>(p_at));
	}
}

template <class F>
auto visit(Packed p_array, F p_do) {
	const Variant::Type type = Variant::Type(p_array.type.engine);
	return visit(type, const_cast<void *>(packed_at(type, p_array.at)), p_do);
}

// An item in its slots, lent.
template <class E>
void lend(const E &p_item, Slot *r_slots) {
	if constexpr (std::is_integral_v<E>) {
		*r_slots = Slot(int64_t(p_item));
	} else if constexpr (std::is_floating_point_v<E>) {
		*r_slots = bits_of(double(p_item));
	} else {
		std::memcpy(static_cast<void *>(r_slots), static_cast<const void *>(&p_item), sizeof(E));
	}
}

// An item for an array of E: the low bits of an int, the nearest float
// (spec §4.4.1).
template <class E>
E item_of(const Slot *p_slots) {
	if constexpr (std::is_integral_v<E>) {
		return E(*p_slots);
	} else if constexpr (std::is_floating_point_v<E>) {
		return E(float_of(*p_slots));
	} else {
		return lent<E>(p_slots);
	}
}

template <class A>
using ItemOf = std::decay_t<decltype(std::declval<const A &>()[0])>;

} // namespace

bool packed_less(Variant::Type p_type, const void *p_left, const void *p_right) {
	return visit(p_type, const_cast<void *>(p_left), [&](const auto &a) {
		const auto &b = *static_cast<const std::decay_t<decltype(a)> *>(p_right);
		const int64_t n = a.size(), m = b.size();
		const auto *x = a.ptr(), *y = b.ptr();
		for (int64_t i = 0; i < n && i < m; i++) {
			if (x[i] != y[i]) {
				return x[i] < y[i];
			}
		}
		return n < m;
	});
}

int64_t rows::packed_size(const Type &, Packed a0) {
	return visit(a0, [](const auto &p_array) { return int64_t(p_array.size()); });
}

bool rows::packed_at(const Type &, Packed a0, int64_t a1, Slot *r0) {
	return visit(a0, [&](const auto &p_array) {
		if (a1 < 0 || a1 >= p_array.size()) {
			return false;
		}
		lend(p_array[a1], r0);
		return true;
	});
}

bool rows::packed_at_swap(const Type &, Packed a0, int64_t a1, const Slot *p_new, Slot *r_old) {
	visit(a0, [&](auto &r_array) {
		using E = ItemOf<std::decay_t<decltype(r_array)>>;
		if constexpr (std::is_same_v<E, String>) {
			// The two change places, each with its hold.
			String &item = r_array[a1];
			new (r_old) String(std::move(item));
			item = p_new ? *Held<String>(p_new) : String();
		} else {
			lend(r_array[a1], r_old);
			r_array[a1] = p_new ? item_of<E>(p_new) : E();
		}
	});
	return true;
}

void rows::packed_new(const Type &P, Slot *r0) {
	Variant made;
	GDExtensionCallError error;
	gdextension_interface::variant_construct(GDExtensionVariantType(P.engine), made._native_ptr(), nullptr, 0, &error);
	into_slot(std::move(made), r0);
}

bool rows::packed_push(const Type &, Packed a0, Lent a1) {
	return visit(a0, [&](auto &r_array) { return r_array.push_back(item_of<ItemOf<std::decay_t<decltype(r_array)>>>(a1.at)); });
}

int64_t rows::packed_insert(const Type &, Packed a0, int64_t a1, Lent a2) {
	return visit(a0, [&](auto &r_array) { return int64_t(r_array.insert(a1, item_of<ItemOf<std::decay_t<decltype(r_array)>>>(a2.at))); });
}

void rows::packed_remove(const Type &, Packed a0, int64_t a1) {
	visit(a0, [&](auto &r_array) { r_array.remove_at(a1); });
}

int64_t rows::packed_resize(const Type &, Packed a0, int64_t a1) {
	return visit(a0, [&](auto &r_array) { return int64_t(r_array.resize(a1)); });
}

void rows::packed_copy(const Type &P, Packed a0, Slot *r0) {
	const Variant::Type type = Variant::Type(P.engine);
	share_packed(type, library::packed_at(type, a0.at), r0);
}

FaultKind rows::packed_from_array(const Type &P, const Type &, List a0, Slot *r0) {
	return packed_of(P, a0.shared(), r0) ? FaultKind::NONE : FaultKind::ElementType;
}

bool packed_of(const Type &p_type, const Array &p_items, Slot *r_slot) {
	Slot slot;
	rows::packed_new(p_type, &slot);
	Owned made(p_type, &slot);
	const bool valid = visit(Packed(p_type, &slot), [&](auto &r_array) {
		using E = ItemOf<std::decay_t<decltype(r_array)>>;
		Tag tag;
		tag.type = GetTypeInfo<E>::VARIANT_TYPE;
		for (int64_t i = 0; i < p_items.size(); i++) {
			const Variant &item = p_items[i];
			// Copying an object here could run user code (§4.1.2).
			if (type_of(item) == Variant::OBJECT) {
				return false;
			}
			Variant value = item;
			if (!receive(tag, value) || r_array.push_back(item_of<E>(payload(value)))) {
				return false;
			}
		}
		return true;
	});
	if (valid) {
		made.into(r_slot);
	}
	return valid;
}

// Out of a constant or the key of a dictionary the item comes as an array of
// its own, so that nobody changes what is frozen (spec §4.4.4 point 2).
FaultKind rows::packed_item(const Type &P, List a0, int64_t a1, Slot *r0) {
	const Array &array = a0.shared();
	const Variant &item = *static_cast<const Variant *>(gdextension_interface::array_operator_index_const(&array, a1));
	if (type_of(item) != Variant::Type(P.engine)) {
		return FaultKind::ElementType;
	}
	if (array.is_read_only()) {
		share_packed(type_of(item), inside(item), r0);
	} else {
		into_slot(Variant(item), r0);
	}
	return FaultKind::NONE;
}

} // namespace petrichor::library
