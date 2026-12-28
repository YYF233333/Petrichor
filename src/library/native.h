#pragma once

#include "exec/value.h"

#include <gdextension_interface.h>
#include <godot_cpp/variant/variant.hpp>

#include <cstring>

// The engine's own values where a Variant holds them, and the engine's
// functions on them by address.

namespace petrichor::library {

using exec::Slot;

struct Native {
	GDExtensionVariantFromTypeConstructorFunc to_variant = nullptr;
	GDExtensionTypeFromVariantConstructorFunc from_variant = nullptr;
	// Of two values of the type; null where the engine has no such operator.
	GDExtensionPtrOperatorEvaluator equal = nullptr;
	GDExtensionPtrOperatorEvaluator less = nullptr;
	// Makes the empty value of a type that has more to it than its bytes, and
	// lets a value go; null for the others.
	GDExtensionPtrConstructor empty = nullptr;
	GDExtensionPtrDestructor destroy = nullptr;
	// Where the value lies that a Variant of the type holds.
	GDExtensionVariantGetInternalPtrFunc inside = nullptr;
};

// Once the engine's classes are there, before any program runs.
void init_natives();
const Native &native(godot::Variant::Type p_type);

// The 8 bytes of a Variant after its type: the value itself of most types, a
// pointer to it of the wide math types and the packed arrays
// (core/variant/variant.h:172, 255-267; 6b1d992).
constexpr size_t PAYLOAD = 8;

inline const Slot *payload(const godot::Variant &p_value) {
	return reinterpret_cast<const Slot *>(reinterpret_cast<const char *>(&p_value) + PAYLOAD);
}

// The type of a Variant without a call of the engine.
inline godot::Variant::Type type_of(const godot::Variant &p_value) {
	int32_t type;
	std::memcpy(&type, &p_value, sizeof(type));
	return godot::Variant::Type(type);
}

inline bool is_packed(godot::Variant::Type p_type) {
	return p_type >= godot::Variant::PACKED_BYTE_ARRAY && p_type <= godot::Variant::PACKED_VECTOR4_ARRAY;
}

// The value inside the Variant, as ptrcall takes it.
const void *inside(const godot::Variant &p_value);

// A packed array in its slot is the pointer to what a Variant shares with all
// its copies (core/variant/variant.h:194-264; 6b1d992): the array itself, as
// ptrcall takes it, and a Variant that shares it.
const void *packed_at(godot::Variant::Type p_type, const Slot *p_slot);
godot::Variant packed_view(godot::Variant::Type p_type, const Slot *p_slot);
// Two packed arrays as ptrcall takes them, in the language's order (§4.4.2).
bool packed_less(godot::Variant::Type p_type, const void *p_left, const void *p_right);
// A Variant's hold on a packed array goes to the slot.
void into_slot(godot::Variant &&p_array, Slot *r_slot);
// A new shared array with the items of one that ptrcall gives.
void share_packed(godot::Variant::Type p_type, const void *p_array, Slot *r_slot);
// Lets go of the count that the slot has.
void drop_packed_slot(godot::Variant::Type p_type, const Slot *p_slot);

} // namespace petrichor::library
