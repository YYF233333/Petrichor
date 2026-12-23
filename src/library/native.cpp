#include "library/native.h"

#include <godot_cpp/godot.hpp>

#include <array>
#include <cstddef>
#include <new>
#include <utility>

using namespace godot;

namespace petrichor::library {

namespace {

// Pointers to functions alone, so a plain global.
std::array<Native, Variant::VARIANT_MAX> natives;

} // namespace

void init_natives() {
	for (int i = Variant::BOOL; i < Variant::VARIANT_MAX; i++) {
		const GDExtensionVariantType type = GDExtensionVariantType(i);
		Native &n = natives[i];
		n.to_variant = gdextension_interface::get_variant_from_type_constructor(type);
		n.from_variant = gdextension_interface::get_variant_to_type_constructor(type);
		n.equal = gdextension_interface::variant_get_ptr_operator_evaluator(GDEXTENSION_VARIANT_OP_EQUAL, type, type);
		n.less = gdextension_interface::variant_get_ptr_operator_evaluator(GDEXTENSION_VARIANT_OP_LESS, type, type);
		n.inside = gdextension_interface::variant_get_ptr_internal_getter(type);
		n.destroy = gdextension_interface::variant_get_ptr_destructor(type);
		n.empty = n.destroy ? gdextension_interface::variant_get_ptr_constructor(type, 0) : nullptr;
	}
}

const Native &native(Variant::Type p_type) {
	return natives[p_type];
}

const void *inside(const Variant &p_value) {
	const Variant::Type type = type_of(p_value);
	if (type == Variant::TRANSFORM2D || type == Variant::AABB || (type >= Variant::BASIS && type <= Variant::PROJECTION) || is_packed(type)) {
		return native(type).inside(const_cast<Variant *>(&p_value));
	}
	return payload(p_value);
}

namespace {

// The bytes of a Variant that holds the array of the slot, without a count of
// its own: nobody destroys it.
struct Unheld {
	alignas(Variant) std::byte bytes[sizeof(Variant)] = {};

	Unheld(Variant::Type p_type, const Slot *p_slot) {
		const int32_t type = p_type;
		std::memcpy(bytes, &type, sizeof(type));
		std::memcpy(bytes + PAYLOAD, p_slot, sizeof(Slot));
	}
	const Variant &value() const { return *std::launder(reinterpret_cast<const Variant *>(bytes)); }
};

} // namespace

const void *packed_at(Variant::Type p_type, const Slot *p_slot) {
	return inside(Unheld(p_type, p_slot).value());
}

Variant packed_view(Variant::Type p_type, const Slot *p_slot) {
	return Unheld(p_type, p_slot).value();
}

void into_slot(Variant &&p_array, Slot *r_slot) {
	// The bytes keep the count that the slot has from now on.
	alignas(Variant) std::byte bytes[sizeof(Variant)];
	*r_slot = *payload(*new (bytes) Variant(std::move(p_array)));
}

void share_packed(Variant::Type p_type, const void *p_array, Slot *r_slot) {
	Variant made;
	native(p_type).to_variant(made._native_ptr(), const_cast<void *>(p_array));
	into_slot(std::move(made), r_slot);
}

void drop_packed_slot(Variant::Type p_type, const Slot *p_slot) {
	Unheld(p_type, p_slot).value().~Variant();
}

} // namespace petrichor::library
