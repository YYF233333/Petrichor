#pragma once

#include "exec/exec.h"

#include <godot_cpp/variant/variant.hpp>

namespace petrichor {

// How the values of one kind cross between their slots and the engine: as a
// Variant, for calls by name, properties and signals, and by address, for the
// arguments and results of engine calls (ptrcall).
struct Crossing {
	exec::ValueKind kind;
	godot::Variant::Type type; // As the engine's API names it; of an ENGINE, which one it is.
	const char *text; // As Σ spells it; null for an object, which Σ spells by its class.
	uint32_t width; // In slots.
	// What ptrcall takes and gives lies in the slots as they are: an int of any
	// width as int64_t, a float of 32 or 64 bits as double, a bool as one byte
	// (core/variant/method_ptrcall.h:146-169; 6b1d992). An object is an
	// ObjectID in its slots, but an Object * there.
	enum Way {
		IN_PLACE,
		OBJECT,
		PACKED, // The slot has a pointer to what holds the array (exec/widths.txt).
	} way;
	// False where an object is gone or a reference's binding has ended, which
	// goes out as null (spec §6.1.1).
	bool (*give)(const exec::TypeRecord &p_type, const exec::Slot *p_slots, godot::Variant &r_value);
	// The receiving conversion (spec §6.1.2 第 1 点) to a type of this kind;
	// false where the value does not satisfy the type.
	bool (*receive)(const exec::TypeRecord &p_type, const godot::Variant &p_value, exec::Slot *r_slots);
};

// The row of a type, or null where its values do not cross.
const Crossing *find_crossing(const exec::TypeRecord &p_type);
// The row of a type of the engine's API, or null.
const Crossing *find_crossing(godot::Variant::Type p_type);

} // namespace petrichor
