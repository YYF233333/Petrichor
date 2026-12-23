#pragma once

#include "library/value.h"

#include <algorithm>

namespace petrichor::library {

// How a value is held once more and let go. Both null: no function yet.
struct Holding {
	// False where the engine refuses a hold, as for an object that is being
	// destroyed; then `r_to` holds nothing.
	bool (*copy)(const Type &p_type, const Slot *p_from, Slot *r_to) = nullptr;
	void (*drop)(const Type &p_type, Slot *p_at) = nullptr;
};

// For a type whose values carry a holding.
Holding holding_of(const Type &p_type);

// The value once more, held if it has something to hold. False where the engine
// refuses.
inline bool copy_value(const Type &p_type, const Slot *p_from, Slot *r_to) {
	if (p_type.copy) {
		return p_type.copy(p_type, p_from, r_to);
	}
	std::copy_n(p_from, p_type.width, r_to);
	return true;
}

// Whether the ObjectID is that of a RefCounted object, which the engine marks
// there (core/object/object_id.h:45; 6b1d992).
constexpr bool is_counted(uint64_t p_id) {
	return p_id >> 63;
}

// One more hold on the object, if it is RefCounted.
bool hold_object(uint64_t p_id);
void release_object(uint64_t p_id);

} // namespace petrichor::library
