#pragma once

#include "library/item.h"

#include <functional>
#include <string>
#include <vector>

// Walks over a value and what is in it, by the description of its type: how
// two compare, its hash and its text (spec §4.4.2, §4.4.3, §6.4.2).

namespace petrichor::library {

// A value in the middle of a walk: of the language by its type, or what a
// Variant or a container of the engine holds, which says itself what it is.
struct Node {
	const Type *type = nullptr; // Null: the engine's, of `held`.
	Variant::Type held = Variant::NIL;
	const void *at = nullptr; // The slots, or the value as ptrcall takes it.
	bool dynamic = false; // Out of a Variant: an int is no float there (spec §4.4.2).
	uint8_t levels = 0; // Of a T? in a container of the engine: the Some around it, unless it is empty.

	// The empty value, or an empty object.
	bool is_empty() const { return !type && (held == Variant::NIL || (held == Variant::OBJECT && !slot())); }
	Slot slot() const { return *static_cast<const Slot *>(at); }
	const Slot *slots() const { return static_cast<const Slot *>(at); }
	const Slot *data() const { return type->data(slots()); }
};

Node node_of(const Type &p_type, const Slot *p_at);
Node node_of(const Variant &p_value);

bool same_handle(const Type &p_type, const Slot *p_a, const Slot *p_b);
bool equal(const Node &a, const Node &b);
bool same_key(const Node &a, const Node &b);
uint32_t hash_of(const Node &a);

enum class Order {
	LESS,
	NOT_LESS,
	ENDLESS, // The two hold themselves, and nothing decides (spec §4.4.3 point 2).
};
Order less(const Node &a, const Node &b);

// What `str` shows, or the first error of a `_to_string` in it.
Or<String> text_of(const Node &a);

// Visits the objects, functions and plain values in it, also those that closures have captured.
void each_part(const Node &a, const std::function<void(const Node &)> &p_visit);

} // namespace petrichor::library
