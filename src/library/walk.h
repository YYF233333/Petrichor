#pragma once

#include "library/item.h"

#include <functional>

namespace petrichor::library {

struct Node {
	const Type *type = nullptr;
	Variant::Type held = Variant::NIL;
	const void *at = nullptr;
	bool dynamic = false;
	uint8_t levels = 0;

	bool is_empty() const { return !type && (held == Variant::NIL || (held == Variant::OBJECT && !slot())); }
	Slot slot() const { return *static_cast<const Slot *>(at); }
	const Slot *slots() const { return static_cast<const Slot *>(at); }
	const Slot *data() const { return type->data(slots()); }
};

Node node_of(const Type &p_type, const Slot *p_at);
Node node_of(const Variant &p_value);

bool same_handle(const Type &p_type, const Slot *p_a, const Slot *p_b);
Or<bool> equal(const Node &a, const Node &b);
Or<bool> same_key(const Node &a, const Node &b);
uint32_t hash_of(const Node &a);

enum class Order {
	LESS,
	NOT_LESS,
	ENDLESS,
};
Order less(const Node &a, const Node &b);

Or<String> text_of(const Node &a);

void each_part(const Node &a, const std::function<void(const Node &)> &p_visit);

} // namespace petrichor::library
