#pragma once

#include "exec/widths.gen.h"

#include <cstddef>
#include <cstdint>
#include <limits>

namespace petrichor::exec {

// A frame is an array of slots. Each value takes the slots that
// src/exec/widths.txt gives its kind, with no run-time tag.
using Slot = uint64_t;
constexpr size_t SLOT_BYTES = sizeof(Slot);

// The C++ form of each kind of value, against the width table.
struct BindingRef {
	uint64_t object_id;
	uint64_t binding; // The host's handle of the binding.
};
struct TicketId {
	uint32_t index;
	uint32_t generation;
};

static_assert(SLOT_BYTES == 8, "a slot is 8 bytes");
static_assert(sizeof(int64_t) == width::INT * SLOT_BYTES, "int");
static_assert(sizeof(double) == width::FLOAT * SLOT_BYTES && std::numeric_limits<double>::is_iec559, "float is binary64");
static_assert(width::BOOL == 1 && width::TAG == 1 && width::ENUM == 1, "a bool, a tag and the number of an enum take one slot each");
static_assert(sizeof(uint64_t) == width::FAULT * SLOT_BYTES, "a Fault is a handle");
static_assert(sizeof(uint64_t) == width::REASON * SLOT_BYTES, "a Reason is a CancelReason");
static_assert(sizeof(uint64_t) == width::SITE * SLOT_BYTES, "a Site is the address of a Place");
static_assert(width::OBJECT == width::BINDING, "a reference is read at its base classes from the same slots");
static_assert(sizeof(BindingRef) == width::BINDING * SLOT_BYTES, "a reference of a bound class is its ObjectID and binding");
static_assert(sizeof(TicketId) == width::TICKET * SLOT_BYTES, "a Ticket is an index and a generation");
static_assert(sizeof(void *) <= width::TASK * SLOT_BYTES, "a Task is an address");
static_assert(width::CTX == width::TASK + width::TAG && width::TASK == 1, "a Ctx is a serial or a Task, then its tag");

} // namespace petrichor::exec
