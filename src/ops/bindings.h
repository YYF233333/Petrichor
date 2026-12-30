#pragma once

#include "ops/ranges.gen.h"

#include <optional>
#include <string_view>

namespace petrichor::ops {

enum class Forward {
	NONE,
	CALL,
	CALLV,
	EMIT,
	PROPAGATE,
	GROUP,
	GROUP_FLAGS,
	RECURSIVE,
	RPC,
	RPC_ID,
	INPUTS,
	MONITOR,
	TRACK_KEY,
	UNDO_METHOD
};
Forward forwards_name(std::string_view p_method);

// The static method returning Error for a registered Class.method (§6.2).
// Both the snapshot and the runtime look up the original name, without try_.
const char *error_getter(std::string_view p_class_dot_method);

// A width supplied by the target API but absent from ClassDB. Parameter
// indices start at zero even for methods with an implicit receiver.
std::optional<IntRange> param_int_range(std::string_view p_class, std::string_view p_method, uint32_t p_index);

} // namespace petrichor::ops
