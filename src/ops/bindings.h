#pragma once

#include "ops/ranges.gen.h"

#include <cstddef>
#include <optional>
#include <string_view>

namespace petrichor::ops {

// The static method returning Error for a registered Class.method (§6.2).
// Both the snapshot and the runtime look up the original name, without try_.
const char *error_getter(std::string_view p_class_dot_method);

// A width supplied by the target API but absent from ClassDB. Parameter
// indices start at zero even for methods with an implicit receiver.
struct RangeEntry {
	const char *key;
	IntRange width;
};
std::optional<IntRange> int_range(const RangeEntry *p_rows, size_t p_count, std::string_view p_key);
std::optional<IntRange> param_int_range(std::string_view p_class, std::string_view p_method, uint32_t p_index);

} // namespace petrichor::ops
