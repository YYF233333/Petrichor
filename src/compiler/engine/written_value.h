#pragma once

// Values as the engine writes them in text (Variant::get_construct_string,
// core/variant/variant_parser.cpp:2097-2520 at 6b1d992), such as the defaults of its
// parameters: `Vector2(0, 0)`, `&"Master"`, `Array[RID]([])`, `null`.

#include "compiler/front/wire.gen.h"

#include <functional>
#include <string_view>

namespace petrichor::compiler::engine {

struct WrittenTypes {
	// The type with this name, as in `Array[Node]`.
	std::function<front::wire::View(std::string_view)> named;
	// Whether a value of the type holds its floats in 32 bits.
	std::function<bool(front::wire::Builtin)> single;
};

// The value `p_text` of the type `p_type`, which tells `1` for a float or an enum from the
// int, and `""` for a StringName from the String. ConstVal.later for what is no value
// known here, such as an object.
front::wire::ConstVal written_value(std::string_view p_text, const front::wire::View &p_type, const WrittenTypes &p_types);

} // namespace petrichor::compiler::engine
