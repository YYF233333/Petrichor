#pragma once

#include "library/bind.h"

#include <string>
#include <vector>

// The rows for the functions of the engine's own types and its global ones
// (builtin_rows.py), such as `Vector2.lerp`, `String.split`, `util.sin`.

namespace petrichor::library {

bool has_builtin(const std::string &p_name);
// The context for BUILTIN_PRIM or BUILTIN_ASK; null, with why, where the
// program's line is not the rule's or this engine has no such function.
const void *bind_builtin(const std::string &p_name, const std::string &p_text, const std::vector<const Type *> &p_params, const Type *p_result, std::string &r_error);

extern const PrimCall BUILTIN_PRIM;
extern const AskCall BUILTIN_ASK;

} // namespace petrichor::library
