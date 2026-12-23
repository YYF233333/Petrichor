#pragma once

#include "exec/kformat.gen.h"

#include <string>

namespace petrichor::exec {

// The canonical text of a Core-K program, byte for byte what
// `CoreK.Program.print` (lean/CoreK/Text.lean) gives. The types must not hold
// themselves; the loader checks that before it prints a type.
std::string print(const k::Artifact &p_artifact);
std::string print_type(const k::Artifact &p_artifact, k::TyId p_type);
std::string print_loc(const k::Artifact &p_artifact, const k::Loc &p_loc);
// The line of a Σ④, Σ③ or Σ⑤ row, without its newline.
std::string print_prim(const k::Artifact &p_artifact, uint32_t p_prim);
std::string print_storage(const k::Artifact &p_artifact, uint32_t p_storage);
std::string print_request(const k::Artifact &p_artifact, uint32_t p_request);
// The line of the call key, `call direct pre ...`, or "" where Σ gives it no
// precondition.
std::string print_call_key(const k::Artifact &p_artifact);

} // namespace petrichor::exec
