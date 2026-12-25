#pragma once

#include "exec/kformat.gen.h"

#include <string>
#include <vector>

namespace petrichor::exec {

// The canonical text of a Core-K program, byte for byte what
// `CoreK.Program.print` (lean/CoreK/Text.lean) gives. The types must not hold
// themselves; the loader checks that before it prints a type.
std::string print(const k::Artifact &p_artifact);
std::string print_type(const k::Artifact &p_artifact, k::TyId p_type);
// The text of each type of a program whose types name only types before them;
// empty where it, or that of a type in it, is longer than `p_max`.
std::vector<std::string> print_types(const k::Artifact &p_artifact, size_t p_max);
std::string print_loc(const k::Artifact &p_artifact, const k::Loc &p_loc);
// The line of a type declaration, of what else it says (k::DeclInfo), and of a Σ①, Σ④, Σ③
// or Σ⑤ row, without its newline.
std::string print_type_decl(const k::Artifact &p_artifact, uint32_t p_decl);
std::string print_decl(const k::Artifact &p_artifact, uint32_t p_decl);
std::string print_contract(const k::Artifact &p_artifact, uint32_t p_contract);
std::string print_prim(const k::Artifact &p_artifact, uint32_t p_prim);
std::string print_storage(const k::Artifact &p_artifact, uint32_t p_storage);
std::string print_request(const k::Artifact &p_artifact, uint32_t p_request);
// The line of the call key, `call direct pre ...`, or "" where Σ gives it no
// precondition.
std::string print_call_key(const k::Artifact &p_artifact);

} // namespace petrichor::exec
