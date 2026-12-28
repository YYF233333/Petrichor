#pragma once

// A tree as text, read from the tree and its tokens (compiler/syntax/cst.h).

#include "base/support.h"
#include "compiler/syntax/cst.h"

#include <string>

namespace petrichor::tests {

// The subtree of `p_root`. A node is `Kind`, then `!` when tokens were skipped
// in it, `:` and what its tokens say, its attributes in braces, and its parts in
// parentheses, each part of a Slots kind with several slots after its slot's
// name. `VarDecl:x{PUB}(Type=int Initializer=BinaryChain(1 + a))`. Written as in
// the source: names, `self`, `.member`, and type paths with their arguments and
// `?`s, a `.` without a name as `.!`. Literals are written by their values. An
// Error node stands without its parts in a block or a file, and is the `!` of
// any other parent.
std::string tree_text(const syntax::ParsedFile &p_file, syntax::NodeIndex p_root);

} // namespace petrichor::tests
