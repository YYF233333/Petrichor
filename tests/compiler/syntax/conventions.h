#pragma once

// The syntax conventions every source a B1 test parses must keep: the port
// of tests/compiler/conventions.cpp to the new tokens and tree.

#include "base/support.h"
#include "compiler/base/decl_id.h"

#include <string>

namespace petrichor::tests {

// Lossless tokens (syntax/token.h invariants: offsets ascend, gaps are
// whitespace only, no token of nonzero width ends with whitespace, the text
// is the tokens and gaps); the tree's invariants (syntax/cst.h: preorder
// sizes, ranges nested and ordered, slots, Error and Missing, depth, every
// token in the root's range); and, for a source without syntax errors, the
// recovery check: cut each line of two or more bytes in half, parse, and
// require each statement start of the original (shifted) to start a statement
// still, with the old exemptions (conventions.cpp:314-377). Fails the current
// doctest case with the source in its message.
void check_syntax(const SourceFile &p_source);

// check_syntax() without the recovery check: for the corpus.
void check_syntax_conventions(const SourceFile &p_source);

// The fuzz_settings().count mutants of a source, none unless `--fuzz` is
// given, each made from the source, the fuzz seed and its number alone: each
// is lexed, parsed, outlined, walked and checked against the token and tree
// invariants; none may crash or allocate without bound.
void check_syntax_mutants(const SourceFile &p_source);

// A source without syntax errors formats, formatting it again changes
// nothing, and the edits, applied from the last, give the result.
void check_formatting(const std::string &p_source);

// A node as text for tests that pin a tree's shape (the port of the 25
// precedence cases, test_conventions.cpp:147-180): `Kind(child child)`, a
// leaf as its tokens' text, Error and Missing by name.
std::string sexpr(const syntax::ParsedFile &p_file, syntax::NodeIndex p_node);

} // namespace petrichor::tests
