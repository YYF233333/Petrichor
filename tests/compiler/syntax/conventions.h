#pragma once

// The syntax conventions every source a B1 test parses must keep: the port
// of tests/compiler/conventions.cpp to the new tokens and tree.

#include "base/support.h"
#include "compiler/base/decl_id.h"

#include <cstdint>
#include <string>
#include <utility>
#include <vector>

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

// check_syntax() without the recovery check: for the corpus, whose cuts
// test_tree_recovery_alignment.cpp judges against the old parser.
void check_syntax_conventions(const SourceFile &p_source);

// A cut of the recovery check that loses statements: the line cut, by
// removing the bytes [cut, end) of the source, and each statement of another
// line that no longer begins one, by its line and its offset in the source as
// it was. Lines are from 1.
struct LostStatements {
	uint32_t line = 0;
	uint32_t cut = 0;
	uint32_t end = 0;
	std::vector<std::pair<uint32_t, uint32_t>> statements;
};

// The recovery check of check_syntax() for tests that judge its losses
// themselves: every cut that loses statements, with the same exemptions, for
// a source without syntax errors up to 128 KiB (past which cutting each line
// takes minutes); empty for others. Each cut is checked against the token and
// tree invariants as check_syntax() checks them, which fail the current case;
// the first cut that breaks them ends the check.
std::vector<LostStatements> lost_statements(const SourceFile &p_source);

// Mutants of a source, made from it, the fuzz seed and their number alone
// (old helpers.cpp:35-99): each is lexed, parsed, outlined, walked and
// checked against the token and tree invariants; none may crash or allocate
// without bound.
void check_syntax_mutants(const SourceFile &p_source);

// The mutant numbered `p_index` of a source, the one check_syntax_mutants()
// checks: one or two slips of typing, chosen by the seed of
// fuzz_settings(), the source and `p_index` alone, as the old check_mutants()
// chose them, so that tests that compare on mutants share them. Each source
// has fuzz_settings().count mutants, numbered from 0: none unless `--fuzz`
// is given.
std::string syntax_mutant(const SourceFile &p_source, int p_index);

// A node as text for tests that pin a tree's shape (the port of the 25
// precedence cases, test_conventions.cpp:147-180): `Kind(child child)`, a
// leaf as its tokens' text, Error and Missing by name.
std::string sexpr(const syntax::ParsedFile &p_file, syntax::NodeIndex p_node);

} // namespace petrichor::tests
