#pragma once

// S1: a file's text to its tokens, tree and syntax diagnostics. The product
// is one immutable value, cached by the file and the text's fingerprint (its
// diagnostics name the file) and dropped and remade at will (target
// architecture §3 table, S1).

#include "compiler/base/diagnostic.h"
#include "compiler/base/source.h"
#include "compiler/syntax/cst.h"
#include "compiler/syntax/token.h"

#include <memory>
#include <optional>
#include <vector>

namespace petrichor::compiler::syntax {

// The parse of one version of one file. Everything in it follows from the
// file's id and text alone: parsing the same text again gives an equal
// product, node for node, so whoever keeps NodeIndex or TokenIndex values
// with the text's fingerprint can always get the tree they refer to back.
class ParsedFile {
public:
	base::FileId file;
	TokenArray tokens; // holds the text
	base::LineTable lines;
	SyntaxTree tree;
	// Lexer and parser diagnostics, by offset. All are errors.
	std::vector<base::Diagnostic> diagnostics;
	// Proof that `diagnostics` holds an error, present exactly when it does:
	// what a later stage shows for code these errors leave unread, as an
	// Error or Missing node, instead of a second error.
	std::optional<base::ErrorReported> error;

	const base::SourceText &text() const { return tokens.source(); }
	bool has_errors() const { return !diagnostics.empty(); }
	// Heap bytes this product owns, the text excluded: what B1 measures per
	// source byte.
	size_t heap_bytes() const;
};

// Parses a file. Never fails: whatever the text, the result is a tree that
// keeps the invariants of cst.h.
//
// The grammar is docs/spec/01, whose productions the tests name one by one
// (tests/compiler/syntax/test_grammar.cpp). Recovery and the wording of the
// errors are the old parser's (src/compiler/parser.cpp) where it had them. Of
// the tree's shape:
// - Chains are lists: binary operators of one level (BinaryChain), postfix
//   links (PostfixChain), `elif` (IfStmt's branches), ternary else parts
//   (TernaryChain). The old parser built the first two in loops and the last
//   two by recursion (parser.cpp:467-473, 1092); here all four are loops and
//   none adds tree depth.
// - Nothing is rewritten: `!` stays `!` (UnaryOp::Not), `not in` stays two
//   tokens (BinaryOp::NotIn), `-9223372036854775808` stays a Unary over a
//   Literal, accessors stay under their property, struct methods stay in the
//   struct, and no default base class is filled in. Later stages read these
//   facts from the tree.
// - A call link follows a Name or a MemberLink, or parentheses around one of
//   them at any depth, as before (parser.cpp:687, 834-839) and in GDScript:
//   `(int)(x)` is `int(x)`; `f()()` is no call. Brackets between the name and
//   the call may be type arguments, so `a[0](x)` parses as one.
//
// After an error the rest of the logical line goes into an Error node and
// parsing goes on at the next line; in brackets the rest of the item does, and
// parsing goes on after their next comma or after the bracket that closes them.
// A bracket that the text never closes is taken as closed before the line that
// looks like the next statement (lines.cpp). So a syntax error inside a function
// body ends with that body, and the declarations after it parse as if it were
// not there (tests/compiler/syntax/test_parse_recovery.cpp).
//
// One error is shown for a cause: the first on each line of code; none of the
// parser's inside what a never-closed bracket took, nor in the lines under a
// failed one that are indented more; and none of the parser's on a line with an
// error of the lexer, unless it follows a string that spans lines. An error right
// after such a string ends with " The string before it starts on line N." (spec
// §2.2).
//
// Nesting (spec §2.7). Levels are counted as the old parser counts them
// (parser.cpp:79-144), which tests/compiler/test_nesting.cpp pins position
// by position: each statement, each expression the grammar parses as one
// (parenthesized, an argument, an element, an index, an initializer), each
// type, each pattern, each inner class and each stray block is one level
// deeper than what contains it; each `elif` one deeper than the branch
// before it; a ternary's condition and else part, a binary operator's right
// operand (two for `not in`), a prefix or `await` operand, a constructor
// pattern's callee one deeper; each link of a chain (`as`, ternary `if`, a
// binary operator, `.`, `[`, `?`, `is`, a dotted pattern part) puts the whole
// chain before it one deeper. Past MAX_NESTING the error
// "Code nested more than 256 levels deep would overflow the compiler's stack;
// split it up, as into variables or functions." is reported once for the
// structure, at the token where the count first passes the limit; then:
// - a link that extends a list already made (an operator of the chain's
//   level, a postfix link, a ternary's else part, an `elif`) goes on: the
//   chain is parsed whole and flat and keeps its children, as it adds no
//   depth;
// - a link that would wrap what is parsed in a new node (a new operator
//   chain, `as`, `is`) wraps no more: the rest of its line goes into an Error
//   node with no further error, since each such node would add depth;
// - any other construct becomes a TooDeep node up to its end (its closing
//   bracket, the end of its line, or the end of its block, found by a loop
//   over tokens).
// Independently of the count, the tree never gets deeper than MAX_TREE_DEPTH
// (cst.h): the parser makes a TooDeep node rather than open a deeper one.
// The parser itself recurses only along real nesting, so its stack depth is
// bounded by the same limits.
inline constexpr uint32_t MAX_NESTING = 256;
std::shared_ptr<const ParsedFile> parse(base::FileId p_file, std::shared_ptr<const base::SourceText> p_text);

// Parses `p_text` as one expression: the default values of engine methods,
// which the engine gives as text (old checker_calls.cpp:1022). The tree's
// root is a File whose only item is the expression, or an Error; trailing
// tokens are an error ("Expected the end of the expression, found X.").
std::shared_ptr<const ParsedFile> parse_expression(base::FileId p_file, std::shared_ptr<const base::SourceText> p_text);

} // namespace petrichor::compiler::syntax
