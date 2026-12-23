#pragma once

// The lexer: text to TokenArray, a pure function of the text.

#include "compiler/base/diagnostic.h"
#include "compiler/base/source.h"
#include "compiler/syntax/token.h"

#include <cstdint>
#include <memory>
#include <vector>

namespace petrichor::compiler::syntax {

// What an error of the lexer or the parser is (base::Diagnostic::code), by the
// names of tests/front/diagnostics.txt.
namespace code {
inline constexpr const char *ENCODING = "encoding"; // bytes that are no UTF-8
inline constexpr const char *CHARACTER = "character"; // one that begins no token
inline constexpr const char *STRING_OPEN = "string_open"; // a string without its end
inline constexpr const char *ESCAPE = "escape";
inline constexpr const char *NUMBER = "number";
inline constexpr const char *BRACKET = "bracket"; // one without its partner
inline constexpr const char *INDENT = "indent";
inline constexpr const char *NESTING = "nesting"; // past MAX_NESTING (parser.h)
inline constexpr const char *EXPECTED = "expected"; // something else than what the grammar wants
inline constexpr const char *MISPLACED = "misplaced"; // what the grammar has, but not here
inline constexpr const char *TWICE = "twice"; // a clause or accessor that is there already
inline constexpr const char *PARAM_ORDER = "param_order"; // of parameters or arguments
inline constexpr const char *DICT_STYLE = "dict_style"; // `:` and `=` in one dictionary
inline constexpr const char *REST_PLACE = "rest_place"; // a `..` that is not the last
inline constexpr const char *DANGLING_ELSE = "dangling_else"; // two `if`s could take it
inline constexpr const char *SUPER_VALUE = "super_value"; // `super` that calls nothing
// Of spec 02 §2.5, which the check of declarations takes over.
inline constexpr const char *ANNOTATION = "annotation"; // on what does not take it, or twice
inline constexpr const char *UNDECLARED = "undeclared"; // one the language does not have
} // namespace code

// A `(`, `[` or `{` and the token that closes it, NO_TOKEN where none does. In a
// text with such brackets, which one it is follows from the shapes and from the
// indentation of closing brackets (lexer.cpp Pairing).
struct Bracket {
	TokenIndex open;
	TokenIndex close;
};

struct LexResult {
	TokenArray tokens;
	std::vector<Bracket> brackets; // In the order of the opening ones.
	std::vector<base::Diagnostic> diagnostics;
};

// It knows nothing of layout: a line of code ends in a Newline wherever it
// stands, and whether that ends a statement is the parser's to say, which also
// reads the indentation.
// - A backslash at the end of a line makes no Newline, and joins the next line
//   of code, past blank and comment lines. Those have none either.
// - Strings, numbers, escapes and their errors as the old lexer has them
//   (lexer.cpp:530-749). Every byte >= 0x80 is an identifier byte, which also
//   makes the completion caret U+FFFF part of a name.
// - A byte-order mark is not the lexer's to remove: base::SourceText does.
// Diagnostics name `p_file` and the text's fingerprint.
LexResult lex(base::FileId p_file, const std::shared_ptr<const base::SourceText> &p_text);

} // namespace petrichor::compiler::syntax
