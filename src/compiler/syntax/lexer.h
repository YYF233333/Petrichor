#pragma once

// The lexer: text to TokenArray. A pure function of the text and of the
// recovery hints the parser gives it; it reads nothing else.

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
// Of spec 02 §2.5, which the check of declarations takes over.
inline constexpr const char *ANNOTATION = "annotation"; // on what does not take it, or twice
inline constexpr const char *UNDECLARED = "undeclared"; // one the language does not have
} // namespace code

// How brackets left open are recovered from, which the parser decides and
// the lexer applies (the protocol of the old lexer.h:221-229 and
// parser.cpp:2376-2398, carried over because the layout rules depend on it).
struct LexHints {
	// Opening brackets, by offset, that an earlier lex left open at the end.
	// Each is taken as closed at the first line break after it that is
	// followed by a line indented no deeper than the bracket's own line and not
	// beginning with a closing bracket, and is reported as never closed.
	std::vector<uint32_t> unclosed;
	// Line breaks, by offset, at which every open bracket is taken as closed:
	// where the parser found that joining lines inside a bracket swallowed
	// a statement.
	std::vector<uint32_t> resets;
};

struct LexResult {
	TokenArray tokens;
	// Brackets still open at the end, by offset: the parser passes them back
	// as LexHints::unclosed.
	std::vector<uint32_t> open_at_end;
	// From each bracket of LexHints::unclosed to where it was taken as
	// closed. The parser drops its own errors inside these ranges, which the
	// unclosed bracket explains (old parser.cpp:2400-2419).
	std::vector<base::Span> recovered;
	std::vector<base::Diagnostic> diagnostics;
};

// The rules are the old lexer's (src/compiler/lexer.cpp), which follow
// GDScript; what tests pin of them is in tests/compiler/test_lexer.cpp and
// test_diagnostics.cpp:
// - Indentation: a block opens at a deeper indentation and closes on return
//   to an outer one; a width matching no outer block is an error and still
//   gives balanced Indent and Dedent tokens. A file indents with tabs or with
//   spaces; the first line of code that is indented decides which.
// - Line breaks inside brackets are gaps, except inside a lambda's block that
//   begins within brackets (docs/spec/01 §1.2 item 4). Where the body of a
//   lambda on one line ends is the parser's to say: its line has no token at
//   its end when brackets are open.
// - Blank and comment-only lines give no Newline.
// - Strings, numbers, escapes and their errors as the old lexer has them
//   (lexer.cpp:530-749). Every byte >= 0x80 is an identifier byte, which also
//   makes the completion caret U+FFFF part of a name.
// - A byte-order mark is not the lexer's to remove: the snapshot holds the
//   text the engine reads.
// Diagnostics name `p_file` and the text's fingerprint.
LexResult lex(base::FileId p_file, const std::shared_ptr<const base::SourceText> &p_text, const LexHints &p_hints);

} // namespace petrichor::compiler::syntax
