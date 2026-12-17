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
//   spaces; the first indentation of any line decides which (lexer.cpp:459-528).
// - Line breaks inside brackets are gaps, except inside a lambda block opened
//   within brackets, whose layout follows GDScript
//   (lexer.cpp:216-336, citing gdscript_parser.cpp:3735-3794).
// - Blank and comment-only lines give no Newline.
// - Strings, numbers, escapes and their errors as the old lexer has them
//   (lexer.cpp:530-749). Every byte >= 0x80 is an identifier byte, which also
//   makes the completion caret U+FFFF part of a name.
// - A byte-order mark is not the lexer's to remove: the snapshot holds the
//   text the engine reads.
// Diagnostics name `p_file` and the text's fingerprint.
LexResult lex(base::FileId p_file, const std::shared_ptr<const base::SourceText> &p_text, const LexHints &p_hints);

} // namespace petrichor::compiler::syntax
