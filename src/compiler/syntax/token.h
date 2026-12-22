#pragma once

// Tokens: one array of (kind, offset) per file, in source order, lossless
// with the text. The parser and every tool read the same array.

#include "compiler/base/source.h"

#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace petrichor::compiler::syntax {

// The tokens, each with what messages call it: X by what it is, K (keyword)
// and P (punctuation) by its spelling, which messages quote. Carried over
// from the old lexer (src/compiler/lexer.h:16-107), whose names diagnostics
// already print, with two changes: `##` doc comments are their own kind
// (spec §2.2: `###` is a plain comment), so the outline finds them by kind;
// and `&&`, `||` are punctuation, which `and`, `or` are not: only words can
// be names after a `.`.
//
// The keywords this language adds (`pub`, `struct`, `interface`,
// `implements`, `async`, `None`), and `match`, `when`, `set`, `get`, `_`,
// `preload`, `void`, `Some`, `Ok`, `Err`, are Identifier: the parser decides
// where they are keywords (spec §2.2; old lexer.h:161-167).
#define PETRICHOR_SYNTAX_TOKENS(X, K, P) \
	X(EndOfFile, "end of file") \
	X(Newline, "line break") /* zero width: ends a logical line */ \
	/* No token of a text: what the parser reads where a line is indented more \
	   than its block, or less. */ \
	X(Indent, "indent") \
	X(Dedent, "dedent") \
	X(Identifier, "identifier") \
	X(Int, "integer") \
	X(Float, "float") \
	X(String, "string") \
	X(StringName, "StringName") /* `&"…"` */ \
	X(NodePath, "NodePath") /* `^"…"` */ \
	K(Await, "await") \
	K(And, "and") \
	K(As, "as") \
	K(Assert, "assert") \
	K(Break, "break") \
	K(Breakpoint, "breakpoint") \
	K(Class, "class") \
	K(ClassName, "class_name") \
	K(Const, "const") \
	K(Continue, "continue") \
	K(Elif, "elif") \
	K(Else, "else") \
	K(Enum, "enum") \
	K(Extends, "extends") \
	K(False, "false") \
	K(For, "for") \
	K(Func, "func") \
	K(If, "if") \
	K(In, "in") \
	K(Is, "is") \
	K(Not, "not") \
	K(Null, "null") \
	K(Or, "or") \
	K(Pass, "pass") \
	K(Return, "return") \
	K(Self, "self") \
	K(Super, "super") \
	K(Signal, "signal") \
	K(Static, "static") \
	K(True, "true") \
	K(Var, "var") \
	K(While, "while") \
	P(At, "@") \
	P(Dollar, "$") \
	P(Question, "?") \
	P(Bang, "!") \
	P(Colon, ":") \
	P(Semicolon, ";") \
	P(Comma, ",") \
	P(Period, ".") \
	P(PeriodPeriod, "..") \
	P(Ellipsis, "...") \
	P(ParenOpen, "(") \
	P(ParenClose, ")") \
	P(BracketOpen, "[") \
	P(BracketClose, "]") \
	P(BraceOpen, "{") \
	P(BraceClose, "}") \
	P(Arrow, "->") \
	P(Plus, "+") \
	P(Minus, "-") \
	P(Star, "*") \
	P(StarStar, "**") \
	P(Slash, "/") \
	P(Percent, "%") \
	P(Equal, "=") \
	P(PlusEqual, "+=") \
	P(MinusEqual, "-=") \
	P(StarEqual, "*=") \
	P(StarStarEqual, "**=") \
	P(SlashEqual, "/=") \
	P(PercentEqual, "%=") \
	P(AmpersandEqual, "&=") \
	P(PipeEqual, "|=") \
	P(CaretEqual, "^=") \
	P(ShiftLeftEqual, "<<=") \
	P(ShiftRightEqual, ">>=") \
	P(EqualEqual, "==") \
	P(BangEqual, "!=") \
	P(Less, "<") \
	P(LessEqual, "<=") \
	P(Greater, ">") \
	P(GreaterEqual, ">=") \
	P(AmpersandAmpersand, "&&") \
	P(PipePipe, "||") \
	P(Ampersand, "&") \
	P(Pipe, "|") \
	P(Caret, "^") \
	P(Tilde, "~") \
	P(ShiftLeft, "<<") \
	P(ShiftRight, ">>") \
	/* Trivia from here on: the parser skips them. */ \
	X(Comment, "comment") /* `#` to the end of the line, without trailing spaces and tabs */ \
	X(DocComment, "doc comment") /* the same, beginning `##` but not `###` */ \
	X(LineContinuation, "line continuation") /* the backslash alone */ \
	X(LineGap, "line break in brackets") /* zero width: a line of code ends, but not its logical line */ \
	X(Invalid, "invalid character") /* a character that begins no token, or a closing bracket that closes none */

#define PETRICHOR_SYNTAX_TOKEN_ENUM(m_name, m_text) m_name,
enum class TokenKind : uint8_t {
	PETRICHOR_SYNTAX_TOKENS(PETRICHOR_SYNTAX_TOKEN_ENUM, PETRICHOR_SYNTAX_TOKEN_ENUM, PETRICHOR_SYNTAX_TOKEN_ENUM)
};

const char *token_name(TokenKind p_kind);
// The spelling of a keyword or punctuation; null for the others.
const char *token_spelling(TokenKind p_kind);

inline bool is_trivia(TokenKind p_kind) {
	return p_kind >= TokenKind::Comment;
}
// What ends a line, or stands between one and the next.
inline bool is_layout(TokenKind p_kind) {
	return p_kind == TokenKind::Newline || p_kind == TokenKind::Indent || p_kind == TokenKind::Dedent || p_kind == TokenKind::EndOfFile;
}
inline bool is_keyword(TokenKind p_kind) {
	return p_kind >= TokenKind::Await && p_kind <= TokenKind::While;
}
// Names in a node path, and member names after `.`, may be keywords, as in
// GDScript (old lexer.h:130-133; parser.cpp:701-703).
inline bool is_name_like(TokenKind p_kind) {
	return p_kind == TokenKind::Identifier || is_keyword(p_kind);
}
bool is_opening(TokenKind p_kind);
bool is_closing(TokenKind p_kind);
// The operator of a compound assignment: Plus for PlusEqual; EndOfFile for
// any other token.
TokenKind compound_operator(TokenKind p_assign);
// Whether an operator after a token of this kind is binary, and a bracket
// after it calls or subscripts (old lexer.cpp:160-181). The formatter and the
// parser decide unary `-` and `%` with it.
bool ends_operand(TokenKind p_kind);

using TokenIndex = uint32_t;
inline constexpr TokenIndex NO_TOKEN = 0xFFFFFFFFu;

// The tokens of one text.
//
// Invariants, which the lexer establishes and tests check on every source
// (port of tests/compiler/conventions.cpp:21-48):
// - Offsets do not decrease. Token 0 starts at or after offset 0; the last
//   token is the only EndOfFile, at the text's size.
// - Every byte of the text is in exactly one token or in a gap between two;
//   gaps hold only ' ', '\t', '\r' and '\n'. So the text is the tokens and
//   the gaps in order: nothing is lost, and nothing is stored twice.
// - No token of nonzero width ends with one of those four bytes. So a
//   token's end is found from the next token's offset by stepping back over
//   the gap (end()), and the array needs no lengths: 5 bytes per token.
// - Zero-width tokens: Newline and LineGap at the line break after a line of
//   code, or at the end of the text; EndOfFile at the end.
//
// Kinds and offsets are kept as two arrays (structure of arrays).
class TokenArray {
public:
	TokenArray() = default;
	TokenArray(std::shared_ptr<const base::SourceText> p_text, std::vector<TokenKind> p_kinds, std::vector<uint32_t> p_offsets);

	uint32_t size() const { return uint32_t(kinds_.size()); }
	TokenKind kind(TokenIndex p_token) const { return kinds_[p_token]; }
	uint32_t offset(TokenIndex p_token) const { return offsets_[p_token]; }
	// One past the last byte of the token: the next token's offset, less the
	// gap before it, but not less than the token's own offset.
	uint32_t end(TokenIndex p_token) const;
	base::Span span(TokenIndex p_token) const { return { offset(p_token), end(p_token) }; }
	// The token as written.
	std::string_view text(TokenIndex p_token) const;
	const base::SourceText &source() const { return *text_; }
	const std::shared_ptr<const base::SourceText> &source_pointer() const { return text_; }

	// The nearest token after or before `p_token` that is not trivia;
	// NO_TOKEN at either end.
	TokenIndex next_syntax(TokenIndex p_token) const;
	TokenIndex previous_syntax(TokenIndex p_token) const;
	// Whether the identifier token spells `p_word`: how the parser tells a
	// contextual keyword (spec §2.2).
	bool is_word(TokenIndex p_token, std::string_view p_word) const;
	// The first token whose span ends after `p_offset`, for tools that map a
	// caret to a token. A binary search.
	TokenIndex token_at(uint32_t p_offset) const;

	// Before the array is shared, the lexer finds that the closing bracket
	// `p_token` closes none, and the parser that the line break `p_token` stands
	// inside brackets and ends no logical line, or does after all.
	void drop_bracket(TokenIndex p_token) { kinds_[p_token] = TokenKind::Invalid; }
	void join_line(TokenIndex p_token) { kinds_[p_token] = TokenKind::LineGap; }
	void split_line(TokenIndex p_token) { kinds_[p_token] = TokenKind::Newline; }

	size_t heap_bytes() const;

private:
	std::shared_ptr<const base::SourceText> text_;
	std::vector<TokenKind> kinds_;
	std::vector<uint32_t> offsets_;
};

// Values of literal tokens, decoded from the text when asked. The lexer has
// already reported what is wrong with a literal (lexer.h), so these never
// report; for a token the lexer found wrong they give what the old lexer gave
// (a partial value: numbers lexer.cpp:594-623, strings 626-749).
struct IntLiteral {
	int64_t value = 0;
	// 9223372036854775808, which the parser takes only as the operand of a unary
	// minus. Larger decimal literals are lexer errors. Hex and binary literals
	// from 2^63 to 2^64-1 give the negative int64 of the same bits.
	bool is_two_to_63 = false;
};
IntLiteral int_value(const TokenArray &p_tokens, TokenIndex p_token);
// Overflow gives infinity, as the old lexer does (lexer.cpp:612-614).
double float_value(const TokenArray &p_tokens, TokenIndex p_token);
// The same of digits alone, with a point and an exponent or without.
double float_value(std::string_view p_digits);
// The value of a String, StringName or NodePath token: escapes decoded, raw
// strings kept, line continuations removed, line breaks kept as written (spec
// §2.2).
std::string string_value(const TokenArray &p_tokens, TokenIndex p_token);
// Where the line of code begins whose first syntax token is `p_first`: with it,
// with a character before it that is no token, or with a line of only a backslash;
// and the blanks before that.
TokenIndex line_begin(const TokenArray &p_tokens, TokenIndex p_first);
base::Span indentation_before(const TokenArray &p_tokens, TokenIndex p_first);
// Whether a string token spans more than one line, for the rule of spec §2.2
// that an error right after such a string names the line it starts on.
bool spans_lines(const TokenArray &p_tokens, TokenIndex p_token);

} // namespace petrichor::compiler::syntax
