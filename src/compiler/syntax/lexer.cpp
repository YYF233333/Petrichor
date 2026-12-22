#include "compiler/syntax/lexer.h"

#include <algorithm>
#include <charconv>
#include <limits>
#include <locale>
#include <optional>
#include <sstream>
#include <string>
#include <string_view>
#include <unordered_map>
#include <utility>

namespace petrichor::compiler::syntax {

namespace {

constexpr uint64_t TWO_TO_63 = uint64_t(1) << 63;

bool is_identifier_start(unsigned char c) {
	return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_' || c >= 0x80;
}

bool is_identifier_char(unsigned char c) {
	return is_identifier_start(c) || (c >= '0' && c <= '9');
}

bool is_digit(unsigned char c) {
	return c >= '0' && c <= '9';
}

void append_utf8(std::string &r_text, uint32_t p_code) {
	if (p_code < 0x80) {
		r_text += char(p_code);
	} else if (p_code < 0x800) {
		r_text += char(0xC0 | p_code >> 6);
		r_text += char(0x80 | (p_code & 0x3F));
	} else if (p_code < 0x10000) {
		r_text += char(0xE0 | p_code >> 12);
		r_text += char(0x80 | (p_code >> 6 & 0x3F));
		r_text += char(0x80 | (p_code & 0x3F));
	} else {
		r_text += char(0xF0 | p_code >> 18);
		r_text += char(0x80 | (p_code >> 12 & 0x3F));
		r_text += char(0x80 | (p_code >> 6 & 0x3F));
		r_text += char(0x80 | (p_code & 0x3F));
	}
}

// A number as written: its digits without prefix and separators, and the
// point and exponent of a float.
struct NumberText {
	std::string digits;
	int base = 10;
	bool is_float = false;
};

// Past 2^64 - 1 the bits are all ones, as the old lexer had them from
// strtoull (lexer.cpp:617-622).
struct IntBits {
	uint64_t value = 0;
	bool overflow = false;
};

IntBits int_bits(const NumberText &p_number) {
	IntBits result;
	const char *const end = p_number.digits.data() + p_number.digits.size();
	if (std::from_chars(p_number.digits.data(), end, result.value, p_number.base).ec == std::errc::result_out_of_range) {
		result = { std::numeric_limits<uint64_t>::max(), true };
	}
	return result;
}

// Reads literals from an offset of a text. The lexer reads each literal with
// it and reports what it finds wrong; the value functions of token.h read the
// literal again with it, without diagnostics, so that a value is always what
// the lexer took the token for.
class Scanner {
public:
	Scanner(std::string_view p_source, uint32_t p_at) :
			source(p_source), at(p_at) {}

	// As in GDScript, a point not followed by another is a decimal point: `.5`
	// and `1.` are floats, and `1.x` is an error
	// (modules/gdscript/gdscript_tokenizer.cpp:683-684, 726-749, 818-827, 1496-1498; ed1daf0).
	NumberText number() {
		const uint32_t start = at;
		NumberText result;
		std::string &digits = result.digits;
		bool point = peek() == '.';
		result.is_float = point;
		if (point) {
			digits.push_back('.');
			advance();
		} else if (peek() == '0' && (peek(1) == 'x' || peek(1) == 'X' || peek(1) == 'b' || peek(1) == 'B')) {
			result.base = (peek(1) == 'x' || peek(1) == 'X') ? 16 : 2;
			advance();
			advance();
		}
		const int base = result.base;
		const auto digit = [&](unsigned char p_char) {
			return base == 2 ? p_char == '0' || p_char == '1' : is_digit(p_char) || (base == 16 && ((p_char >= 'a' && p_char <= 'f') || (p_char >= 'A' && p_char <= 'F')));
		};
		bool misplaced = false; // Reported once a number.
		const auto take_digits = [&]() {
			bool after_digit = false;
			while (digit(peek()) || peek() == '_') {
				if (peek() != '_') {
					digits.push_back(char(peek()));
				} else if (!misplaced && !(after_digit && digit(peek(1)))) {
					misplaced = true;
					error(at, at + 1, "A \"_\" in a number stands between two digits.", code::NUMBER);
				}
				after_digit = peek() != '_';
				advance();
			}
		};
		take_digits();
		if (peek() == '.' && peek(1) != '.' && !point) {
			if (base == 10) {
				point = result.is_float = true;
				digits.push_back('.');
				advance();
				take_digits();
			} else {
				error(at, at + 1, std::string("Cannot use a decimal point in a ") + (base == 16 ? "hexadecimal" : "binary") + " number.", code::NUMBER);
			}
		}
		if (base == 10 && (peek() == 'e' || peek() == 'E')) {
			const size_t sign = (peek(1) == '+' || peek(1) == '-') ? 1 : 0;
			if (is_digit(peek(1 + sign))) {
				result.is_float = true;
				digits.push_back('e');
				advance();
				if (sign) {
					digits.push_back(char(peek()));
					advance();
				}
				take_digits();
			}
		}
		if (point && peek() == '.' && peek(1) != '.') {
			error(at, at + 1, "Cannot use a decimal point twice in a number.", code::NUMBER);
		}
		// A digit the base does not have, or a letter, ends the number in an
		// error: 0b102, 0xFG, 12px.
		const bool trailing = is_identifier_char(peek());
		while (is_identifier_char(peek())) {
			advance();
		}
		if (digits.empty()) {
			error(start, at, "Expected digits after the number prefix.", code::NUMBER);
			digits = "0";
		} else if (trailing) {
			error(start, at, "Invalid numeric notation.", code::NUMBER);
		}
		return result;
	}

	// A StringName or NodePath literal begins with its prefix, & or ^, and a
	// raw string with r; otherwise they are written as strings
	// (modules/gdscript/gdscript_tokenizer.cpp:849-1120). From the prefix or
	// the opening quote to past the closing one, or to the end of the text.
	void string(bool p_prefixed, bool p_raw, std::string &r_value) {
		const uint32_t start = at;
		if (p_prefixed) {
			advance();
		}
		const unsigned char quote = peek();
		// In any quotes it may span lines, which are part of its value, as in
		// GDScript (spec §2.2).
		const bool triple = peek(1) == quote && peek(2) == quote;
		at += triple ? 3 : 1;
		while (true) {
			if (at_end()) {
				error(start, at, "Unterminated string.", code::STRING_OPEN);
				return;
			}
			const unsigned char c = peek();
			if (c == quote && (!triple || (peek(1) == quote && peek(2) == quote))) {
				at += triple ? 3 : 1;
				return;
			}
			advance();
			if (c != '\\') {
				r_value.push_back(char(c));
			} else if (p_raw) {
				// The backslash stays, and keeps a quote or a backslash after it
				// from ending the string.
				r_value.push_back('\\');
				if (peek() == quote || peek() == '\\') {
					r_value.push_back(char(peek()));
					advance();
				}
			} else {
				escape(at - 1, r_value);
			}
		}
	}

	uint32_t position() const { return at; }

protected:
	// For the lexer, which reports what it finds wrong.
	Scanner(std::string_view p_source, std::vector<base::Diagnostic> &r_diagnostics, base::FileId p_file, base::Fingerprint p_text) :
			source(p_source), at(0), diagnostics(&r_diagnostics), file(p_file), text_fingerprint(p_text) {}

	std::string_view source;
	uint32_t at;
	// Where errors go; null where only a value is wanted.
	std::vector<base::Diagnostic> *diagnostics = nullptr;
	base::FileId file;
	base::Fingerprint text_fingerprint;

	bool at_end() const {
		return at >= source.size();
	}

	unsigned char peek(size_t p_offset = 0) const {
		return at + p_offset < source.size() ? static_cast<unsigned char>(source[at + p_offset]) : 0;
	}

	void advance() {
		at++;
	}

	void error(uint32_t p_begin, uint32_t p_end, std::string p_message, const char *p_code) {
		if (diagnostics) {
			base::Diagnostic diagnostic;
			diagnostic.code = p_code;
			diagnostic.location = { file, text_fingerprint, { p_begin, p_end } };
			diagnostic.message = std::move(p_message);
			diagnostics->push_back(std::move(diagnostic));
		}
	}

private:
	// What follows a backslash at `p_begin`
	// (modules/gdscript/gdscript_tokenizer.cpp:929-1062).
	void escape(uint32_t p_begin, std::string &r_value) {
		if (at_end()) {
			return; // Reported as an unterminated string.
		}
		const unsigned char c = peek();
		advance();
		switch (c) {
			case 'a':
				r_value.push_back('\a');
				return;
			case 'b':
				r_value.push_back('\b');
				return;
			case 'f':
				r_value.push_back('\f');
				return;
			case 'n':
				r_value.push_back('\n');
				return;
			case 'r':
				r_value.push_back('\r');
				return;
			case 't':
				r_value.push_back('\t');
				return;
			case 'v':
				r_value.push_back('\v');
				return;
			case '\\':
			case '"':
			case '\'':
				r_value.push_back(char(c));
				return;
			// A backslash at the end of a line continues the string on the
			// next. At the end of a CRLF line it drops only the \r: GDScript
			// takes the \n after it as a character of the string
			// (modules/gdscript/gdscript_tokenizer.cpp:1009-1022, 1099-1114; 6b1d992).
			case '\n':
				return;
			case '\r':
				if (peek() == '\n') {
					advance();
					r_value.push_back('\n');
					return;
				}
				break;
			case 'u':
			case 'U': {
				uint32_t code = 0;
				if (!hex_digits(c == 'U' ? 6 : 4, code)) {
					return;
				}
				// Beyond U+FFFF also as a UTF-16 pair, such as \uD83D\uDE00.
				if (code >= 0xD800 && code <= 0xDBFF && peek() == '\\' && (peek(1) == 'u' || peek(1) == 'U')) {
					advance();
					const bool wide = peek() == 'U';
					advance();
					uint32_t trail = 0;
					if (!hex_digits(wide ? 6 : 4, trail)) {
						return;
					}
					if (trail >= 0xDC00 && trail <= 0xDFFF) {
						code = 0x10000 + ((code - 0xD800) << 10) + (trail - 0xDC00);
					}
				}
				if ((code >= 0xD800 && code <= 0xDFFF) || code > 0x10FFFF) {
					error(p_begin, at, "Invalid Unicode code point in escape sequence.", code::ESCAPE);
				} else {
					append_utf8(r_value, code);
				}
				return;
			}
			default:
				break;
		}
		error(p_begin, at, "Unknown escape sequence.", code::ESCAPE);
	}

	bool hex_digits(int p_count, uint32_t &r_code) {
		for (int i = 0; i < p_count; i++) {
			const unsigned char c = peek();
			uint32_t digit = 0;
			if (is_digit(c)) {
				digit = c - '0';
			} else if (c >= 'a' && c <= 'f') {
				digit = c - 'a' + 10;
			} else if (c >= 'A' && c <= 'F') {
				digit = c - 'A' + 10;
			} else {
				error(at, at_end() ? at : at + 1, "Invalid hexadecimal digit in Unicode escape sequence.", code::ESCAPE);
				return false;
			}
			r_code = r_code << 4 | digit;
			advance();
		}
		return true;
	}
};

#define PETRICHOR_SYNTAX_TOKEN_NONE(m_name, m_text)
#define PETRICHOR_SYNTAX_TOKEN_SPELLING(m_name, m_text) { m_text, TokenKind::m_name },

TokenKind keyword_or_identifier(std::string_view p_word) {
	static const std::unordered_map<std::string_view, TokenKind> keywords = { PETRICHOR_SYNTAX_TOKENS(PETRICHOR_SYNTAX_TOKEN_NONE, PETRICHOR_SYNTAX_TOKEN_SPELLING, PETRICHOR_SYNTAX_TOKEN_NONE) };
	const auto keyword = keywords.find(p_word);
	return keyword != keywords.end() ? keyword->second : TokenKind::Identifier;
}

class Lexer : Scanner {
	const std::shared_ptr<const base::SourceText> &text;
	std::vector<uint32_t> resets;
	std::vector<uint32_t> unclosed;
	LexResult &result;
	std::vector<TokenKind> kinds;
	std::vector<uint32_t> offsets;
	std::string value; // Of the string being read, which the token does not keep (string_value()).

	struct Bracket {
		uint32_t offset;
		int indent; // Of its line.
		bool unclosed; // The text never closes it.
	};

	// An indentation, and whether the lines at it are the branches of a match.
	struct Indentation {
		int width = 0;
		bool branches = false;
	};
	// A line so far, outside brackets that it opened: its last token, whether
	// its last statement began with the word `match`, and whether there was a
	// colon, which ends the patterns of a branch.
	struct Line {
		TokenKind last = TokenKind::Newline;
		bool match = false;
		bool colon = false;
	};
	// The block of a lambda inside brackets (docs/spec/01 §1.2 item 4): its
	// lines are statements, with line breaks and indentation of their own,
	// until a line indented no deeper than the first of the statement around
	// it, or until a bracket opened before it closes or a comma follows one of
	// its statements.
	struct LambdaBlock {
		size_t brackets; // Open at its header.
		// Those around it, back at its end.
		std::vector<Indentation> indents;
		Line line;
	};
	// `func` inside brackets, up to the colon after its parameters and return type.
	struct LambdaHeader {
		size_t brackets;
		bool params = false; // Their parentheses are closed.
	};

	std::vector<Bracket> brackets; // Open ones, innermost last: line breaks inside them do not count.
	uint32_t cleared = 0; // Brackets taken as closed early, whose closing ones may still come.
	char indent_char = 0;
	std::vector<Indentation> indents = { {} }; // Those of a lambda's block start at the statement's around it.
	bool line_has_tokens = false;
	bool stray_return = false;
	Line line;
	bool block_of_branches = false; // The last line of code was a `match`, and its branches come next.
	std::vector<LambdaBlock> lambda_blocks;
	std::optional<LambdaHeader> header;
	bool block_opens = false; // A lambda's header ended its line, and its block begins on the next.
	uint32_t indent_asked = 0; // The last offset line_indent() was asked about,
	uint32_t indent_line = 0; // and the start of its line.

	// Line breaks count outside brackets, or in a lambda's block outside those
	// opened in it.
	size_t statement_brackets() const {
		return lambda_blocks.empty() ? 0 : lambda_blocks.back().brackets;
	}
	bool at_statement() const {
		return brackets.size() == statement_brackets();
	}

	// A token the parser reads, from `p_start`.
	void push(TokenKind p_kind, uint32_t p_start) {
		kinds.push_back(p_kind);
		offsets.push_back(p_start);
		if (!is_layout(p_kind)) {
			line_has_tokens = true;
			follow_statement(p_kind, p_start);
			follow_header(p_kind);
		}
	}

	void follow_statement(TokenKind p_kind, uint32_t p_start) {
		if (!at_statement()) {
			return;
		}
		if (line.last == TokenKind::Newline || line.last == TokenKind::Colon || line.last == TokenKind::Semicolon) {
			line.match = p_kind == TokenKind::Identifier && source.compare(p_start, at - p_start, "match") == 0;
		}
		line.colon = line.colon || p_kind == TokenKind::Colon;
		line.last = p_kind;
	}

	// A token the parser skips, from `p_start`.
	void trivia(TokenKind p_kind, uint32_t p_start) {
		kinds.push_back(p_kind);
		offsets.push_back(p_start);
	}

	void follow_header(TokenKind p_kind) {
		const size_t depth = brackets.size();
		if (p_kind == TokenKind::Func) {
			if (!header && depth > statement_brackets()) {
				header = LambdaHeader{ depth };
			}
			return;
		}
		if (!header || depth > header->brackets) {
			return;
		}
		if (depth < header->brackets || p_kind == TokenKind::Comma) {
			header.reset();
		} else if (p_kind == TokenKind::ParenClose) {
			header->params = true;
		} else if (p_kind == TokenKind::Colon && header->params) {
			header.reset();
			block_opens = rest_of_line_empty(at);
		}
	}

	bool rest_of_line_empty(uint32_t p_from) const {
		uint32_t i = p_from;
		while (i < source.size() && (source[i] == ' ' || source[i] == '\t' || source[i] == '\r')) {
			i++;
		}
		return i >= source.size() || source[i] == '\n' || source[i] == '#';
	}

	// At the line break after a lambda's header.
	void open_lambda_block() {
		block_opens = false;
		lambda_blocks.push_back({ brackets.size(), indents, line });
		indents = { { indents.back().width, false } };
	}

	void close_lambda_block() {
		end_line();
		while (indents.size() > 1) {
			indents.pop_back();
			push(TokenKind::Dedent, at);
		}
		indents = std::move(lambda_blocks.back().indents);
		line = lambda_blocks.back().line;
		lambda_blocks.pop_back();
	}

	// Before a bracket opened outside the innermost block closes.
	void close_lambda_blocks(size_t p_brackets) {
		while (!lambda_blocks.empty() && p_brackets < lambda_blocks.back().brackets) {
			close_lambda_block();
		}
	}

	// Asked at offsets that do not decrease. The search for the line's start
	// stops at the last offset asked, so that a long line with many brackets,
	// as of generated data, is not read again for each.
	int line_indent(uint32_t p_offset) {
		uint32_t start = p_offset;
		while (start > indent_asked && source[start - 1] != '\n') {
			start--;
		}
		if (start == indent_asked) {
			start = indent_line;
		}
		indent_asked = p_offset;
		indent_line = start;
		int width = 0;
		while (start + width < source.size() && (source[start + width] == ' ' || source[start + width] == '\t')) {
			width++;
		}
		return width;
	}

	void open_bracket() {
		brackets.push_back({ at, line_indent(at), std::binary_search(unclosed.begin(), unclosed.end(), at) });
	}

	// False for a closing bracket without an opening one, which becomes trivia.
	bool close_bracket() {
		if (brackets.empty()) {
			return false;
		}
		close_lambda_blocks(brackets.size() - 1);
		brackets.pop_back();
		return true;
	}

	void unmatched(uint32_t p_start) {
		advance();
		trivia(TokenKind::Invalid, p_start);
		if (cleared > 0) {
			cleared--; // It closes one taken as closed already.
		} else {
			error(p_start, at, std::string("Unmatched \"") + source[p_start] + "\".", code::BRACKET);
		}
	}

	// A bracket the text never closes is reported at itself, once; whatever
	// the parser finds wrong up to where it is taken as closed follows from it.
	void never_closed(const Bracket &p_bracket, uint32_t p_close) {
		error(p_bracket.offset, p_bracket.offset + 1, std::string("\"") + source[p_bracket.offset] + "\" is never closed.", code::BRACKET);
		result.recovered.push_back({ p_bracket.offset, p_close });
	}

	// Takes the brackets from the one at `p_index` on as closed here.
	void close_from(size_t p_index) {
		for (size_t i = p_index; i < brackets.size(); i++) {
			if (brackets[i].unclosed) {
				never_closed(brackets[i], at);
			} else {
				cleared++;
			}
		}
		const size_t blocks = lambda_blocks.size();
		close_lambda_blocks(p_index);
		// The statement around a lambda's block ends here too, as one without
		// a lambda does.
		line_has_tokens = line_has_tokens || lambda_blocks.size() < blocks;
		brackets.resize(p_index);
	}

	// At a line break inside brackets: takes them as closed where the parser
	// asked for it, and from a bracket the text never closes on where the next
	// line with code is indented no deeper than that bracket's line and does
	// not begin with a closing one.
	void recover_brackets() {
		if (std::binary_search(resets.begin(), resets.end(), at)) {
			close_from(0);
			return;
		}
		uint32_t next = at + 1;
		int width = 0;
		while (true) {
			width = 0;
			uint32_t i = next;
			while (i < source.size() && (source[i] == ' ' || source[i] == '\t')) {
				i++;
				width++;
			}
			if (i >= source.size()) {
				return;
			}
			const char c = source[i];
			if (c == '\r' || c == '\n' || c == '#') {
				while (i < source.size() && source[i] != '\n') {
					i++;
				}
				next = i + 1;
				continue;
			}
			if (c == ')' || c == ']' || c == '}') {
				return;
			}
			break;
		}
		for (size_t i = 0; i < brackets.size(); i++) {
			if (brackets[i].unclosed && width <= brackets[i].indent) {
				close_from(i);
				return;
			}
		}
	}

	// From "#" to the end of the line. The token ends before the spaces, tabs
	// and carriage returns at the end of the line (token.h).
	void comment() {
		const uint32_t start = at;
		while (!at_end() && peek() != '\n') {
			advance();
		}
		const bool doc = source.compare(start, 2, "##") == 0 && source.compare(start, 3, "###") != 0;
		trivia(doc ? TokenKind::DocComment : TokenKind::Comment, start);
	}

	// At the start of a line outside parentheses: measures the indentation and
	// emits Indent or Dedent. Blank and comment-only lines are skipped.
	void line_start() {
		while (true) {
			const uint32_t start = at;
			while (peek() == ' ' || peek() == '\t') {
				advance();
			}
			const int width = int(at - start);
			if (at_end()) {
				return;
			}
			const unsigned char c = peek();
			if (c == '\r') {
				carriage_return();
				continue;
			}
			if (c == '\n') {
				advance();
				continue;
			}
			if (c == '#') {
				comment();
				continue;
			}
			if (width > 0 && indent_char == 0) {
				indent_char = source[start];
			}
			if (source.substr(start, width).find_first_not_of(indent_char) != std::string_view::npos) {
				error(start, at, "Indentation mixes tabs and spaces.", code::INDENT);
			}
			if (!lambda_blocks.empty() && (width <= indents.front().width || c == ')' || c == ']' || c == '}' || c == ',')) {
				// The lambda's block ends, and the expression around it goes on.
				close_lambda_block();
				return;
			}
			if (width > indents.back().width) {
				indents.push_back({ width, block_of_branches });
				push(TokenKind::Indent, at);
			} else {
				while (width < indents.back().width) {
					indents.pop_back();
					push(TokenKind::Dedent, at);
				}
				if (width != indents.back().width) {
					// A block of its own, so that dedents still balance indents.
					error(start, at, "Indentation does not match any outer block.", code::INDENT);
					indents.push_back({ width, false });
					push(TokenKind::Indent, at);
				}
			}
			return;
		}
	}

	void end_line() {
		if (line_has_tokens) {
			push(TokenKind::Newline, at);
			line_has_tokens = false;
			block_of_branches = line.match && line.last == TokenKind::Colon;
			line = {};
		}
	}

	void number() {
		const uint32_t start = at;
		const NumberText number = Scanner::number();
		if (number.is_float) {
			push(TokenKind::Float, start);
			return;
		}
		push(TokenKind::Int, start);
		const IntBits bits = int_bits(number);
		if (bits.overflow || (number.base == 10 && bits.value > TWO_TO_63)) {
			error(start, at, "Integer literal is too large for int.", code::NUMBER);
		}
	}

	void string(TokenKind p_kind, bool p_raw) {
		const uint32_t start = at;
		value.clear();
		Scanner::string(p_kind != TokenKind::String || p_raw, p_raw, value);
		push(p_kind, start);
	}

	void punctuation() {
		const uint32_t start = at;
		const unsigned char c = peek();
		const unsigned char next = peek(1);
		if (c == '.' && is_digit(next)) {
			number();
			return;
		}
		if ((c == '&' || c == '^') && (next == '"' || next == '\'')) {
			string(c == '&' ? TokenKind::StringName : TokenKind::NodePath, false);
			return;
		}
		static constexpr std::pair<std::string_view, TokenKind> spellings[] = { PETRICHOR_SYNTAX_TOKENS(PETRICHOR_SYNTAX_TOKEN_NONE, PETRICHOR_SYNTAX_TOKEN_NONE, PETRICHOR_SYNTAX_TOKEN_SPELLING) };
		TokenKind kind = TokenKind::Invalid;
		size_t length = 0;
		for (const auto &[spelling, candidate] : spellings) {
			if (spelling.size() > length && source.compare(at, spelling.size(), spelling) == 0) {
				kind = candidate;
				length = spelling.size();
			}
		}
		switch (kind) {
			case TokenKind::Invalid:
				advance();
				trivia(TokenKind::Invalid, start);
				error(start, at, std::string("Unexpected character \"") + char(c) + "\".", code::CHARACTER);
				return;
			case TokenKind::Comma:
				// Between statements only the patterns of a branch have commas.
				if (!lambda_blocks.empty() && at_statement() && !(indents.back().branches && !line.colon)) {
					close_lambda_block();
				}
				break;
			// Line breaks inside brackets are ignored too, as in GDScript.
			case TokenKind::ParenOpen:
			case TokenKind::BracketOpen:
			case TokenKind::BraceOpen:
				open_bracket();
				break;
			case TokenKind::ParenClose:
			case TokenKind::BracketClose:
			case TokenKind::BraceClose:
				if (!close_bracket()) {
					unmatched(start);
					return;
				}
				break;
			default:
				break;
		}
		at += uint32_t(length);
		push(kind, start);
	}

	// A backslash at the end of a line continues it, past blank and comment
	// lines, as in GDScript (modules/gdscript/gdscript_tokenizer.cpp:1409-1412; ed1daf0).
	void line_continuation() {
		const uint32_t start = at;
		trivia(TokenKind::LineContinuation, at);
		advance();
		while (peek() != '\n') {
			advance();
		}
		advance();
		while (!at_end() && rest_of_line_empty(at)) {
			while (peek() == ' ' || peek() == '\t' || peek() == '\r') {
				advance();
			}
			if (peek() == '#') {
				comment();
			}
			if (peek() == '\n') {
				advance();
			}
		}
		if (at_end()) {
			error(start, start + 1, "\"\\\" joins the next line to this one, and there is none.", code::EXPECTED);
		}
	}

public:
	Lexer(base::FileId p_file, const std::shared_ptr<const base::SourceText> &p_text, const LexHints &p_hints, LexResult &r_result) :
			Scanner(p_text->text(), r_result.diagnostics, p_file, p_text->fingerprint()), text(p_text), resets(p_hints.resets), unclosed(p_hints.unclosed), result(r_result) {
		// Hints are looked up by binary search.
		std::sort(resets.begin(), resets.end());
		std::sort(unclosed.begin(), unclosed.end());
	}

	// Bytes that are no UTF-8 stay part of the name, string or comment they are
	// in, and only the first are reported.
	void check_encoding() {
		for (uint32_t i = 0; i < source.size();) {
			const size_t size = (unsigned char)source[i] < 0x80 ? 1 : base::utf8_character(source.substr(i));
			if (size == 0) {
				error(i, i + 1, "The file is not UTF-8 text here.", code::ENCODING);
				return;
			}
			i += uint32_t(size);
		}
	}

	// At a carriage return between tokens. Without a line feed it ends no line,
	// which is an error, as in GDScript; the first is reported.
	void carriage_return() {
		if (peek(1) != '\n' && !stray_return) {
			error(at, at + 1, "This carriage return ends no line without a line feed after it.", code::CHARACTER);
			stray_return = true;
		}
		advance();
	}

	void run() {
		check_encoding();
		line_start();
		while (!at_end()) {
			const unsigned char c = peek();
			if (c == ' ' || c == '\t') {
				advance();
			} else if (c == '\r') {
				carriage_return();
			} else if (c == '#') {
				comment();
			} else if (c == '\\' && (peek(1) == '\n' || (peek(1) == '\r' && peek(2) == '\n'))) {
				line_continuation();
			} else if (c == '\n') {
				if (block_opens) {
					open_lambda_block();
				}
				if (!brackets.empty()) {
					recover_brackets();
				}
				// The line break token belongs to the line it ends.
				if (at_statement()) {
					end_line();
					advance();
					line_start();
				} else {
					advance();
				}
			} else if (is_digit(c)) {
				number();
			} else if (c == 'r' && (peek(1) == '"' || peek(1) == '\'')) {
				string(TokenKind::String, true);
			} else if (is_identifier_start(c)) {
				const uint32_t start = at;
				while (is_identifier_char(peek())) {
					advance();
				}
				push(keyword_or_identifier(source.substr(start, at - start)), start);
			} else if (c == '"' || c == '\'') {
				string(TokenKind::String, false);
			} else {
				punctuation();
			}
		}
		close_lambda_blocks(0);
		end_line();
		while (indents.size() > 1) {
			indents.pop_back();
			push(TokenKind::Dedent, at);
		}
		push(TokenKind::EndOfFile, at);
		for (const Bracket &bracket : brackets) {
			result.open_at_end.push_back(bracket.offset);
			if (bracket.unclosed) {
				never_closed(bracket, at);
			}
		}
		kinds.shrink_to_fit();
		offsets.shrink_to_fit();
		result.tokens = TokenArray(text, std::move(kinds), std::move(offsets));
	}
};

// The literal of a String, StringName or NodePath token, read again: its value
// and where the lexer ended it, which is past trailing whitespace when the
// string is never closed.
struct StringRead {
	std::string value;
	uint32_t end = 0;
};

StringRead read_string(const TokenArray &p_tokens, TokenIndex p_token) {
	const uint32_t offset = p_tokens.offset(p_token);
	const std::string_view source = p_tokens.source().text();
	const bool prefixed = p_tokens.kind(p_token) != TokenKind::String || source[offset] == 'r';
	const bool raw = p_tokens.kind(p_token) == TokenKind::String && source[offset] == 'r';
	Scanner scanner(source, offset);
	StringRead result;
	scanner.string(prefixed, raw, result.value);
	result.end = scanner.position();
	return result;
}

NumberText read_number(const TokenArray &p_tokens, TokenIndex p_token) {
	return Scanner(p_tokens.source().text(), p_tokens.offset(p_token)).number();
}

} // namespace

LexResult lex(base::FileId p_file, const std::shared_ptr<const base::SourceText> &p_text, const LexHints &p_hints) {
	LexResult result;
	Lexer(p_file, p_text, p_hints, result).run();
	return result;
}

// The value functions of token.h are defined here, beside the scanner they
// share with the lexer.

IntLiteral int_value(const TokenArray &p_tokens, TokenIndex p_token) {
	const NumberText number = read_number(p_tokens, p_token);
	const IntBits bits = int_bits(number);
	return { int64_t(bits.value), number.base == 10 && bits.value == TWO_TO_63 };
}

double float_value(const TokenArray &p_tokens, TokenIndex p_token) {
	// In the classic locale, whatever C locale the host process has set.
	std::istringstream stream(read_number(p_tokens, p_token).digits);
	stream.imbue(std::locale::classic());
	double value = 0.0;
	stream >> value;
	// An overflow fails the stream, leaving the largest double or infinity by
	// the standard library; GDScript gives infinity
	// (core/string/ustring.cpp:2551-2565; ed1daf0). An underflow may fail it
	// too, leaving the value.
	if (stream.fail() && value >= 1.0) {
		value = std::numeric_limits<double>::infinity();
	}
	return value;
}

std::string string_value(const TokenArray &p_tokens, TokenIndex p_token) {
	return read_string(p_tokens, p_token).value;
}

bool spans_lines(const TokenArray &p_tokens, TokenIndex p_token) {
	const uint32_t offset = p_tokens.offset(p_token);
	const std::string_view literal = p_tokens.source().text().substr(offset, read_string(p_tokens, p_token).end - offset);
	return literal.find('\n') != std::string_view::npos;
}

} // namespace petrichor::compiler::syntax
