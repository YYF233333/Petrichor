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

struct CharacterRange {
	uint32_t first;
	uint32_t last;
};
#include "compiler/syntax/letters.gen.inc"

bool is_digit(unsigned char c) {
	return c >= '0' && c <= '9';
}

// A byte that is no UTF-8 stands for itself.
struct Character {
	uint32_t code = 0;
	uint32_t size = 0;
	bool valid = true;
};

Character character(std::string_view p_text) {
	if (p_text.empty()) {
		return {};
	}
	const uint32_t first = static_cast<unsigned char>(p_text[0]);
	if (first < 0x80) {
		return { first, 1 };
	}
	const uint32_t size = uint32_t(base::utf8_character(p_text));
	if (size == 0) {
		return { first, 1, false };
	}
	uint32_t code = first & (0x7Fu >> size);
	for (uint32_t i = 1; i < size; i++) {
		code = code << 6 | (static_cast<unsigned char>(p_text[i]) & 0x3F);
	}
	return { code, size };
}

template <size_t N>
bool among(uint32_t p_code, const CharacterRange (&p_ranges)[N]) {
	const CharacterRange *const after = std::upper_bound(p_ranges, p_ranges + N, p_code, [](uint32_t p_at, const CharacterRange &p_range) { return p_at < p_range.first; });
	return after != p_ranges && p_code <= (after - 1)->last;
}

// Spec 01 §1.3.1. Bytes that are no UTF-8 stay in the name around them, as they have an error of their own.
bool begins_name(const Character &p_character) {
	const uint32_t c = p_character.code;
	if (c < 0x80) {
		return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_';
	}
	return !p_character.valid || among(c, STARTS);
}

bool continues_name(const Character &p_character) {
	const uint32_t c = p_character.code;
	return c < 0x80 ? begins_name(p_character) || is_digit(uint8_t(c)) : !p_character.valid || among(c, CONTINUES);
}

// Spec 01 §1.3.2: the characters that turn the direction of a text, which only an escape writes.
bool turns_direction(uint32_t p_code) {
	return p_code == 0x200E || p_code == 0x200F || (p_code >= 0x202A && p_code <= 0x202E) || (p_code >= 0x2066 && p_code <= 0x2069);
}

std::string hexadecimal(uint32_t p_code) {
	std::string text;
	for (uint32_t digits = 0; digits < 4 || p_code > 0; digits++, p_code >>= 4) {
		text.insert(text.begin(), "0123456789ABCDEF"[p_code & 0xF]);
	}
	return text;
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
		bool refused = false; // A point that the number cannot have.
		const auto take_digits = [&]() {
			bool after_digit = false;
			while (digit(peek()) || peek() == '_') {
				if (peek() != '_') {
					digits.push_back(char(peek()));
				} else if (!misplaced && !after_digit) {
					misplaced = true;
					error(at, at + 1, "In a number, one \"_\" can stand behind each digit.", code::NUMBER);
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
				refused = true;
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
			refused = true;
		}
		// What is behind such a point belongs to the wrong number. It is no member, which the
		// type of the number would be said to lack.
		if (refused && continues_name(next_character(1))) {
			advance();
			take_name();
		}
		// A digit the base does not have, or a letter, ends the number in an
		// error: 0b102, 0xFG, 12px.
		const bool trailing = !refused && continues_name(next_character());
		take_name();
		if (digits.empty()) {
			error(start, at, "Expected digits after \"" + std::string(source.substr(start, 2)) + "\".", code::NUMBER);
			digits = "0";
		} else if (trailing) {
			error(start, at, "\"" + std::string(source.substr(start, at - start)) + "\" is not a number.", code::NUMBER);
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
			if (c != '\\') {
				const Character next = next_character();
				if (turns_direction(next.code)) {
					error(at, at + next.size, "This character turns the direction of the text around it. Write \"\\u" + hexadecimal(next.code) + (p_raw ? "\" in a string without \"r\" instead." : "\" instead."), code::CHARACTER);
				}
				r_value.append(source.substr(at, next.size));
				at += next.size;
				continue;
			}
			advance();
			if (p_raw) {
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

	Character next_character(uint32_t p_offset = 0) const {
		return character(source.substr(std::min<size_t>(at + p_offset, source.size())));
	}

	void take_name() {
		for (Character next = next_character(); continues_name(next); next = next_character()) {
			at += next.size;
		}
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
		at += next_character().size;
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
				if (!hex_digits(p_begin, c == 'U' ? 6 : 4, code)) {
					return;
				}
				// Beyond U+FFFF also as a UTF-16 pair, such as \uD83D\uDE00.
				if (code >= 0xD800 && code <= 0xDBFF && peek() == '\\' && (peek(1) == 'u' || peek(1) == 'U')) {
					const uint32_t second = at;
					advance();
					const bool wide = peek() == 'U';
					advance();
					uint32_t trail = 0;
					if (!hex_digits(second, wide ? 6 : 4, trail)) {
						return;
					}
					if (trail >= 0xDC00 && trail <= 0xDFFF) {
						code = 0x10000 + ((code - 0xD800) << 10) + (trail - 0xDC00);
					}
				}
				if (code == 0) {
					error(p_begin, at, "A string of Godot cannot hold the character 0.", code::ESCAPE);
				} else if ((code >= 0xD800 && code <= 0xDFFF) || code > 0x10FFFF) {
					error(p_begin, at, "\"" + std::string(source.substr(p_begin, at - p_begin)) + "\" is not a character.", code::ESCAPE);
				} else {
					append_utf8(r_value, code);
				}
				return;
			}
			default:
				break;
		}
		error(p_begin, at, "There is no escape \"" + std::string(source.substr(p_begin, at - p_begin)) + "\". For a backslash write \"\\\\\".", code::ESCAPE);
	}

	bool hex_digits(uint32_t p_begin, int p_count, uint32_t &r_code) {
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
				error(p_begin, at, std::string(p_count == 4 ? "\"\\u\"" : "\"\\U\"") + " needs " + std::to_string(p_count) + " hexadecimal digits, not " + std::to_string(i) + ".", code::ESCAPE);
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

// Which bracket of a text closes which. A closing bracket closes the last one
// open of its shape, and those after that one are never closed. Without such a
// one it is the wrong one for the last one open on its line, or closes none.
//
// So a bracket that is not closed takes the closing one of those of its shape
// around it, and the outermost of them is the one found open. Where a text has
// such ones, a second reading goes by the indentation, inside them alone: one
// ends before a line of code that is indented no more than its own and begins
// with no closing bracket, unless brackets in it are open that do close. And a
// closing bracket at the start of a line closes one of a line indented as much,
// if so many brackets after that one can be the ones not closed.
class Pairing {
public:
	std::vector<Bracket> brackets;
	std::vector<TokenIndex> unmatched;

	// `p_brackets`: each with the number of its line.
	Pairing(const TokenArray &p_tokens, const std::vector<std::pair<TokenIndex, uint32_t>> &p_brackets) :
			tokens(p_tokens) {
		for (const auto &[token, number] : p_brackets) {
			line = number;
			take(token);
		}
		const auto unclosed = [](const Bracket &p_pair) { return p_pair.close == NO_TOKEN; };
		if (std::none_of(brackets.begin(), brackets.end(), unclosed)) {
			return;
		}
		first = std::move(brackets);
		brackets.clear();
		unmatched.clear();
		open.clear();
		std::fill(std::begin(by_shape), std::end(by_shape), 0u);
		bool line_begins = true;
		for (TokenIndex token = 0; token < tokens.size(); token++) {
			const TokenKind kind = tokens.kind(token);
			if (is_trivia(kind)) {
				continue;
			}
			if (line_begins) {
				begin_line(token);
			}
			if (is_opening(kind) || is_closing(kind)) {
				take(token);
			}
			line_begins = kind == TokenKind::Newline;
		}
	}

private:
	struct Open {
		size_t place; // In `brackets`.
		size_t shape;
		uint32_t line;
		uint32_t width; // The indentation of its line, in the second reading.
		bool doubtful; // The first reading found it never closed, and nothing has explained why.
	};

	const TokenArray &tokens;
	std::vector<Open> open;
	uint32_t by_shape[3] = {}; // How many of `open`.
	std::vector<Bracket> first; // What the first reading found, in the second.
	std::vector<size_t> doubtful[3]; // The places in `open` of the doubtful ones, by shape.
	uint32_t line = 0; // The number of the line being read,
	TokenIndex line_first = NO_TOKEN; // its first token,
	uint32_t width = 0; // and its indentation, both in the second reading.

	static size_t shape_of(TokenKind p_kind) {
		return p_kind == TokenKind::ParenOpen || p_kind == TokenKind::ParenClose ? 0 : (p_kind == TokenKind::BracketOpen || p_kind == TokenKind::BracketClose ? 1 : 2);
	}

	void leave() {
		const Open &last = open.back();
		by_shape[last.shape]--;
		if (last.doubtful) {
			doubtful[last.shape].pop_back();
		}
		open.pop_back();
	}

	void begin_line(TokenIndex p_token) {
		line++;
		line_first = p_token;
		width = indentation_before(tokens, p_token).size();
		while (!is_closing(tokens.kind(p_token)) && !open.empty() && open.back().doubtful && width <= open.back().width) {
			leave();
		}
	}

	// At a closing bracket of `p_shape` that begins its line: the bracket whose
	// line is indented as much, if the ones after it can all be never closed: each
	// was found so, or takes the place of one of its shape that was. Else
	// `open.size()`. The search is short, as every closing bracket makes one.
	size_t opened_at_width(size_t p_shape) const {
		const size_t none = open.size();
		size_t others = 0;
		for (size_t i = none, steps = 0; i-- > 0 && steps < 64; steps++) {
			const Open &each = open[i];
			if (each.shape == p_shape && each.width == width) {
				return i;
			}
			if (!each.doubtful && (each.shape != p_shape || ++others > doubtful[p_shape].size())) {
				return none;
			}
		}
		return none;
	}

	void take(TokenIndex p_token) {
		const TokenKind kind = tokens.kind(p_token);
		const size_t shape = shape_of(kind);
		if (is_opening(kind)) {
			const bool doubt = !first.empty() && first[brackets.size()].close == NO_TOKEN;
			if (doubt) {
				doubtful[shape].push_back(open.size());
			}
			by_shape[shape]++;
			open.push_back({ brackets.size(), shape, line, width, doubt });
			brackets.push_back({ p_token, NO_TOKEN });
			return;
		}
		const size_t aligned = p_token == line_first && !doubtful[shape].empty() ? opened_at_width(shape) : open.size();
		// How many the first reading had closed and this one does not. As many of
		// the doubtful ones get their closing brackets, this one perhaps first.
		size_t explained = 0;
		if (aligned < open.size()) {
			while (open.size() - 1 > aligned) {
				explained += !open.back().doubtful;
				leave();
			}
			explained -= explained > 0 && open.back().doubtful;
		} else if (by_shape[shape] > 0) {
			while (open.back().shape != shape) {
				leave();
			}
		} else if (open.empty() || open.back().line != line) {
			unmatched.push_back(p_token);
			return;
		}
		brackets[open.back().place].close = p_token;
		leave();
		for (; explained > 0 && !doubtful[shape].empty(); explained--) {
			open[doubtful[shape].back()].doubtful = false;
			doubtful[shape].pop_back();
		}
	}
};

class Lexer : Scanner {
	const std::shared_ptr<const base::SourceText> &text;
	LexResult &result;
	std::vector<TokenKind> kinds;
	std::vector<uint32_t> offsets;
	std::string value; // Of the string being read, which the token does not keep (string_value()).
	std::vector<std::pair<TokenIndex, uint32_t>> brackets; // Each with the number of its line.
	uint32_t line = 0;
	bool line_has_tokens = false;
	bool stray_return = false;

	// A token the parser reads, from `p_start`.
	void push(TokenKind p_kind, uint32_t p_start) {
		trivia(p_kind, p_start);
		line_has_tokens = true;
	}

	// A token the parser skips, from `p_start`.
	void trivia(TokenKind p_kind, uint32_t p_start) {
		kinds.push_back(p_kind);
		offsets.push_back(p_start);
	}

	void pair_brackets() {
		Pairing pairing(result.tokens, brackets);
		result.brackets = std::move(pairing.brackets);
		for (const TokenIndex token : pairing.unmatched) {
			const base::Span span = result.tokens.span(token);
			error(span.begin, span.end, "This \"" + std::string(result.tokens.text(token)) + "\" closes nothing.", code::BRACKET);
			result.tokens.drop_bracket(token);
		}
	}

	// The line break belongs to the line it ends.
	void end_line() {
		if (line_has_tokens) {
			trivia(TokenKind::Newline, at);
			line_has_tokens = false;
			line++;
		}
	}

	bool rest_of_line_empty(uint32_t p_from) const {
		uint32_t i = p_from;
		while (i < source.size() && (source[i] == ' ' || source[i] == '\t' || source[i] == '\r')) {
			i++;
		}
		return i >= source.size() || source[i] == '\n' || source[i] == '#';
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

	void number() {
		const uint32_t start = at;
		const NumberText number = Scanner::number();
		if (number.is_float) {
			push(TokenKind::Float, start);
			return;
		}
		push(TokenKind::Int, start);
		const IntBits bits = int_bits(number);
		if (bits.overflow || bits.value > TWO_TO_63) {
			error(start, at, "The largest \"int\" is 9223372036854775807.", code::NUMBER);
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
			case TokenKind::Invalid: {
				const Character wrong = next_character();
				at += wrong.size;
				trivia(TokenKind::Invalid, start);
				error(start, at, c == '\\' ? "\"\\\" has to be the last character of its line." : "Unexpected character \"" + std::string(source.substr(start, wrong.size)) + "\"" + (c < 0x80 ? "." : " (U+" + hexadecimal(wrong.code) + ")."), code::CHARACTER);
				return;
			}
			default:
				break;
		}
		at += uint32_t(length);
		push(kind, start);
		if (is_opening(kind) || is_closing(kind)) {
			brackets.push_back({ TokenIndex(kinds.size() - 1), line });
		}
	}

	// A backslash at the end of a line continues it, past blank and comment
	// lines (spec 01 §1.1 item 3).
	void line_continuation() {
		trivia(TokenKind::LineContinuation, at);
		advance();
		while (peek() != '\n') {
			advance();
		}
		advance();
		while (!at_end() && rest_of_line_empty(at)) {
			while (peek() == ' ' || peek() == '\t' || peek() == '\r') {
				if (peek() == '\r') {
					carriage_return();
				} else {
					advance();
				}
			}
			if (peek() == '#') {
				comment();
			}
			if (peek() == '\n') {
				advance();
			}
		}
	}

public:
	Lexer(base::FileId p_file, const std::shared_ptr<const base::SourceText> &p_text, LexResult &r_result) :
			Scanner(p_text->text(), r_result.diagnostics, p_file, p_text->fingerprint()), text(p_text), result(r_result) {}

	// Bytes that are no UTF-8 stay part of the name, string or comment they are
	// in, and only the first are reported.
	void check_encoding() {
		for (uint32_t i = 0; i < source.size();) {
			const size_t size = (unsigned char)source[i] < 0x80 ? 1 : base::utf8_character(source.substr(i));
			if (size == 0) {
				error(i, i + 1, "This is not UTF-8. Save the file as UTF-8.", code::ENCODING);
				return;
			}
			i += uint32_t(size);
		}
	}

	// At a carriage return between tokens. Without a line feed it ends no line,
	// which is an error, as in GDScript; the first is reported.
	void carriage_return() {
		if (peek(1) != '\n' && !stray_return) {
			error(at, at + 1, "This line ends with a carriage return alone. Save the file with LF or CR LF at the ends of lines.", code::CHARACTER);
			stray_return = true;
		}
		advance();
	}

	void run() {
		check_encoding();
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
				end_line();
				advance();
			} else if (is_digit(c)) {
				number();
			} else if (c == 'r' && (peek(1) == '"' || peek(1) == '\'')) {
				string(TokenKind::String, true);
			} else if (begins_name(next_character())) {
				const uint32_t start = at;
				take_name();
				push(keyword_or_identifier(source.substr(start, at - start)), start);
			} else if (c == '"' || c == '\'') {
				string(TokenKind::String, false);
			} else {
				punctuation();
			}
		}
		end_line();
		trivia(TokenKind::EndOfFile, at);
		kinds.shrink_to_fit();
		offsets.shrink_to_fit();
		result.tokens = TokenArray(text, std::move(kinds), std::move(offsets));
		pair_brackets();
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

LexResult lex(base::FileId p_file, const std::shared_ptr<const base::SourceText> &p_text) {
	LexResult result;
	Lexer(p_file, p_text, result).run();
	return result;
}

// The value functions of token.h are defined here, beside the scanner they
// share with the lexer.

IntLiteral int_value(const TokenArray &p_tokens, TokenIndex p_token) {
	const NumberText number = read_number(p_tokens, p_token);
	const IntBits bits = int_bits(number);
	return { int64_t(bits.value), bits.value == TWO_TO_63 };
}

double float_value(const TokenArray &p_tokens, TokenIndex p_token) {
	return float_value(read_number(p_tokens, p_token).digits);
}

double float_value(std::string_view p_digits) {
	// In the classic locale, whatever C locale the host process has set.
	std::istringstream stream{ std::string(p_digits) };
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
