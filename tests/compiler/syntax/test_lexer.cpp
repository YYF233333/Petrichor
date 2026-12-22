#include "base/support.h"
#include "compiler/syntax/lexer.h"
#include "doctest.h"

#include <limits>
#include <ostream> // for doctest to print a std::string_view
#include <string>
#include <vector>

using namespace petrichor::compiler;
using syntax::TokenIndex;
using syntax::TokenKind;

namespace {

syntax::LexResult lex_text(const std::string &p_text, const syntax::LexHints &p_hints = {}) {
	return syntax::lex(base::FileId(), base::SourceText::make(p_text), p_hints);
}

// The tokens the parser reads, which the old lexer listed apart from trivia,
// so that the ported tests index them as before.
std::vector<TokenIndex> syntax_tokens(const syntax::TokenArray &p_tokens) {
	std::vector<TokenIndex> result;
	for (TokenIndex i = 0; i < p_tokens.size(); i++) {
		if (!syntax::is_trivia(p_tokens.kind(i))) {
			result.push_back(i);
		}
	}
	return result;
}

std::vector<TokenIndex> trivia_tokens(const syntax::TokenArray &p_tokens) {
	std::vector<TokenIndex> result;
	for (TokenIndex i = 0; i < p_tokens.size(); i++) {
		if (syntax::is_trivia(p_tokens.kind(i))) {
			result.push_back(i);
		}
	}
	return result;
}

std::vector<TokenKind> kinds(const std::string &p_source) {
	const syntax::LexResult lexed = lex_text(p_source);
	std::vector<TokenKind> result;
	for (const TokenIndex token : syntax_tokens(lexed.tokens)) {
		result.push_back(lexed.tokens.kind(token));
	}
	return result;
}

bool has_token(const syntax::TokenArray &p_tokens, TokenKind p_kind, uint32_t p_offset) {
	for (TokenIndex i = 0; i < p_tokens.size(); i++) {
		if (p_tokens.kind(i) == p_kind && p_tokens.offset(i) == p_offset) {
			return true;
		}
	}
	return false;
}

bool is_gap(char p_byte) {
	return p_byte == ' ' || p_byte == '\t' || p_byte == '\r' || p_byte == '\n';
}

bool is_name_byte(unsigned char p_byte) {
	return (p_byte >= 'a' && p_byte <= 'z') || (p_byte >= 'A' && p_byte <= 'Z') || (p_byte >= '0' && p_byte <= '9') || p_byte == '_' || p_byte >= 0x80;
}

bool is_quote(char p_byte) {
	return p_byte == '"' || p_byte == '\'';
}

// Whether `p_text` is a whole token of kind `p_kind` as written.
bool spells(TokenKind p_kind, const std::string &p_text) {
	if (syntax::is_layout(p_kind)) {
		return p_text.empty();
	}
	if (p_text.empty()) {
		return false;
	}
	switch (p_kind) {
		case TokenKind::Identifier: {
			if (p_text[0] >= '0' && p_text[0] <= '9') {
				return false;
			}
			for (const char c : p_text) {
				if (!is_name_byte(static_cast<unsigned char>(c))) {
					return false;
				}
			}
			for (int kind = int(TokenKind::Await); kind <= int(TokenKind::While); kind++) {
				if (p_text == syntax::token_spelling(TokenKind(kind))) {
					return false;
				}
			}
			return true;
		}
		case TokenKind::Int:
		case TokenKind::Float: {
			if (!(p_text[0] == '.' || (p_text[0] >= '0' && p_text[0] <= '9'))) {
				return false;
			}
			for (size_t i = 0; i < p_text.size(); i++) {
				const char c = p_text[i];
				const bool sign = (c == '+' || c == '-') && (p_text[i - 1] == 'e' || p_text[i - 1] == 'E');
				if (!is_name_byte(static_cast<unsigned char>(c)) && c != '.' && !sign) {
					return false;
				}
			}
			return true;
		}
		case TokenKind::String:
			return is_quote(p_text[0]) || (p_text.size() > 1 && p_text[0] == 'r' && is_quote(p_text[1]));
		case TokenKind::StringName:
			return p_text.size() > 1 && p_text[0] == '&' && is_quote(p_text[1]);
		case TokenKind::NodePath:
			return p_text.size() > 1 && p_text[0] == '^' && is_quote(p_text[1]);
		case TokenKind::Comment:
			return p_text[0] == '#' && p_text.find('\n') == std::string::npos && !(p_text.rfind("##", 0) == 0 && p_text.rfind("###", 0) != 0);
		case TokenKind::DocComment:
			return p_text.rfind("##", 0) == 0 && p_text.rfind("###", 0) != 0 && p_text.find('\n') == std::string::npos;
		case TokenKind::LineContinuation:
			return p_text == "\\";
		case TokenKind::Invalid:
			return p_text.size() == 1;
		case TokenKind::And:
			return p_text == "and" || p_text == "&&";
		case TokenKind::Or:
			return p_text == "or" || p_text == "||";
		default:
			return p_text == syntax::token_spelling(p_kind);
	}
}

// The invariants of token.h on one token array. A token's end is derived by
// stepping back over whitespace from the next token, so the gaps are
// whitespace by construction; what makes the check bite is that every token
// must also be a whole token of its kind, so that bytes the lexer put in no
// token would show inside the token before them. Stops at the first broken
// order, where the rest would only repeat it; a failed REQUIRE would end the
// whole run (DOCTEST_CONFIG_NO_EXCEPTIONS_BUT_WITH_ALL_ASSERTS).
void check_token_array(const std::string &p_text, const syntax::TokenArray &p_tokens) {
	CHECK(p_tokens.size() > 0);
	if (p_tokens.size() == 0) {
		return;
	}
	const TokenIndex last = p_tokens.size() - 1;
	CHECK(p_tokens.kind(last) == TokenKind::EndOfFile);
	CHECK(p_tokens.offset(last) == p_text.size());
	std::string joined;
	uint32_t at = 0;
	for (TokenIndex i = 0; i < p_tokens.size(); i++) {
		const uint32_t offset = p_tokens.offset(i);
		const bool ordered = offset >= at && offset <= p_text.size();
		CHECK_MESSAGE(ordered, "token ", i, " begins at ", offset, ", before the one before it ends at ", at, " or past the text");
		if (!ordered) {
			return;
		}
		for (; at < offset; at++) {
			const bool gap = is_gap(p_text[at]);
			CHECK_MESSAGE(gap, "byte ", at, " is in no token");
			if (!gap) {
				return;
			}
			joined += p_text[at];
		}
		const TokenKind kind = p_tokens.kind(i);
		const std::string text(p_tokens.text(i));
		CHECK_MESSAGE(spells(kind, text), "token ", i, ", ", syntax::token_name(kind), ", is \"", text, "\"");
		CHECK_MESSAGE((text.empty() || !is_gap(text.back())), "token ", i, " ends with whitespace");
		CHECK_MESSAGE((i == last || kind != TokenKind::EndOfFile), "token ", i, " ends the file early");
		joined += text;
		at = p_tokens.end(i);
	}
	CHECK(joined == p_text);
}

// On the lexing the parser does first and, where brackets are left open, on
// the one it does next with them as hints.
void check_tokens(const std::string &p_text) {
	const syntax::LexResult plain = lex_text(p_text);
	check_token_array(p_text, plain.tokens);
	if (!plain.open_at_end.empty()) {
		syntax::LexHints hints;
		hints.unclosed = plain.open_at_end;
		check_token_array(p_text, lex_text(p_text, hints).tokens);
	}
}

} // namespace

TEST_CASE("&& and || spell and and or, and a backslash continues a line, as in GDScript") {
	using K = TokenKind;
	const std::vector<K> expected = {
		K::Identifier, K::Equal, K::Identifier, K::And, K::Identifier, K::Or, K::Identifier, K::Newline, K::EndOfFile
	};
	CHECK(kinds("x = a && b || c\n") == expected);
	CHECK(kinds("x = a && \\\n\t\tb || c\n") == expected);
	CHECK(kinds("x = a && \\\r\n\t\tb || c\r\n") == expected);
	// Past blank and comment lines, as godot_dialogue_manager's
	// dialogue_responses_menu.gd continues a condition.
	CHECK(kinds("x = a && \\\n\t# why\n\n\t\tb || c\n") == expected);
	CHECK(kinds("x = a && \\\r\n\t# why\r\n\r\n\t\tb || c\r\n") == expected);
}

TEST_CASE("numbers") {
	// A point is a decimal point unless another follows it
	// (modules/gdscript/gdscript_tokenizer.cpp:726-749, 1496-1498; ed1daf0).
	const syntax::LexResult lexed = lex_text("1_000 0xFF 0b101 2.5 1e3 7 .5 1. 1.e2 [1..]");
	const syntax::TokenArray &tokens = lexed.tokens;
	const std::vector<TokenIndex> at = syntax_tokens(tokens);
	CHECK(lexed.diagnostics.empty());
	CHECK(syntax::int_value(tokens, at[0]).value == 1000);
	CHECK(syntax::int_value(tokens, at[1]).value == 255);
	CHECK(syntax::int_value(tokens, at[2]).value == 5);
	CHECK(tokens.kind(at[3]) == TokenKind::Float);
	CHECK(syntax::float_value(tokens, at[3]) == 2.5);
	CHECK(tokens.kind(at[4]) == TokenKind::Float);
	CHECK(syntax::float_value(tokens, at[4]) == 1000.0);
	CHECK(tokens.kind(at[5]) == TokenKind::Int);
	CHECK(syntax::float_value(tokens, at[6]) == 0.5);
	CHECK(tokens.kind(at[7]) == TokenKind::Float);
	CHECK(syntax::float_value(tokens, at[7]) == 1.0);
	CHECK(syntax::float_value(tokens, at[8]) == 100.0);
	CHECK(tokens.kind(at[10]) == TokenKind::Int);
	CHECK(tokens.kind(at[11]) == TokenKind::PeriodPeriod);
}

// core/string/ustring.cpp:2551-2565 (ed1daf0).
TEST_CASE("a float literal out of range is infinity or zero, whatever the host's library stores") {
	const syntax::LexResult lexed = lex_text("1e999 1e-999");
	const std::vector<TokenIndex> at = syntax_tokens(lexed.tokens);
	CHECK(lexed.diagnostics.empty());
	CHECK(syntax::float_value(lexed.tokens, at[0]) == std::numeric_limits<double>::infinity());
	CHECK(syntax::float_value(lexed.tokens, at[1]) == 0.0);
}

TEST_CASE("a digit the base lacks, a letter after a number, or a second decimal point is an error") {
	for (const char *source : { "0b102", "0b2", "0xFG", "12px", "1.x", "1.5.floor()", ".5.3", "0x1.0" }) {
		CHECK_MESSAGE(lex_text(source).diagnostics.size() == 1, source);
	}
	const syntax::LexResult lexed = lex_text("0b1_01");
	const std::vector<TokenIndex> at = syntax_tokens(lexed.tokens);
	CHECK(lexed.diagnostics.empty());
	CHECK(syntax::int_value(lexed.tokens, at[0]).value == 5);
}

// Spec §2.2, as GDScript adds each character up to the closing quote
// (modules/gdscript/gdscript_tokenizer.cpp:1094-1114; 6b1d992).
TEST_CASE("strings in any quotes span lines, which are part of their values") {
	const syntax::LexResult lexed = lex_text("\"\"\"a\n\"b\"\n\"\"\" '''c''' \"d\n'e'\" 'f\r\ng' &\"h\ni\" x");
	const syntax::TokenArray &tokens = lexed.tokens;
	const std::vector<TokenIndex> at = syntax_tokens(tokens);
	CHECK(lexed.diagnostics.empty());
	REQUIRE(at.size() >= 6);
	CHECK(tokens.kind(at[0]) == TokenKind::String);
	CHECK(syntax::string_value(tokens, at[0]) == "a\n\"b\"\n");
	CHECK(syntax::string_value(tokens, at[1]) == "c");
	CHECK(syntax::string_value(tokens, at[2]) == "d\n'e'");
	CHECK(syntax::string_value(tokens, at[3]) == "f\r\ng");
	CHECK((tokens.kind(at[4]) == TokenKind::StringName && syntax::string_value(tokens, at[4]) == "h\ni"));
	CHECK((tokens.kind(at[5]) == TokenKind::Identifier && tokens.text(at[5]) == "x"));
}

// modules/gdscript/gdscript_tokenizer.cpp:929-1062.
TEST_CASE("strings decode escapes") {
	const syntax::LexResult lexed = lex_text("\"a\\n\\\"b\" 'c' \"\\a\\b\\f\\r\\t\\v\\\\\\'\" \"\\u00e9\\U01F600\\uD83D\\uDE00\" \"d\\\ne\\\r\nf\"");
	const syntax::TokenArray &tokens = lexed.tokens;
	const std::vector<TokenIndex> at = syntax_tokens(tokens);
	CHECK(lexed.diagnostics.empty());
	REQUIRE(at.size() >= 5);
	CHECK(syntax::string_value(tokens, at[0]) == "a\n\"b");
	CHECK(syntax::string_value(tokens, at[1]) == "c");
	CHECK(syntax::string_value(tokens, at[2]) == "\a\b\f\r\t\v\\'");
	CHECK(syntax::string_value(tokens, at[3]) == "\xC3\xA9\xF0\x9F\x98\x80\xF0\x9F\x98\x80");
	// A backslash at the end of a line continues the string; at the end of a
	// CRLF line the \n stays, as in GDScript (spec §2.2).
	CHECK(syntax::string_value(tokens, at[4]) == "de\nf");
}

TEST_CASE("an escape that is unknown or no code point is an error") {
	const auto messages = [](const std::string &p_source) {
		const syntax::LexResult lexed = lex_text(p_source);
		std::vector<std::string> result;
		for (const base::Diagnostic &error : lexed.diagnostics) {
			result.push_back(error.message);
		}
		return result;
	};
	CHECK(messages("\"\\q\"") == std::vector<std::string>{ "Unknown escape sequence." });
	CHECK(messages("\"\\u00g0\"") == std::vector<std::string>{ "Invalid hexadecimal digit in Unicode escape sequence." });
	CHECK(messages("\"\\uD83D\"") == std::vector<std::string>{ "Invalid Unicode code point in escape sequence." });
	CHECK(messages("\"\\uDE00\\uD83D\"") == std::vector<std::string>{ "Invalid Unicode code point in escape sequence.", "Invalid Unicode code point in escape sequence." });
	CHECK(messages("\"\\U110000\"") == std::vector<std::string>{ "Invalid Unicode code point in escape sequence." });
}

// modules/gdscript/gdscript_tokenizer.cpp:911-928, 1421-1423.
TEST_CASE("a raw string keeps its backslashes") {
	const syntax::LexResult lexed = lex_text("r\"a\\n\\\"b\\\\\" r'''c\\d''' r x");
	const syntax::TokenArray &tokens = lexed.tokens;
	const std::vector<TokenIndex> at = syntax_tokens(tokens);
	CHECK(lexed.diagnostics.empty());
	REQUIRE(at.size() >= 4);
	CHECK((tokens.kind(at[0]) == TokenKind::String && syntax::string_value(tokens, at[0]) == "a\\n\\\"b\\\\"));
	CHECK(syntax::string_value(tokens, at[1]) == "c\\d");
	CHECK((tokens.kind(at[2]) == TokenKind::Identifier && tokens.text(at[2]) == "r"));
}

// modules/gdscript/gdscript_tokenizer.cpp:1554-1576: a quote right after & or
// ^ begins a literal; otherwise they are operators.
TEST_CASE("&\"…\" is a StringName and ^\"…\" a NodePath") {
	const syntax::LexResult lexed = lex_text("&\"a\\tb\" ^'c/d' &'''e''' a & \"f\" b ^ 'g' a &= b");
	const syntax::TokenArray &tokens = lexed.tokens;
	const std::vector<TokenIndex> at = syntax_tokens(tokens);
	CHECK(lexed.diagnostics.empty());
	REQUIRE(at.size() >= 13);
	CHECK((tokens.kind(at[0]) == TokenKind::StringName && syntax::string_value(tokens, at[0]) == "a\tb" && tokens.span(at[0]).size() == 7));
	CHECK((tokens.kind(at[1]) == TokenKind::NodePath && syntax::string_value(tokens, at[1]) == "c/d"));
	CHECK((tokens.kind(at[2]) == TokenKind::StringName && syntax::string_value(tokens, at[2]) == "e"));
	CHECK(tokens.kind(at[4]) == TokenKind::Ampersand);
	CHECK(tokens.kind(at[5]) == TokenKind::String);
	CHECK(tokens.kind(at[7]) == TokenKind::Caret);
	CHECK(tokens.kind(at[8]) == TokenKind::String);
	CHECK(tokens.kind(at[10]) == TokenKind::AmpersandEqual);
}

TEST_CASE("comments, line continuations and invalid characters are trivia") {
	const syntax::LexResult lexed = lex_text("x = 1 # a\r\ny = a && \\\r\n\tb ` c\n");
	const std::vector<TokenIndex> trivia = trivia_tokens(lexed.tokens);
	REQUIRE(trivia.size() == 3);
	CHECK(lexed.tokens.kind(trivia[0]) == TokenKind::Comment);
	CHECK(lexed.tokens.text(trivia[0]) == "# a");
	CHECK(lexed.tokens.kind(trivia[1]) == TokenKind::LineContinuation);
	CHECK(lexed.tokens.kind(trivia[2]) == TokenKind::Invalid);
	CHECK(lexed.diagnostics.size() == 1);
	for (const char *source : { "", "x", "# only\n\n", "\"unterminated\nx = 1\n", "'''a\nb", "x = 0b12 + 12px\n", "func f():\n\tpass\n    pass\n" }) {
		INFO(source);
		check_tokens(source);
	}
	check_tokens(std::string("a\0b\n", 4));
}

// Architecture §2.1: real code.
TEST_CASE("the tokens of the scripts of the syntax inputs and the benchmark keep the invariants of token.h") {
	const std::vector<petrichor::tests::SourceFile> sources = petrichor::tests::real_code_sources();
	CHECK(sources.size() > 20);
	for (const petrichor::tests::SourceFile &source : sources) {
		INFO(source.path);
		check_tokens(source.text);
	}
}

// Spec §2.2.
TEST_CASE("## begins a doc comment and ### a plain one") {
	const syntax::LexResult lexed = lex_text("## a\n### b\n# c\n##\nx = 1 ## d\n#### e\n#\n");
	std::vector<TokenKind> trivia;
	for (const TokenIndex token : trivia_tokens(lexed.tokens)) {
		trivia.push_back(lexed.tokens.kind(token));
	}
	using K = TokenKind;
	CHECK(trivia == std::vector<K>{ K::DocComment, K::Comment, K::Comment, K::DocComment, K::DocComment, K::Comment, K::Comment });
}

// token.h: no token of nonzero width ends with whitespace, which is how a
// token's end is found without storing it.
TEST_CASE("a comment ends before the spaces, tabs and carriage return at the end of its line") {
	const std::string source = "x = 1 # a \t\r\n## b  \n\t#c\t\n# d ";
	const syntax::LexResult lexed = lex_text(source);
	std::vector<std::string> comments;
	for (const TokenIndex token : trivia_tokens(lexed.tokens)) {
		comments.emplace_back(lexed.tokens.text(token));
	}
	CHECK(comments == std::vector<std::string>{ "# a", "## b", "#c", "# d" });
	check_tokens(source);
}

// Spec §2.2: the keywords this language adds are names outside their syntax,
// and so are those GDScript lets name things, which the parser tells by
// their text (old lexer.h:161-167).
TEST_CASE("contextual keywords are identifiers to the lexer") {
	for (const char *word : { "pub", "struct", "interface", "implements", "async", "None", "match", "when", "set", "get", "_", "preload", "void", "Some", "Ok", "Err" }) {
		const syntax::LexResult lexed = lex_text(word);
		CHECK_MESSAGE(lexed.tokens.kind(0) == TokenKind::Identifier, word);
		CHECK_MESSAGE(lexed.tokens.is_word(0, word), word);
	}
	const syntax::LexResult lexed = lex_text("func class_name");
	CHECK(lexed.tokens.kind(0) == TokenKind::Func);
	CHECK(lexed.tokens.kind(1) == TokenKind::ClassName);
	CHECK(!lexed.tokens.is_word(0, "func"));
}

// The recovery the parser asks for with LexHints (old lexer.h:221-229): a
// bracket the text leaves open is taken as closed at the first line break
// followed by a line, not blank or a comment, indented no deeper than the
// bracket's own and not beginning with a closing bracket, and is reported at
// itself (test_diagnostics.cpp:13-24, test_conventions.cpp:92-102).
TEST_CASE("a bracket left open is taken as closed at the next line indented no deeper than its own") {
	petrichor::tests::Tables tables;
	const base::FileId file = tables.file("res://test.pet");
	const auto text = base::SourceText::make("func f():\n\tprint(\"a\",\n\tset_process(true)\n\tx = 1\n");
	const syntax::LexResult first = syntax::lex(file, text, {});
	CHECK(first.diagnostics.empty());
	CHECK(first.recovered.empty());
	CHECK(first.open_at_end == std::vector<uint32_t>{ 16 });
	CHECK(!has_token(first.tokens, TokenKind::Newline, 21));
	syntax::LexHints hints;
	hints.unclosed = first.open_at_end;
	const syntax::LexResult second = syntax::lex(file, text, hints);
	REQUIRE(second.diagnostics.size() == 1);
	CHECK(second.diagnostics[0].message == "\"(\" is never closed.");
	CHECK(second.diagnostics[0].location.span == base::Span{ 16, 17 });
	CHECK(second.diagnostics[0].location.file == file);
	CHECK(second.diagnostics[0].location.text == text->fingerprint());
	CHECK(second.recovered == std::vector<base::Span>{ { 16, 21 } });
	CHECK(second.open_at_end.empty());
	CHECK(has_token(second.tokens, TokenKind::Newline, 21));

	// Lines indented deeper, blank lines and comment lines go on in the
	// bracket, and so does a line that begins with a closing bracket.
	struct Case {
		const char *source;
		uint32_t bracket;
		uint32_t close;
	};
	for (const Case &each : { Case{ "foo(a,\n\t\tb\n\n# c\nx = 1\n", 3, 10 }, Case{ "f(g(a,\n)\nx = 1\n", 1, 8 } }) {
		INFO(each.source);
		syntax::LexHints open;
		open.unclosed = lex_text(each.source).open_at_end;
		CHECK(open.unclosed == std::vector<uint32_t>{ each.bracket });
		const syntax::LexResult lexed = lex_text(each.source, open);
		REQUIRE(lexed.diagnostics.size() == 1);
		CHECK(lexed.diagnostics[0].location.span == base::Span{ each.bracket, each.bracket + 1 });
		CHECK(lexed.recovered == std::vector<base::Span>{ { each.bracket, each.close } });
		CHECK(has_token(lexed.tokens, TokenKind::Newline, each.close));
		CHECK(lexed.open_at_end.empty());
	}
}

// The other half of that recovery (old lexer.h:221-229): at a line break the
// parser names, every open bracket is taken as closed. One the text leaves
// open is reported, with its range ending there; the closing brackets of the
// others, which come later, are trivia and no error.
TEST_CASE("at a reset every open bracket is taken as closed") {
	const std::string source = "f(a,\n\tb\n";
	syntax::LexHints hints;
	hints.unclosed = lex_text(source).open_at_end;
	REQUIRE(hints.unclosed == std::vector<uint32_t>{ 1 });
	const syntax::LexResult unreset = lex_text(source, hints);
	CHECK(unreset.recovered == std::vector<base::Span>{ { 1, 8 } });
	CHECK(unreset.open_at_end == std::vector<uint32_t>{ 1 });
	hints.resets = { 4 };
	const syntax::LexResult reset = lex_text(source, hints);
	REQUIRE(reset.diagnostics.size() == 1);
	CHECK(reset.diagnostics[0].message == "\"(\" is never closed.");
	CHECK(reset.diagnostics[0].location.span == base::Span{ 1, 2 });
	CHECK(reset.recovered == std::vector<base::Span>{ { 1, 4 } });
	CHECK(has_token(reset.tokens, TokenKind::Newline, 4));
	CHECK(reset.open_at_end.empty());

	const std::string closed_later = "a = [(1,\n2)]\nb = (3\n";
	syntax::LexHints later;
	later.unclosed = lex_text(closed_later).open_at_end;
	REQUIRE(later.unclosed == std::vector<uint32_t>{ 17 });
	later.resets = { 8 };
	const syntax::LexResult lexed = lex_text(closed_later, later);
	REQUIRE(lexed.diagnostics.size() == 1);
	CHECK(lexed.diagnostics[0].location.span == base::Span{ 17, 18 });
	CHECK(has_token(lexed.tokens, TokenKind::Newline, 8));
	CHECK(has_token(lexed.tokens, TokenKind::Invalid, 10));
	CHECK(has_token(lexed.tokens, TokenKind::Invalid, 11));
	CHECK(lexed.recovered == std::vector<base::Span>{ { 17, 20 } });
}

// The script editor puts U+FFFF at the caret of a completion request
// (scene/gui/code_edit.cpp:2764-2772; 6b1d992), inside the name being typed.
TEST_CASE("the completion caret U+FFFF is part of the name it is in") {
	const std::string caret = "\xEF\xBF\xBF";
	const syntax::LexResult lexed = lex_text("x = self.na" + caret + "me + " + caret + "\n");
	const syntax::TokenArray &tokens = lexed.tokens;
	const std::vector<TokenIndex> at = syntax_tokens(tokens);
	CHECK(lexed.diagnostics.empty());
	REQUIRE(at.size() == 9);
	CHECK(tokens.kind(at[4]) == TokenKind::Identifier);
	CHECK(tokens.text(at[4]) == "na" + caret + "me");
	CHECK(tokens.kind(at[6]) == TokenKind::Identifier);
	CHECK(tokens.text(at[6]) == caret);
}
