// The new lexer against the old one on real code, to show the port reads every
// script as before (rewrite plan §3: the old compiler is the reference until
// the cutover). Like test_outline_alignment.cpp and test_tree_memory.cpp, it
// includes the old compiler's headers, and goes when B9 deletes the old code.
// Not to share a translation unit with the old compiler/navigation.h, whose
// function outline() clashes with the new namespace.

#include "base/support.h"
#include "compiler/lexer.h"
#include "compiler/syntax/lexer.h"
#include "doctest.h"

#include <cstdio>
#include <memory>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace {

namespace compiler = petrichor::compiler;
namespace base = petrichor::compiler::base;
namespace syntax = petrichor::compiler::syntax;

#define PETRICHOR_ALIGNMENT_IDENTIFIER(m_name, m_text) #m_name,

// Kinds by their names in the two token lists, which are the same but for the
// new DocComment.
const char *kind_name(compiler::TokenKind p_kind) {
	static const char *const names[] = { PETRICHOR_TOKENS(PETRICHOR_ALIGNMENT_IDENTIFIER, PETRICHOR_ALIGNMENT_IDENTIFIER, PETRICHOR_ALIGNMENT_IDENTIFIER) };
	return names[int(p_kind)];
}

const char *kind_name(syntax::TokenKind p_kind) {
	static const char *const names[] = { PETRICHOR_SYNTAX_TOKENS(PETRICHOR_ALIGNMENT_IDENTIFIER, PETRICHOR_ALIGNMENT_IDENTIFIER, PETRICHOR_ALIGNMENT_IDENTIFIER) };
	return names[size_t(p_kind)];
}

bool is_gap(char p_byte) {
	return p_byte == ' ' || p_byte == '\t' || p_byte == '\r' || p_byte == '\n';
}

std::string printable(std::string_view p_text) {
	std::string result;
	for (const char c : p_text) {
		const unsigned char byte = static_cast<unsigned char>(c);
		if (byte < 0x20 || byte == 0x7F || c == '\\' || c == '"') {
			char escaped[8];
			std::snprintf(escaped, sizeof(escaped), "\\x%02X", byte);
			result += escaped;
		} else {
			result += c;
		}
	}
	return result;
}

std::string float_text(double p_value) {
	char text[32];
	std::snprintf(text, sizeof(text), "%.17g", p_value);
	return text;
}

std::string range(uint32_t p_begin, uint32_t p_end) {
	return std::to_string(p_begin) + "-" + std::to_string(p_end);
}

// One thing the lexers give, at an offset, as text: equal texts are equal
// results.
struct Record {
	uint32_t offset = 0;
	std::string text;
};

// Where the two lexers differ on purpose, the old result is brought to the
// new rule before comparing:
// - A token of nonzero width ends before the spaces, tabs, carriage returns
//   and line breaks after it (token.h), so a comment no longer takes the
//   spaces, tabs and lone carriage returns at the end of its line, nor a
//   string left open the whitespace at the end of the text. The old end is
//   stepped back over them.
// - `##` but not `###` begins a DocComment (spec §2.2), which the old lexer
//   made a Comment. A DocComment is compared as a Comment.
// The text of And and Or written `&&` and `||`, which the old lexer left
// empty, is not compared: keywords are compared by kind.
uint32_t trimmed_end(std::string_view p_text, uint32_t p_begin, uint32_t p_end) {
	while (p_end > p_begin && is_gap(p_text[p_end - 1])) {
		p_end--;
	}
	return p_end;
}

Record old_token(const compiler::SourceFile &p_file, const compiler::Token &p_token) {
	std::string text = std::string(kind_name(p_token.kind)) + " " + range(p_token.offset, trimmed_end(p_file.text, p_token.offset, p_token.end()));
	switch (p_token.kind) {
		case compiler::TokenKind::Identifier:
			text += " " + printable(p_token.text);
			break;
		case compiler::TokenKind::Int:
			text += " " + std::to_string(p_token.int_value) + (p_token.int_overflows ? " 2^63" : "");
			break;
		case compiler::TokenKind::Float:
			text += " " + float_text(p_token.float_value);
			break;
		case compiler::TokenKind::String:
		case compiler::TokenKind::StringName:
		case compiler::TokenKind::NodePath:
			text += " \"" + printable(p_token.text) + "\"";
			break;
		default:
			break;
	}
	return { p_token.offset, std::move(text) };
}

Record new_token(const syntax::TokenArray &p_tokens, syntax::TokenIndex p_token) {
	const syntax::TokenKind kind = p_tokens.kind(p_token);
	std::string text = std::string(kind == syntax::TokenKind::DocComment ? "Comment" : kind_name(kind)) + " " + range(p_tokens.offset(p_token), p_tokens.end(p_token));
	switch (kind) {
		case syntax::TokenKind::Identifier:
			text += " " + printable(p_tokens.text(p_token));
			break;
		case syntax::TokenKind::Int: {
			const syntax::IntLiteral value = syntax::int_value(p_tokens, p_token);
			text += " " + std::to_string(value.value) + (value.is_two_to_63 ? " 2^63" : "");
			break;
		}
		case syntax::TokenKind::Float:
			text += " " + float_text(syntax::float_value(p_tokens, p_token));
			break;
		case syntax::TokenKind::String:
		case syntax::TokenKind::StringName:
		case syntax::TokenKind::NodePath:
			text += " \"" + printable(syntax::string_value(p_tokens, p_token)) + "\"";
			break;
		default:
			break;
	}
	return { p_tokens.offset(p_token), std::move(text) };
}

// Each lexer's results, as records.
struct Lexed {
	std::vector<Record> tokens; // what the parser reads
	std::vector<Record> trivia;
	std::vector<Record> diagnostics; // "line:column: message", with the byte range
	std::vector<Record> recovered;
	std::vector<Record> open;
	std::vector<uint32_t> open_offsets;
};

Record diagnostic(uint32_t p_line, uint32_t p_column, uint32_t p_begin, uint32_t p_end, const std::string &p_message) {
	return { p_begin, std::to_string(p_line) + ":" + std::to_string(p_column) + ": " + p_message + " (bytes " + range(p_begin, p_end) + ")" };
}

Lexed lex_old(const std::string &p_text, const std::vector<uint32_t> &p_unclosed) {
	compiler::SourceFile file;
	file.text = p_text;
	std::vector<compiler::Diagnostic> errors;
	std::vector<std::pair<uint32_t, uint32_t>> recovered;
	Lexed result;
	result.open_offsets = compiler::lex(file, {}, p_unclosed, errors, &recovered);
	for (const compiler::Token &token : file.tokens) {
		result.tokens.push_back(old_token(file, token));
	}
	for (const compiler::Token &token : file.trivia) {
		result.trivia.push_back(old_token(file, token));
	}
	for (const compiler::Diagnostic &error : errors) {
		const compiler::SourcePosition at = file.position(error.begin);
		result.diagnostics.push_back(diagnostic(uint32_t(at.line), uint32_t(at.column), error.begin, error.end, error.message));
	}
	for (const auto &[begin, end] : recovered) {
		result.recovered.push_back({ begin, range(begin, end) });
	}
	for (const uint32_t offset : result.open_offsets) {
		result.open.push_back({ offset, std::to_string(offset) });
	}
	return result;
}

Lexed lex_new(const std::shared_ptr<const base::SourceText> &p_text, const std::vector<uint32_t> &p_unclosed) {
	syntax::LexHints hints;
	hints.unclosed = p_unclosed;
	const syntax::LexResult lexed = syntax::lex(base::FileId(), p_text, hints);
	const base::LineTable lines(p_text->text());
	Lexed result;
	result.open_offsets = lexed.open_at_end;
	for (syntax::TokenIndex i = 0; i < lexed.tokens.size(); i++) {
		(syntax::is_trivia(lexed.tokens.kind(i)) ? result.trivia : result.tokens).push_back(new_token(lexed.tokens, i));
	}
	for (const base::Diagnostic &error : lexed.diagnostics) {
		const base::Span span = error.location.span;
		const base::SourcePosition at = lines.position(p_text->text(), span.begin);
		result.diagnostics.push_back(diagnostic(at.line, at.column, span.begin, span.end, error.message));
	}
	for (const base::Span &span : lexed.recovered) {
		result.recovered.push_back({ span.begin, range(span.begin, span.end) });
	}
	for (const uint32_t offset : lexed.open_at_end) {
		result.open.push_back({ offset, std::to_string(offset) });
	}
	return result;
}

// Every difference, one per line. The records are in order of offset; where
// one side has a record at an offset the other lacks, it is reported alone
// and the comparison goes on at the next, so that one missing token does not
// make every later one differ.
void compare(const char *p_what, const std::vector<Record> &p_old, const std::vector<Record> &p_new, std::string &r_differences) {
	size_t i = 0;
	size_t j = 0;
	while (i < p_old.size() || j < p_new.size()) {
		if (j == p_new.size() || (i < p_old.size() && p_old[i].offset < p_new[j].offset)) {
			r_differences += std::string(p_what) + " only in the old lexer: " + p_old[i++].text + "\n";
		} else if (i == p_old.size() || p_new[j].offset < p_old[i].offset) {
			r_differences += std::string(p_what) + " only in the new lexer: " + p_new[j++].text + "\n";
		} else {
			if (p_old[i].text != p_new[j].text) {
				r_differences += std::string(p_what) + ": old " + p_old[i].text + ", new " + p_new[j].text + "\n";
			}
			i++;
			j++;
		}
	}
}

void compare(const char *p_pass, const Lexed &p_old, const Lexed &p_new, std::string &r_differences) {
	const std::string pass = p_pass;
	compare((pass + "token").c_str(), p_old.tokens, p_new.tokens, r_differences);
	compare((pass + "trivia").c_str(), p_old.trivia, p_new.trivia, r_differences);
	compare((pass + "diagnostic").c_str(), p_old.diagnostics, p_new.diagnostics, r_differences);
	compare((pass + "recovered range").c_str(), p_old.recovered, p_new.recovered, r_differences);
	compare((pass + "bracket open at the end").c_str(), p_old.open, p_new.open, r_differences);
}

// The lexing the parser does first and, where brackets are left open, the one
// it does next with them as hints (old parser.cpp:2376-2386), each lexer with
// the brackets it left open itself.
std::string differences(const std::string &p_text) {
	const std::shared_ptr<const base::SourceText> text = base::SourceText::make(p_text);
	const Lexed old_first = lex_old(p_text, {});
	const Lexed new_first = lex_new(text, {});
	std::string result;
	compare("", old_first, new_first, result);
	if (!old_first.open_offsets.empty() || !new_first.open_offsets.empty()) {
		compare("with hints, ", lex_old(p_text, old_first.open_offsets), lex_new(text, new_first.open_offsets), result);
	}
	return result;
}

} // namespace

TEST_CASE("the new lexer reads the engine tests' scripts, and the corpus when given, as the old one does") {
	std::vector<petrichor::tests::SourceFile> sources = petrichor::tests::engine_test_sources();
	CHECK(sources.size() > 20);
	for (petrichor::tests::SourceFile &source : petrichor::tests::corpus_sources()) {
		sources.push_back(std::move(source));
	}
	for (const petrichor::tests::SourceFile &source : sources) {
		const std::string found = differences(source.text);
		CHECK_MESSAGE(found.empty(), source.path, " lexes differently:\n", found);
	}
}
