// Driving the parser over a file: the lexings that recover brackets left
// open, and which of the diagnostics are shown (old parser.cpp:2354-2437).

#include "compiler/syntax/parser.h"

#include "compiler/syntax/parser_internal.h"

#include <algorithm>

namespace petrichor::compiler::syntax {

namespace {

size_t string_heap_bytes(const std::string &p_string) {
	// The buffer of a short string is inside the string.
	const uintptr_t self = reinterpret_cast<uintptr_t>(&p_string);
	const uintptr_t data = reinterpret_cast<uintptr_t>(p_string.data());
	return data - self < sizeof(p_string) ? 0 : p_string.capacity() + 1;
}

// Whether the error comes right after a string that spans lines, as one that
// lacks its closing quote goes on through the code after it; it then names
// the line the string starts on (spec §2.2).
bool after_lines_of_string(const TokenArray &p_tokens, const base::LineTable &p_lines, base::Diagnostic &r_error) {
	const uint32_t begin = r_error.location.span.begin;
	uint32_t low = 0;
	uint32_t high = p_tokens.size();
	while (low < high) {
		const uint32_t middle = low + (high - low) / 2;
		if (p_tokens.offset(middle) < begin) {
			low = middle + 1;
		} else {
			high = middle;
		}
	}
	const TokenIndex string = p_tokens.previous_syntax(low);
	if (string == NO_TOKEN) {
		return false;
	}
	const TokenKind kind = p_tokens.kind(string);
	const bool literal = kind == TokenKind::String || kind == TokenKind::StringName || kind == TokenKind::NodePath;
	if (!literal || p_tokens.end(string) > begin || !spans_lines(p_tokens, string)) {
		return false;
	}
	r_error.message += " The string before it starts on line " + std::to_string(p_lines.line_of(p_tokens.offset(string)) + 1) + ".";
	return true;
}

void sort_by_offset(std::vector<base::Diagnostic> &r_diagnostics) {
	std::stable_sort(r_diagnostics.begin(), r_diagnostics.end(), [](const base::Diagnostic &p_a, const base::Diagnostic &p_b) {
		return p_a.location.span.begin < p_b.location.span.begin;
	});
}

// The parse's product. Its diagnostics pass through a sink, which vouches
// for the errors among them (ParsedFile::error).
ParsedFile made(base::FileId p_file, TokenArray p_tokens, base::LineTable p_lines, SyntaxTree p_tree, std::vector<base::Diagnostic> p_diagnostics) {
	base::DiagnosticSink sink;
	for (base::Diagnostic &diagnostic : p_diagnostics) {
		sink.report(std::move(diagnostic));
	}
	const std::optional<base::ErrorReported> error = sink.reported();
	return ParsedFile{ p_file, std::move(p_tokens), std::move(p_lines), std::move(p_tree), sink.take(), error };
}

} // namespace

size_t ParsedFile::heap_bytes() const {
	size_t bytes = tokens.heap_bytes() + lines.heap_bytes() + tree.heap_bytes() + diagnostics.capacity() * sizeof(base::Diagnostic);
	for (const base::Diagnostic &diagnostic : diagnostics) {
		bytes += string_heap_bytes(diagnostic.message) + string_heap_bytes(diagnostic.warning) + diagnostic.related.capacity() * sizeof(base::Related);
		for (const base::Related &related : diagnostic.related) {
			bytes += string_heap_bytes(related.message);
		}
	}
	return bytes;
}

std::shared_ptr<const ParsedFile> parse(base::FileId p_file, std::shared_ptr<const base::SourceText> p_text) {
	// Brackets the text leaves open are taken as closed where the lexer finds
	// the code goes on without them, and, where the parser finds that joining
	// lines inside them swallowed a statement, at the line break it names;
	// each run of the parser names a new one or ends.
	LexHints hints;
	LexResult lexed = lex(p_file, p_text, hints);
	if (!lexed.open_at_end.empty()) {
		hints.unclosed = lexed.open_at_end;
		lexed = lex(p_file, p_text, hints);
	}
	while (true) {
		Parser parser(p_file, lexed, hints);
		if (!parser.run_file()) {
			hints.resets.insert(std::upper_bound(hints.resets.begin(), hints.resets.end(), parser.reset()), parser.reset());
			lexed = lex(p_file, p_text, hints);
			continue;
		}
		base::LineTable lines(p_text->text());
		// One error for one cause: what the parser finds wrong inside a
		// bracket that is never closed, or on a line with an error of the
		// lexer, follows from that error. Right after a string that spans
		// lines, it follows from the string, as an unterminated one after it
		// on the line does.
		std::vector<base::Diagnostic> diagnostics = std::move(lexed.diagnostics);
		std::vector<uint32_t> lexed_lines;
		for (base::Diagnostic &error : diagnostics) {
			lexed_lines.push_back(lines.line_of(error.location.span.begin));
			after_lines_of_string(lexed.tokens, lines, error);
		}
		for (base::Diagnostic &error : parser.take_diagnostics()) {
			const uint32_t begin = error.location.span.begin;
			const bool inside = std::any_of(lexed.recovered.begin(), lexed.recovered.end(), [&](const base::Span &p_range) {
				return begin >= p_range.begin && begin <= p_range.end;
			});
			const bool after_string = after_lines_of_string(lexed.tokens, lines, error);
			if (!inside && (after_string || std::find(lexed_lines.begin(), lexed_lines.end(), lines.line_of(begin)) == lexed_lines.end())) {
				diagnostics.push_back(std::move(error));
			}
		}
		// In the order of the old compile(), which sorted by offset what parse()
		// gave, the lexer's first (compiler.cpp:33-37).
		sort_by_offset(diagnostics);
		SyntaxTree tree = parser.take_tree();
		return std::make_shared<const ParsedFile>(made(p_file, std::move(lexed.tokens), std::move(lines), std::move(tree), std::move(diagnostics)));
	}
}

std::shared_ptr<const ParsedFile> parse_expression(base::FileId p_file, std::shared_ptr<const base::SourceText> p_text) {
	// No recovery of brackets and no filtering: any error makes the text no
	// expression (old parser.cpp:2431-2437).
	LexResult lexed = lex(p_file, p_text, {});
	Parser parser(p_file, lexed);
	parser.run_expression();
	std::vector<base::Diagnostic> diagnostics = std::move(lexed.diagnostics);
	for (base::Diagnostic &error : parser.take_diagnostics()) {
		diagnostics.push_back(std::move(error));
	}
	sort_by_offset(diagnostics);
	SyntaxTree tree = parser.take_tree();
	return std::make_shared<const ParsedFile>(made(p_file, std::move(lexed.tokens), base::LineTable(p_text->text()), std::move(tree), std::move(diagnostics)));
}

} // namespace petrichor::compiler::syntax
