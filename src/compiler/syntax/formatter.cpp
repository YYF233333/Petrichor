#include "compiler/syntax/formatter.h"

#include "compiler/syntax/lexer.h"

#include <algorithm>
#include <climits>
#include <cstddef>
#include <string_view>
#include <utility>

namespace petrichor::compiler::syntax {

namespace {

bool is_unary(TokenKind p_kind) {
	return p_kind == TokenKind::Minus || p_kind == TokenKind::Plus || p_kind == TokenKind::Bang || p_kind == TokenKind::Tilde || p_kind == TokenKind::Percent;
}

bool is_comment(TokenKind p_kind) {
	return p_kind == TokenKind::Comment || p_kind == TokenKind::DocComment;
}

int bracket_delta(TokenKind p_kind) {
	return int(is_opening(p_kind)) - int(is_closing(p_kind));
}

// A token's text as the formatter writes and compares it. A comment runs to
// its line's "\n" or "\r\n", less trailing spaces and tabs, as the old lexer
// ended comments (lexer.cpp:451-457) and the old formatter trimmed them
// (formatter.cpp:22-27, 429-432). So a carriage return other than that of
// "\r\n" stays in it, though the comment token ends before it.
std::string_view written(const TokenArray &p_tokens, TokenIndex p_token) {
	if (!is_comment(p_tokens.kind(p_token))) {
		return p_tokens.text(p_token);
	}
	const std::string_view text = p_tokens.source().text();
	const size_t begin = p_tokens.offset(p_token);
	size_t end = text.find('\n', begin);
	if (end == std::string_view::npos) {
		end = text.size();
	} else if (text[end - 1] == '\r') {
		end--;
	}
	while (end > begin && (text[end - 1] == ' ' || text[end - 1] == '\t')) {
		end--;
	}
	return text.substr(begin, end - begin);
}

enum class LineKind {
	Statement,
	Continuation, // Inside brackets, or after `\`.
	Comment,
};

struct Line {
	size_t first = 0; // Items.
	size_t last = 0;
	int width = 0; // The original indentation, in characters.
	// Its own line break and those of the blank lines after it, originally;
	// none at the end of the file.
	std::vector<const char *> breaks;
	LineKind kind = LineKind::Statement;
	int indent = 0;
	int level = 0; // The indentation of its block, which a comment line may exceed.
	bool in_brackets = false; // A comment line.
	bool annotations = false; // A statement of annotations alone.
};

// A block: the original indentation of its lines and the formatted one.
struct Level {
	int width;
	int indent;
	bool members; // A class's body, whose functions and classes are spaced.
};

// The block of a lambda inside brackets.
struct LambdaBlock {
	size_t brackets; // Open at its header.
	size_t levels; // Outside it.
	int statement; // The indentation of the statement around it.
};

class Formatter {
	const ParsedFile &file;
	const TokenArray &tokens;
	const std::string_view text;
	std::vector<TokenIndex> items; // The tokens other than layout, trivia among them.
	std::vector<Line> lines;
	// By token index.
	std::vector<int> token_line; // Of each item.
	std::vector<bool> prefix; // A unary operator.
	std::vector<bool> joined; // Joined to the token before in a node path.
	// Ends an operand: ends_operand(), but not a word that is a keyword where it
	// stands: `match`, `when` and `implements`.
	std::vector<bool> operand;
	std::vector<bool> keyword; // Such a word.
	std::vector<bool> brace; // The `{` of an enum on a line of its own.
	std::vector<std::pair<size_t, int>> defs; // Lines of functions and types, with the blank lines around them.

	// The walk over the syntax tokens, which indents each line from those
	// before it.
	TokenIndex next = 0;
	std::vector<int> brackets; // The indentation of each open bracket's line.
	std::vector<LambdaBlock> lambdas;
	std::vector<Level> levels = { { 0, 0, true } };
	bool statement_start = true;
	int statement_indent = 0;
	int last_indent = 0; // Of the last line of code.
	bool header_class = false; // The last statement begins a class.
	size_t current = 0; // The line being laid out.
	uint32_t line_start = 0;
	int closed_statement = INT_MAX; // A lambda's block ended at the start of the line, by its indentation.
	std::vector<size_t> comments; // Comment lines before the next line of code.
	std::vector<Level> comment_levels; // The blocks open at them.
	int comment_bracket = -1; // The indentation of the innermost bracket's line open at them.
	int unit = 4; // The original width of a level.

	TokenKind kind(TokenIndex p_token) const { return tokens.kind(p_token); }
	TokenIndex step(TokenIndex p_token) const { return tokens.next_syntax(p_token); }

	// The width of the spaces and tabs before `p_offset`, a tab as wide as 4
	// spaces, so that a file without a block indents its comments by tabs.
	int width_before(uint32_t p_offset) const {
		int width = 0;
		for (uint32_t k = p_offset; k > 0 && (text[k - 1] == ' ' || text[k - 1] == '\t'); k--) {
			width += text[k - 1] == '\t' ? 4 : 1;
		}
		return width;
	}

	std::vector<const char *> breaks_between(uint32_t p_begin, uint32_t p_end) const {
		std::vector<const char *> breaks;
		for (uint32_t k = p_begin; k < p_end; k++) {
			if (text[k] == '\n') {
				breaks.push_back(k > 0 && text[k - 1] == '\r' ? "\r\n" : "\n");
			}
		}
		return breaks;
	}

	void collect() {
		for (TokenIndex t = 0; t < tokens.size(); t++) {
			if (!is_layout(kind(t))) {
				items.push_back(t);
			}
		}
		token_line.assign(tokens.size(), -1);
		for (size_t i = 0; i < items.size(); i++) {
			const uint32_t begin = tokens.offset(items[i]);
			std::vector<const char *> breaks = i > 0 ? breaks_between(tokens.end(items[i - 1]), begin) : std::vector<const char *>();
			if (i == 0 || !breaks.empty()) {
				if (i > 0) {
					lines.back().breaks = std::move(breaks);
				}
				Line line;
				line.first = i;
				line.width = width_before(begin);
				if (is_comment(kind(items[i]))) {
					line.kind = LineKind::Comment;
				}
				lines.push_back(line);
			}
			lines.back().last = i;
			token_line[items[i]] = int(lines.size() - 1);
		}
		if (!lines.empty()) {
			lines.back().breaks = breaks_between(tokens.end(items.back()), uint32_t(text.size()));
		}
		// From the first block, or 4 spaces, the editor's default.
		for (TokenIndex t = 0; t < tokens.size(); t++) {
			if (kind(t) == TokenKind::Indent) {
				unit = width_before(tokens.offset(t));
				break;
			}
		}
	}

	void read_keywords() {
		keyword.assign(tokens.size(), false);
		brace.assign(tokens.size(), false);
		const SyntaxTree &tree = file.tree;
		for (NodeIndex node = 0; node < tree.size(); node++) {
			switch (tree.kind(node)) {
				case NodeKind::MatchStmt:
				case NodeKind::ImplementsClause:
					keyword[tree.begin_token(node)] = true;
					break;
				case NodeKind::MatchBranch:
					if (tree.has(node, slot::MatchBranch::Guard)) {
						keyword[tokens.previous_syntax(tree.begin_token(tree.slot(node, slot::MatchBranch::Guard)))] = true;
					}
					break;
				case NodeKind::EnumDecl: {
					const TokenIndex open = tree.begin_token(tree.slot(node, slot::Enum::Values));
					brace[open] = kind(tokens.previous_syntax(open)) == TokenKind::Newline;
					break;
				}
				default:
					break;
			}
		}
	}

	void read_operators() {
		prefix.assign(tokens.size(), false);
		joined.assign(tokens.size(), false);
		operand.assign(tokens.size(), false);
		TokenIndex previous = NO_TOKEN;
		for (TokenIndex t = 0; t < tokens.size(); t++) {
			const TokenKind token = kind(t);
			if (token == TokenKind::Newline) {
				previous = NO_TOKEN;
			}
			if (is_layout(token) || is_trivia(token)) {
				continue;
			}
			operand[t] = ends_operand(token) && !keyword[t];
			const bool after_operand = previous != NO_TOKEN && (operand[previous] || joined[previous]);
			prefix[t] = is_unary(token) && !after_operand;
			// A keyword after "." names a member, as in `o.or(x)`.
			joined[t] = joined[t] || (previous != NO_TOKEN && kind(previous) == TokenKind::Period && is_name_like(token));
			if (!joined[t] && (token == TokenKind::Dollar || (token == TokenKind::Percent && prefix[t]))) {
				bool complete = false;
				const TokenIndex last = node_path_last(tokens, t, complete);
				std::fill(joined.begin() + t + 1, joined.begin() + last + 1, true);
			}
			previous = t;
		}
	}

	void take(TokenIndex p_token) {
		switch (kind(p_token)) {
			// Only the line being laid out begins with one.
			case TokenKind::Indent:
				if (in_brackets()) {
					lambdas.push_back({ brackets.size(), levels.size(), statement_indent });
					levels.push_back({ lines[current].width, last_indent + 1, false });
				} else {
					levels.push_back({ lines[current].width, levels.back().indent + 1, header_class });
				}
				break;
			case TokenKind::Dedent:
				levels.pop_back();
				if (!lambdas.empty() && levels.size() == lambdas.back().levels) {
					statement_indent = lambdas.back().statement;
					const TokenKind first = kind(items[lines[current].first]);
					if (tokens.offset(p_token) == line_start && !is_closing(first) && first != TokenKind::Comma) {
						// The line must stay no deeper than the statement, or the
						// block would take it.
						closed_statement = std::min(closed_statement, statement_indent);
					}
					lambdas.pop_back();
				}
				break;
			case TokenKind::Newline:
				statement_start = true;
				break;
			case TokenKind::EndOfFile:
				break;
			default:
				statement_start = false;
				if (is_opening(kind(p_token))) {
					brackets.push_back(lines[token_line[p_token]].indent);
				} else if (is_closing(kind(p_token)) && !brackets.empty()) {
					brackets.pop_back();
				}
				break;
		}
	}

	// Takes the syntax tokens before `p_offset`, and the layout tokens at it
	// when `p_layout`: those of the line that begins there.
	void advance(uint32_t p_offset, bool p_layout) {
		for (; next < tokens.size(); next++) {
			if (is_trivia(kind(next))) {
				continue;
			}
			const uint32_t offset = tokens.offset(next);
			if (offset > p_offset || (offset == p_offset && !(p_layout && is_layout(kind(next))))) {
				break;
			}
			take(next);
		}
	}

	bool in_brackets() const {
		return brackets.size() > (lambdas.empty() ? 0 : lambdas.back().brackets);
	}

	// What a statement begins: functions and types are spaced, a class's body
	// has members, annotations alone attach to what follows.
	void read_statement(size_t p_line) {
		Line &line = lines[p_line];
		TokenIndex t = items[line.first];
		const TokenIndex first = t;
		while (kind(t) == TokenKind::At) {
			t = step(step(t));
			if (kind(t) == TokenKind::ParenOpen) {
				for (int depth = 0;; t = step(t)) {
					depth += bracket_delta(kind(t));
					if (depth == 0) {
						t = step(t);
						break;
					}
				}
			}
		}
		line.annotations = t > first && (kind(t) == TokenKind::Newline || kind(t) == TokenKind::EndOfFile);
		while (tokens.is_word(t, "pub") || kind(t) == TokenKind::Static || tokens.is_word(t, "async")) {
			t = step(t);
		}
		header_class = kind(t) == TokenKind::Class || tokens.is_word(t, "struct") || tokens.is_word(t, "interface");
		bool spaced = header_class || kind(t) == TokenKind::Enum;
		if (kind(t) == TokenKind::Func) {
			// A method without a body has no colon outside its brackets.
			int depth = 0;
			for (TokenIndex u = step(t); kind(u) != TokenKind::Newline && kind(u) != TokenKind::EndOfFile; u = step(u)) {
				depth += bracket_delta(kind(u));
				if (depth == 0 && kind(u) == TokenKind::Colon) {
					spaced = true;
					break;
				}
			}
		}
		if (spaced && levels.size() == 1) {
			defs.push_back({ p_line, 2 });
		} else if (spaced && levels.back().members) {
			defs.push_back({ p_line, 1 });
		}
	}

	// Comment lines are indented as their block, keeping the levels they have
	// beyond it, as code the editor comments out does. Before the first line
	// of a block they are in it; where several blocks end, each belongs to the
	// one its original column falls in, but to none shallower than the next
	// comment's (spec §13.2).
	void place_comments(const Line *p_next) {
		if (comments.empty()) {
			return;
		}
		const auto place = [&](size_t p_line, const Level &p_level, int p_deepest) {
			Line &line = lines[p_line];
			line.level = p_level.indent;
			line.indent = std::min(p_level.indent + (line.width > p_level.width ? (line.width - p_level.width) / unit : 0), p_deepest);
		};
		const Level own = p_next ? Level{ p_next->width, p_next->indent, false } : Level{ 0, 0, false };
		if (p_next && levels.size() > comment_levels.size()) {
			for (size_t line : comments) {
				place(line, own, INT_MAX);
			}
		} else if (comment_bracket >= 0) {
			// Continuation lines keep no original indentation to go by.
			for (size_t line : comments) {
				lines[line].indent = lines[line].level = comment_bracket + 1;
			}
		} else {
			std::vector<Level> candidates = { own };
			candidates.insert(candidates.end(), comment_levels.begin() + std::ptrdiff_t(levels.size()), comment_levels.end());
			std::vector<size_t> chosen(comments.size(), 0);
			for (size_t i = comments.size(); i-- > 0;) {
				for (size_t c = 1; c < candidates.size(); c++) {
					if (candidates[c].width <= lines[comments[i]].width) {
						chosen[i] = c;
					}
				}
				if (i + 1 < comments.size()) {
					chosen[i] = std::max(chosen[i], chosen[i + 1]);
				}
				// Less deep than the next block, which would take it the next time.
				const size_t deeper = chosen[i] + 1;
				place(comments[i], candidates[chosen[i]], deeper < candidates.size() ? candidates[deeper].indent - 1 : INT_MAX);
			}
		}
		comments.clear();
	}

	void indent_lines() {
		for (size_t l = 0; l < lines.size(); l++) {
			Line &line = lines[l];
			current = l;
			line_start = tokens.offset(items[line.first]);
			if (line.kind == LineKind::Comment) {
				// No token comes between comment lines.
				if (comments.empty()) {
					advance(line_start, false);
					comment_levels = levels;
					comment_bracket = in_brackets() ? brackets.back() : -1;
				}
				line.in_brackets = comment_bracket >= 0;
				comments.push_back(l);
				continue;
			}
			closed_statement = INT_MAX;
			advance(line_start, true);
			if (in_brackets()) {
				line.kind = LineKind::Continuation;
				const int indent = brackets.back() + (is_closing(kind(items[line.first])) ? 0 : 1);
				line.indent = std::min(indent, closed_statement);
			} else if (statement_start && brace[items[line.first]]) {
				line.kind = LineKind::Continuation;
				line.indent = statement_indent;
			} else if (statement_start) {
				line.indent = levels.back().indent;
				statement_indent = line.indent;
				if (!is_trivia(kind(items[line.first]))) { // Not a line of only `\`, before the statement's first token.
					read_statement(l);
				}
			} else {
				line.kind = LineKind::Continuation;
				line.indent = statement_indent + 1;
			}
			line.level = line.indent;
			last_indent = line.indent;
			place_comments(&line);
		}
		advance(UINT32_MAX, true);
		place_comments(nullptr);
	}

	static bool attached(const Line &p_line, int p_level) {
		return p_line.level == p_level && ((p_line.kind == LineKind::Comment && !p_line.in_brackets) || (p_line.kind == LineKind::Statement && p_line.annotations));
	}

	static bool ends_block(const Line &p_line, int p_level) {
		return p_line.level <= p_level && (p_line.kind == LineKind::Statement || (p_line.kind == LineKind::Comment && !p_line.in_brackets));
	}

	int blanks_before(size_t p_line) const { return int(lines[p_line - 1].breaks.size()) - 1; }

	// The blank lines before each line.
	std::vector<int> space_lines() const {
		std::vector<int> required(lines.size(), -1);
		for (const auto &[at, blanks] : defs) {
			const int indent = lines[at].indent;
			size_t start = at;
			while (start > 0 && blanks_before(start) == 0 && attached(lines[start - 1], indent)) {
				start--;
			}
			// Not after the header of its block.
			if (start > 0 && lines[start - 1].level >= indent) {
				required[start] = std::max(required[start], blanks);
			}
			size_t end = at + 1;
			while (end < lines.size() && !ends_block(lines[end], indent)) {
				end++;
			}
			if (end < lines.size() && lines[end].level == indent) {
				required[end] = std::max(required[end], blanks);
			}
		}
		std::vector<int> result(lines.size(), 0);
		for (size_t l = 1; l < lines.size(); l++) {
			result[l] = required[l] >= 0 ? required[l] : std::min(blanks_before(l), 1);
		}
		return result;
	}

	int space(size_t p_item) const {
		const TokenIndex a = items[p_item - 1];
		const TokenIndex b = items[p_item];
		const TokenKind left = kind(a);
		const TokenKind right = kind(b);
		if (is_trivia(right)) {
			return is_comment(right) ? 2 : 1;
		}
		if (is_trivia(left)) {
			return 1;
		}
		// `1.x` and `1.5.x` would be read as numbers, `1e3.x` is not.
		if (right == TokenKind::Period && (left == TokenKind::Int || (left == TokenKind::Float && tokens.text(a).find('.') != std::string_view::npos))) {
			return 1;
		}
		if (is_opening(left) || is_closing(right) || right == TokenKind::Comma || right == TokenKind::Semicolon || left == TokenKind::Period || right == TokenKind::Period || left == TokenKind::Ellipsis || right == TokenKind::Question || left == TokenKind::At || left == TokenKind::Dollar || joined[b] || prefix[a]) {
			return 0;
		}
		if (right == TokenKind::Colon) {
			// `x := 1` infers a type.
			return kind(step(b)) == TokenKind::Equal ? 1 : 0;
		}
		if (left == TokenKind::Colon && right == TokenKind::Equal) {
			return 0;
		}
		if ((right == TokenKind::ParenOpen || right == TokenKind::BracketOpen) && (operand[a] || joined[a] || left == TokenKind::Func || left == TokenKind::Assert)) {
			return 0;
		}
		return 1;
	}

public:
	explicit Formatter(const ParsedFile &p_file) :
			file(p_file), tokens(p_file.tokens), text(p_file.text().text()) {}

	std::string run() {
		collect();
		read_keywords();
		read_operators();
		indent_lines();
		const std::vector<int> blanks = space_lines();
		// A line break that is kept stays as it was; one that is added is as the
		// last kept before it.
		const char *newline = "\n";
		std::string result;
		const auto end_line = [&](size_t p_line, int p_breaks) {
			for (size_t k = 0; k < size_t(p_breaks); k++) {
				newline = k < lines[p_line].breaks.size() ? lines[p_line].breaks[k] : newline;
				result += newline;
			}
		};
		for (size_t l = 0; l < lines.size(); l++) {
			const Line &line = lines[l];
			if (l > 0) {
				end_line(l - 1, blanks[l] + 1);
			}
			result.append(size_t(line.indent), '\t');
			for (size_t i = line.first; i <= line.last; i++) {
				if (i > line.first) {
					result.append(size_t(space(i)), ' ');
				}
				result += written(tokens, items[i]);
			}
		}
		if (!lines.empty()) {
			end_line(lines.size() - 1, 1);
		}
		return result;
	}

	// Whether the text lexes to the same tokens, with the same comments.
	bool same_code(const std::string &p_text, std::string &r_error) const {
		uint32_t differs = UINT32_MAX;
		const std::shared_ptr<const base::SourceText> source = base::SourceText::make(p_text);
		if (source) {
			const LexResult other = lex(file.file, source, LexHints());
			// Syntax tokens and trivia compare apart, as the old lexer kept them.
			const auto split = [](const TokenArray &p_tokens, std::vector<TokenIndex> &r_syntax, std::vector<TokenIndex> &r_trivia) {
				for (TokenIndex t = 0; t < p_tokens.size(); t++) {
					(is_trivia(p_tokens.kind(t)) ? r_trivia : r_syntax).push_back(t);
				}
			};
			std::vector<TokenIndex> syntax, trivia, other_syntax, other_trivia;
			split(tokens, syntax, trivia);
			split(other.tokens, other_syntax, other_trivia);
			const auto compare = [&](const std::vector<TokenIndex> &p_mine, const std::vector<TokenIndex> &p_theirs) {
				for (size_t i = 0; i < p_mine.size() && differs == UINT32_MAX; i++) {
					if (i >= p_theirs.size() || kind(p_mine[i]) != other.tokens.kind(p_theirs[i]) || written(tokens, p_mine[i]) != written(other.tokens, p_theirs[i])) {
						differs = tokens.offset(p_mine[i]);
					}
				}
			};
			compare(syntax, other_syntax);
			compare(trivia, other_trivia);
			// So where they interleave is compared by all that is not
			// whitespace.
			const auto blank = [](char p_c) { return p_c == ' ' || p_c == '\t' || p_c == '\r' || p_c == '\n'; };
			for (size_t a = 0, b = 0; differs == UINT32_MAX && (a < text.size() || b < p_text.size()); a++, b++) {
				while (a < text.size() && blank(text[a])) {
					a++;
				}
				while (b < p_text.size() && blank(p_text[b])) {
					b++;
				}
				if ((a < text.size()) != (b < p_text.size()) || (a < text.size() && text[a] != p_text[b])) {
					differs = uint32_t(std::min(a, text.size()));
				}
			}
			if (differs == UINT32_MAX && !other.diagnostics.empty()) {
				// The tokens are the same, so far as they go.
				differs = tokens.offset(std::min(other.tokens.token_at(other.diagnostics[0].location.span.begin), tokens.size() - 1));
			}
			if (differs == UINT32_MAX && other.diagnostics.empty() && other_syntax.size() == syntax.size() && other_trivia.size() == trivia.size()) {
				return true;
			}
		}
		const uint32_t at = differs == UINT32_MAX ? uint32_t(text.size()) : differs;
		r_error = "Formatting would change the code at line " + std::to_string(file.lines.line_of(at) + 1) + ", so it is left as it is.";
		return false;
	}
};

} // namespace

FormatResult format(const ParsedFile &p_file) {
	FormatResult result;
	if (p_file.has_errors()) {
		result.error = "The file has syntax errors.";
		return result;
	}
	Formatter formatter(p_file);
	std::string text = formatter.run();
	if (formatter.same_code(text, result.error)) {
		result.ok = true;
		result.text = std::move(text);
	}
	return result;
}

std::vector<base::CheckedEdit> format_edits(const std::string &p_source, const std::string &p_formatted) {
	// The ranges of the lines of the blanks at `r_at`, which moves past them.
	const auto blank_lines = [](const std::string &p_text, size_t &r_at) {
		std::vector<std::pair<size_t, size_t>> lines{ { r_at, r_at } };
		for (; r_at < p_text.size() && (p_text[r_at] == ' ' || p_text[r_at] == '\t' || p_text[r_at] == '\r' || p_text[r_at] == '\n'); r_at++) {
			if (p_text[r_at] == '\n') {
				lines.emplace_back(r_at + 1, r_at + 1);
			} else {
				lines.back().second = r_at + 1;
			}
		}
		return lines;
	};
	std::vector<base::CheckedEdit> edits;
	// Between the same characters of both, the lines of blanks are matched
	// from the last, and the first takes those removed or added.
	for (size_t i = 0, j = 0;; i++, j++) {
		const std::vector<std::pair<size_t, size_t>> old_lines = blank_lines(p_source, i);
		const std::vector<std::pair<size_t, size_t>> new_lines = blank_lines(p_formatted, j);
		const size_t removed = old_lines.size() - std::min(old_lines.size(), new_lines.size());
		const size_t added = new_lines.size() - std::min(old_lines.size(), new_lines.size());
		for (size_t k = 0; k + removed < old_lines.size(); k++) {
			const size_t begin = old_lines[k > 0 ? k + removed : 0].first;
			const size_t end = old_lines[k + removed].second;
			const size_t new_begin = new_lines[k > 0 ? k + added : 0].first;
			const std::string text = p_formatted.substr(new_begin, new_lines[k + added].second - new_begin);
			if (p_source.compare(begin, end - begin, text) != 0) {
				edits.push_back({ uint32_t(begin), uint32_t(end), p_source.substr(begin, end - begin), text });
			}
		}
		if (i == p_source.size()) {
			return edits;
		}
	}
}

} // namespace petrichor::compiler::syntax
