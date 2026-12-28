#include "syntax/conventions.h"

#include "compiler/base/fingerprint.h"
#include "compiler/outline/outline.h"
#include "compiler/syntax/cst.h"
#include "compiler/syntax/formatter.h"
#include "compiler/syntax/lexer.h"
#include "doctest.h"

#include <algorithm>
#include <cstdint>
#include <iterator>
#include <optional>
#include <random>
#include <set>
#include <string_view>
#include <utility>
#include <vector>

namespace petrichor::tests {

using syntax::NodeIndex;
using syntax::NodeKind;
using syntax::TokenIndex;
using syntax::TokenKind;

namespace {

bool is_gap(char p_byte) {
	return p_byte == ' ' || p_byte == '\t' || p_byte == '\r' || p_byte == '\n';
}

bool is_identifier_byte(unsigned char p_byte) {
	return (p_byte >= 'a' && p_byte <= 'z') || (p_byte >= 'A' && p_byte <= 'Z') || (p_byte >= '0' && p_byte <= '9') || p_byte == '_' || p_byte >= 0x80;
}

// The source as a failed check shows it: whole, unless too long to read.
std::string shown(const std::string &p_text) {
	return p_text.size() <= 4096 ? "\nin:\n" + p_text : std::string();
}

std::string place(const syntax::ParsedFile &p_file, uint32_t p_offset) {
	const base::SourcePosition position = p_file.lines.position(p_file.text().text(), p_offset);
	return std::to_string(position.line) + ":" + std::to_string(position.column);
}

uint32_t popcount(uint32_t p_bits) {
	uint32_t count = 0;
	for (; p_bits; p_bits &= p_bits - 1) {
		count++;
	}
	return count;
}

// What breaks the invariants of syntax/token.h, or "" (port of
// conventions.cpp:21-48, which checked the words' text the same way).
std::string token_problem(const syntax::ParsedFile &p_file) {
	const syntax::TokenArray &tokens = p_file.tokens;
	const std::string_view text = p_file.text().text();
	const uint32_t count = tokens.size();
	if (count == 0 || tokens.kind(count - 1) != TokenKind::EndOfFile || tokens.offset(count - 1) != text.size()) {
		return "the last token is not the end of file at the end of the text";
	}
	for (TokenIndex token = 1; token < count; token++) {
		if (tokens.offset(token) < tokens.offset(token - 1)) {
			return "the offsets of tokens " + std::to_string(token - 1) + " and " + std::to_string(token) + " decrease";
		}
	}
	std::string rebuilt;
	rebuilt.reserve(text.size());
	uint32_t gap = 0;
	for (TokenIndex token = 0; token < count; token++) {
		const TokenKind kind = tokens.kind(token);
		const uint32_t offset = tokens.offset(token);
		const auto problem = [&](const std::string &p_what) {
			return std::string(syntax::token_name(kind)) + " token " + std::to_string(token) + " at " + place(p_file, offset) + " " + p_what;
		};
		if (kind == TokenKind::EndOfFile && token + 1 != count) {
			return problem("is not the last token");
		}
		for (; gap < offset; gap++) {
			if (!is_gap(text[gap])) {
				return "byte " + std::to_string(gap) + " at " + place(p_file, gap) + " is in no token";
			}
			rebuilt += text[gap];
		}
		// Where the invariants say it ends: the next token's offset, less the
		// gap before it.
		uint32_t end = token + 1 < count ? tokens.offset(token + 1) : offset;
		while (end > offset && is_gap(text[end - 1])) {
			end--;
		}
		if (tokens.end(token) != end) {
			return problem("ends at " + std::to_string(tokens.end(token)) + ", not at " + std::to_string(end));
		}
		if ((syntax::is_layout(kind) || kind == TokenKind::LineGap) != (end == offset)) {
			return problem(end == offset ? "is empty" : "is not empty");
		}
		const std::string_view written = text.substr(offset, end - offset);
		if (tokens.text(token) != written) {
			return problem("does not give its own text");
		}
		const char *spelling = syntax::token_spelling(kind);
		if (spelling && written != spelling) {
			return problem("is written " + std::string(written));
		}
		const bool doc = written.substr(0, 2) == "##" && written.substr(0, 3) != "###";
		switch (kind) {
			case TokenKind::Identifier:
				if (!std::all_of(written.begin(), written.end(), [](char p_byte) { return is_identifier_byte(static_cast<unsigned char>(p_byte)); })) {
					return problem("is written " + std::string(written));
				}
				break;
			case TokenKind::Comment:
			case TokenKind::DocComment:
				if (written[0] != '#' || written.find('\n') != std::string_view::npos || doc != (kind == TokenKind::DocComment)) {
					return problem("is written " + std::string(written));
				}
				break;
			case TokenKind::LineContinuation:
				if (written != "\\") {
					return problem("is written " + std::string(written));
				}
				break;
			default:
				break;
		}
		rebuilt += written;
		gap = end;
	}
	if (rebuilt != text) {
		return "the tokens and the gaps between them do not give the text back";
	}
	return std::string();
}

// The kinds whose name syntax/cst.h's name_token() reads, but for an
// anonymous enum and an unnamed lambda: without syntax errors each has one.
bool is_named(NodeKind p_kind) {
	switch (p_kind) {
		case NodeKind::ClassDecl:
		case NodeKind::ClassNameClause:
		case NodeKind::VarDecl:
		case NodeKind::ConstDecl:
		case NodeKind::FuncDecl:
		case NodeKind::SignalDecl:
		case NodeKind::StructDecl:
		case NodeKind::InterfaceDecl:
		case NodeKind::ForStmt:
		case NodeKind::BindPattern:
		case NodeKind::Annotation:
		case NodeKind::MemberLink:
		case NodeKind::Param:
		case NodeKind::EnumValue:
		case NodeKind::Field:
		case NodeKind::TypeParam:
		case NodeKind::NamedArg:
		case NodeKind::FieldPattern:
		case NodeKind::NamedAccessor:
			return true;
		default:
			return false;
	}
}

// What breaks the invariants of syntax/cst.h, or "" (port of the
// RangeChecker of conventions.cpp:50-128).
std::string tree_problem(const syntax::ParsedFile &p_file) {
	const syntax::SyntaxTree &tree = p_file.tree;
	const syntax::TokenArray &tokens = p_file.tokens;
	const uint32_t count = tree.size();
	if (count == 0 || tree.subtree_size(0) != count) {
		return "the root's subtree is not the whole tree";
	}
	if (tree.begin_token(0) != 0 || tree.end_token(0) != tokens.size()) {
		return "the root covers tokens [" + std::to_string(tree.begin_token(0)) + ", " + std::to_string(tree.end_token(0)) + ") of " + std::to_string(tokens.size());
	}
	// Of each node entered and not yet exited: where its next child may
	// begin, and its children that are not Error nodes.
	struct Frame {
		TokenIndex cursor;
		uint32_t parts;
	};
	std::vector<Frame> frames;
	syntax::Walker walker(tree, tree.root());
	syntax::Walker::Step step;
	NodeIndex expected = 0;
	while (walker.next(step)) {
		const NodeIndex node = step.node;
		const NodeKind kind = tree.kind(node);
		const auto problem = [&](const std::string &p_what) {
			const uint32_t offset = tokens.offset(std::min(tree.begin_token(node), tokens.size() - 1));
			return std::string(syntax::node_kind_name(kind)) + " node " + std::to_string(node) + " at " + place(p_file, offset) + " " + p_what;
		};
		if (step.exit) {
			const uint32_t parts = frames.back().parts;
			frames.pop_back();
			if (syntax::layout_of(kind) == syntax::Layout::Slots && parts != popcount(tree.slot_mask(node))) {
				return problem("has " + std::to_string(parts) + " children besides Error nodes, and its slot mask names " + std::to_string(popcount(tree.slot_mask(node))));
			}
			const bool chain_too_short = ((kind == NodeKind::BinaryChain || kind == NodeKind::PostfixChain) && parts < 2) || (kind == NodeKind::TernaryChain && (parts < 3 || parts % 2 == 0));
			if (chain_too_short) {
				return problem("has " + std::to_string(parts) + " children besides Error nodes");
			}
			continue;
		}
		if (node != expected) {
			return problem("is entered where the preorder has node " + std::to_string(expected));
		}
		expected++;
		const uint32_t size = tree.subtree_size(node);
		const TokenIndex begin = tree.begin_token(node);
		const TokenIndex end = tree.end_token(node);
		if (size == 0 || size > count - node) {
			return "node " + std::to_string(node) + " has the subtree size " + std::to_string(size);
		}
		if (begin > end || end > tokens.size()) {
			return "node " + std::to_string(node) + " covers tokens [" + std::to_string(begin) + ", " + std::to_string(end) + ")";
		}
		if (walker.open().size() > syntax::MAX_TREE_DEPTH) {
			return problem("is deeper than " + std::to_string(syntax::MAX_TREE_DEPTH) + " nodes");
		}
		if (!frames.empty()) {
			const NodeIndex parent = walker.open()[walker.open().size() - 2];
			Frame &frame = frames.back();
			if (size > parent + tree.subtree_size(parent) - node) {
				return problem("has a subtree that runs past its parent's");
			}
			if (begin < frame.cursor) {
				return problem("begins inside the sibling before it, or before its parent");
			}
			if (end > tree.end_token(parent)) {
				return problem("ends after its parent");
			}
			frame.cursor = end;
			if (kind != NodeKind::Error) {
				frame.parts++;
			}
		}
		if ((kind == NodeKind::Missing) != (begin == end)) {
			return problem(begin == end ? "is empty" : "is not empty");
		}
		if ((kind == NodeKind::Missing || kind == NodeKind::TooDeep) && size != 1) {
			return problem("has children");
		}
		if (syntax::layout_of(kind) == syntax::Layout::List && tree.slot_mask(node) != 0) {
			return problem("has a slot mask");
		}
		if (kind == NodeKind::IfStmt) {
			// IfBranch nodes, then at most one ElseBranch.
			uint32_t branches = 0;
			bool otherwise = false;
			for (const NodeIndex child : tree.children(node)) {
				const NodeKind part = tree.kind(child);
				if (part == NodeKind::Error) {
					continue;
				}
				if (otherwise || (part != NodeKind::IfBranch && part != NodeKind::ElseBranch)) {
					return problem("has a " + std::string(syntax::node_kind_name(part)) + " where its branches are");
				}
				if (part == NodeKind::IfBranch) {
					branches++;
				}
				otherwise = part == NodeKind::ElseBranch;
			}
			if (branches == 0) {
				return problem("has no IfBranch");
			}
		}
		if (!p_file.has_errors()) {
			if (kind == NodeKind::Error || kind == NodeKind::Missing || kind == NodeKind::TooDeep) {
				return problem("is in a file without syntax errors");
			}
			if (is_named(kind) && syntax::name_token(tree, tokens, node) == syntax::NO_TOKEN) {
				return problem("has no name token in a file without syntax errors");
			}
		}
		frames.push_back({ begin, 0 });
	}
	if (expected != count) {
		return "the walk enters " + std::to_string(expected) + " of " + std::to_string(count) + " nodes";
	}
	return std::string();
}

// Checks the tokens, then the tree; true when both keep their invariants.
bool check_conventions(const syntax::ParsedFile &p_file, const std::string &p_context) {
	std::string problem = token_problem(p_file);
	if (problem.empty()) {
		problem = tree_problem(p_file);
	}
	CHECK_MESSAGE(problem.empty(), problem, ": ", p_context);
	return problem.empty();
}

bool is_statement_kind(NodeKind p_kind) {
	switch (p_kind) {
		case NodeKind::VarDecl:
		case NodeKind::ConstDecl:
		case NodeKind::ExprStmt:
		case NodeKind::AssignStmt:
		case NodeKind::IfStmt:
		case NodeKind::WhileStmt:
		case NodeKind::ForStmt:
		case NodeKind::MatchStmt:
		case NodeKind::ReturnStmt:
		case NodeKind::AssertStmt:
		case NodeKind::PassStmt:
		case NodeKind::BreakStmt:
		case NodeKind::ContinueStmt:
		case NodeKind::BreakpointStmt:
			return true;
		default:
			return false;
	}
}

// Whether the node entered last, the last of `p_open`, is what the old tree
// held as a statement (old ast.h StmtKind): a statement in a block of code,
// not of a class, struct or interface; an `elif`, which the old parser
// nested as an `if` in the branch before it (parser.cpp:1081-1100); or, in
// code that failed, a stray block or a statement kept in an Error node.
bool is_statement(const syntax::SyntaxTree &p_tree, const std::vector<NodeIndex> &p_open) {
	const size_t depth = p_open.size();
	if (depth < 2) {
		return false;
	}
	const NodeIndex node = p_open[depth - 1];
	const NodeIndex parent = p_open[depth - 2];
	const NodeKind kind = p_tree.kind(node);
	switch (p_tree.kind(parent)) {
		case NodeKind::IfStmt:
			return kind == NodeKind::IfBranch && node != parent + 1;
		case NodeKind::Error:
			return is_statement_kind(kind);
		case NodeKind::Block:
			if (depth >= 3) {
				const NodeKind owner = p_tree.kind(p_open[depth - 3]);
				if (owner == NodeKind::ClassDecl || owner == NodeKind::StructDecl || owner == NodeKind::InterfaceDecl) {
					return false;
				}
			}
			return is_statement_kind(kind) || kind == NodeKind::Error;
		default:
			return false;
	}
}

// Where a statement begins, and the lines of the lambdas around it.
struct StatementStart {
	uint32_t line; // From 1.
	uint32_t begin;
	std::vector<uint32_t> lambdas;
};

// Port of StatementStarts (conventions.cpp:147-182).
std::vector<StatementStart> statement_starts(const syntax::ParsedFile &p_file) {
	const syntax::SyntaxTree &tree = p_file.tree;
	std::vector<StatementStart> starts;
	std::vector<uint32_t> lambdas;
	syntax::Walker walker(tree, tree.root());
	syntax::Walker::Step step;
	while (walker.next(step)) {
		const NodeKind kind = tree.kind(step.node);
		if (step.exit) {
			if (kind == NodeKind::Lambda) {
				lambdas.pop_back();
			}
			continue;
		}
		const uint32_t begin = tree.span(p_file.tokens, step.node).begin;
		const uint32_t line = p_file.lines.line_of(begin) + 1;
		if (is_statement(tree, walker.open())) {
			starts.push_back({ line, begin, lambdas });
		}
		if (kind == NodeKind::Lambda) {
			lambdas.push_back(line);
		}
	}
	return starts;
}

// Of the line at index `p_line`.
uint32_t indentation(std::string_view p_text, const base::LineTable &p_lines, uint32_t p_line) {
	uint32_t at = p_lines.line_start(p_line);
	uint32_t width = 0;
	while (at < p_text.size() && (p_text[at] == ' ' || p_text[at] == '\t')) {
		at++;
		width++;
	}
	return width;
}

// Whether the line at index `p_line` has no code.
bool blank(std::string_view p_text, const base::LineTable &p_lines, uint32_t p_line) {
	const uint32_t at = p_lines.line_start(p_line) + indentation(p_text, p_lines, p_line);
	return at >= p_text.size() || p_text[at] == '\n' || p_text[at] == '\r' || p_text[at] == '#';
}

// The recovery check parses the source again once per line. Past this size
// that takes minutes, so larger sources, which only the corpus has (the
// largest engine test is 30 KB), are checked without it.
constexpr size_t RECOVERY_LIMIT = 128 * 1024;

// A cut that loses statements: the line cut, by removing the bytes
// [cut, end) of the source, and each statement of another line that no longer
// begins one, by its line and its offset in the source as it was. Lines are
// from 1.
struct LostStatements {
	uint32_t line = 0;
	uint32_t cut = 0;
	uint32_t end = 0;
	std::vector<std::pair<uint32_t, uint32_t>> statements;
};

// Port of check_recovery (conventions.cpp:314-377): each line of two or more
// bytes cut in the middle, as while typing; every statement of the other
// lines must still begin a statement, except where an open bracket or string
// may take the lines after the cut. Gives the first cut that loses one. Each
// cut is checked against the token and tree invariants, which fail the
// current case; the first cut that breaks them ends the check.
std::optional<LostStatements> first_loss(const syntax::ParsedFile &p_original, const SourceFile &p_source) {
	const std::string &text = p_source.text;
	if (text.size() > RECOVERY_LIMIT) {
		return std::nullopt;
	}
	const std::vector<StatementStart> starts = statement_starts(p_original);
	const base::LineTable &lines = p_original.lines;
	// The strings' ranges, which do not overlap, in order.
	std::vector<base::Span> strings;
	for (TokenIndex token = 0; token < p_original.tokens.size(); token++) {
		const TokenKind kind = p_original.tokens.kind(token);
		if (kind == TokenKind::String || kind == TokenKind::StringName || kind == TokenKind::NodePath) {
			strings.push_back(p_original.tokens.span(token));
		}
	}
	for (uint32_t line = 0; line < lines.line_count(); line++) {
		const uint32_t start = lines.line_start(line);
		uint32_t end = line + 1 < lines.line_count() ? lines.line_start(line + 1) - 1 : uint32_t(text.size());
		if (end > start && text[end - 1] == '\r') {
			end--;
		}
		if (end - start < 2) {
			continue;
		}
		const uint32_t cut = start + (end - start) / 2;
		const std::string truncated = text.substr(0, cut) + text.substr(end);
		const std::string context = p_source.path + " with line " + std::to_string(line + 1) + " cut" + shown(truncated);
		Tables tables;
		const std::shared_ptr<const syntax::ParsedFile> recovered = parse_text(tables, truncated, p_source.path);
		if (!check_conventions(*recovered, context)) {
			return std::nullopt;
		}
		std::set<uint32_t> found;
		for (const StatementStart &entry : statement_starts(*recovered)) {
			found.insert(entry.begin);
		}
		// The lines after a bracket left open that are indented deeper than its
		// own may be read as inside it, as the body under `func f(` is.
		uint32_t exempt_from = 0;
		uint32_t exempt_to = 0;
		const syntax::LexResult plain = syntax::lex(recovered->file, recovered->tokens.source_pointer());
		const auto open = std::find_if(plain.brackets.begin(), plain.brackets.end(), [](const syntax::Bracket &p_pair) { return p_pair.close == syntax::NO_TOKEN; });
		if (open != plain.brackets.end()) {
			const base::LineTable &cut_lines = recovered->lines;
			exempt_from = cut_lines.line_of(plain.tokens.offset(open->open)) + 2;
			const uint32_t depth = indentation(truncated, cut_lines, exempt_from - 2);
			exempt_to = exempt_from;
			while (exempt_to <= cut_lines.line_count() && (blank(truncated, cut_lines, exempt_to - 1) || indentation(truncated, cut_lines, exempt_to - 1) > depth)) {
				exempt_to++;
			}
		}
		// A string that the cut reaches into may be left open to the next
		// quote, as any string spans lines (spec §2.2).
		const auto after = std::lower_bound(strings.begin(), strings.end(), end, [](const base::Span &p_string, uint32_t p_end) { return p_string.begin < p_end; });
		if (after != strings.begin() && std::prev(after)->end > cut) {
			exempt_from = line + 2;
			exempt_to = lines.line_count() + 1;
		}
		LostStatements lost{ line + 1, cut, end, {} };
		for (const StatementStart &statement : starts) {
			// A lambda whose head is cut leaves its body to the code around it.
			const bool headless = std::find(statement.lambdas.begin(), statement.lambdas.end(), line + 1) != statement.lambdas.end();
			if (statement.line != line + 1 && !headless && (statement.line < exempt_from || statement.line >= exempt_to)) {
				const uint32_t begin = statement.begin < cut ? statement.begin : statement.begin - (end - cut);
				if (!found.count(begin)) {
					lost.statements.push_back({ statement.line, statement.begin });
				}
			}
		}
		if (!lost.statements.empty()) {
			return lost;
		}
	}
	return std::nullopt;
}

#define PETRICHOR_FUZZ_NONE(m_name, m_text)
#define PETRICHOR_FUZZ_SPELLING(m_name, m_text) m_text,

// One slip of typing: a token deleted, repeated, swapped with the next or
// replaced by another of its kind, or a line deleted or copied from elsewhere.
std::string mutated(const std::string &p_source, std::mt19937_64 &r_random) {
	// Keywords and punctuation, by kind(); identifiers and literals come from
	// the source.
	static const std::vector<std::string> spelled[] = { {}, {}, { PETRICHOR_SYNTAX_TOKENS(PETRICHOR_FUZZ_NONE, PETRICHOR_FUZZ_SPELLING, PETRICHOR_FUZZ_NONE) }, { PETRICHOR_SYNTAX_TOKENS(PETRICHOR_FUZZ_NONE, PETRICHOR_FUZZ_NONE, PETRICHOR_FUZZ_SPELLING) } };
	const auto pick = [&](size_t p_count) { return size_t(r_random() % p_count); };
	struct Token {
		TokenKind kind;
		uint32_t offset;
		uint32_t length;
		uint32_t end() const { return offset + length; }
	};
	Tables tables;
	const syntax::LexResult lexed = syntax::lex(tables.file("res://mutant.pet"), base::SourceText::make(p_source));
	std::vector<Token> tokens;
	for (TokenIndex token = 0; token < lexed.tokens.size(); token++) {
		const base::Span span = lexed.tokens.span(token);
		if (!syntax::is_trivia(lexed.tokens.kind(token)) && span.size() > 0) {
			tokens.push_back({ lexed.tokens.kind(token), span.begin, span.size() });
		}
	}
	const auto text = [&](const Token &p_token) { return p_source.substr(p_token.offset, p_token.length); };
	// Identifiers, literals, keywords and punctuation.
	const auto kind = [](const Token &p_token) { return p_token.kind == TokenKind::Identifier ? 0 : 1 + int(p_token.kind >= TokenKind::Await) + int(p_token.kind >= TokenKind::At); };
	std::string result = p_source;
	if (tokens.size() >= 2 && pick(4) > 0) {
		const size_t at = pick(tokens.size() - 1);
		const Token &token = tokens[at];
		const Token &next = tokens[at + 1];
		switch (pick(4)) {
			case 0:
				return result.erase(token.offset, token.length);
			case 1:
				return result.insert(token.end(), " " + text(token));
			case 2:
				return result.replace(next.offset, next.length, text(token)).replace(token.offset, token.length, text(next));
			default: {
				std::vector<std::string> others = spelled[kind(token)];
				for (const Token &other : tokens) {
					if (kind(other) == kind(token) && kind(token) < 2) {
						others.push_back(text(other));
					}
				}
				return result.replace(token.offset, token.length, others[pick(others.size())]);
			}
		}
	}
	const base::LineTable lines(p_source);
	const auto line = [&](uint32_t p_line) { return p_source.substr(lines.line_start(p_line), p_line + 1 < lines.line_count() ? lines.line_start(p_line + 1) - lines.line_start(p_line) : std::string::npos); };
	const uint32_t at = uint32_t(pick(lines.line_count()));
	if (pick(2) == 0) {
		return result.erase(lines.line_start(at), line(at).size());
	}
	std::string copied = line(uint32_t(pick(lines.line_count())));
	if (copied.empty() || copied.back() != '\n') {
		copied += "\n";
	}
	return result.insert(lines.line_start(at), copied);
}

} // namespace

void check_syntax(const SourceFile &p_source) {
	Tables tables;
	const std::shared_ptr<const syntax::ParsedFile> parsed = parse_text(tables, p_source.text, p_source.path);
	if (!check_conventions(*parsed, p_source.path + shown(p_source.text)) || parsed->has_errors()) {
		return;
	}
	if (const std::optional<LostStatements> lost = first_loss(*parsed, p_source)) {
		std::string lines;
		for (const std::pair<uint32_t, uint32_t> &statement : lost->statements) {
			lines += (lines.empty() ? "" : ", ") + std::to_string(statement.first);
		}
		const std::string truncated = p_source.text.substr(0, lost->cut) + p_source.text.substr(lost->end);
		FAIL_CHECK("the statements of lines ", lines, " are lost: ", p_source.path, " with line ", lost->line, " cut", shown(truncated));
	}
}

void check_syntax_conventions(const SourceFile &p_source) {
	Tables tables;
	check_conventions(*parse_text(tables, p_source.text, p_source.path), p_source.path + shown(p_source.text));
}

// The mutant numbered `p_index` of a source: one or two slips of typing,
// chosen by the fuzz seed, the source and `p_index` alone.
static std::string syntax_mutant(const SourceFile &p_source, int p_index) {
	std::mt19937_64 random(base::fingerprint_of(p_source.text).low ^ (fuzz_settings().seed * 0x9E3779B97F4A7C15ull + uint64_t(p_index)));
	std::string mutant = mutated(p_source.text, random);
	if (random() % 2 == 0) {
		mutant = mutated(mutant, random);
	}
	return mutant;
}

void check_syntax_mutants(const SourceFile &p_source) {
	const FuzzSettings fuzz = fuzz_settings();
	for (int i = 0; i < fuzz.count; i++) {
		const std::string mutant = syntax_mutant(p_source, i);
		INFO("mutant ", i, " of --fuzz=", fuzz.seed, ":", fuzz.count, " of ", p_source.path, ":\n", mutant);
		Tables tables;
		const std::shared_ptr<const syntax::ParsedFile> parsed = parse_text(tables, mutant, p_source.path);
		compiler::outline::header(*parsed);
		compiler::outline::functions(*parsed, true);
		syntax::Walker walker(parsed->tree, parsed->tree.root());
		syntax::Walker::Step step;
		while (walker.next(step)) {
		}
		check_conventions(*parsed, "mutant " + std::to_string(i) + " of " + p_source.path);
	}
}

std::string sexpr(const syntax::ParsedFile &p_file, syntax::NodeIndex p_node) {
	const syntax::SyntaxTree &tree = p_file.tree;
	std::string text;
	syntax::Walker walker(tree, p_node);
	syntax::Walker::Step step;
	while (walker.next(step)) {
		const NodeKind kind = tree.kind(step.node);
		const bool named = kind == NodeKind::Error || kind == NodeKind::Missing;
		const bool leaf = named || tree.subtree_size(step.node) == 1;
		if (step.exit) {
			if (!leaf) {
				text += ')';
			}
			continue;
		}
		if (!text.empty() && text.back() != '(') {
			text += ' ';
		}
		if (named) {
			text += syntax::node_kind_name(kind);
			walker.skip_children();
		} else if (leaf) {
			const base::Span span = tree.span(p_file.tokens, step.node);
			text += p_file.text().text().substr(span.begin, span.size());
		} else {
			text += syntax::node_kind_name(kind);
			text += '(';
		}
	}
	return text;
}

void check_formatting(const std::string &p_source) {
	Tables tables;
	const std::shared_ptr<const syntax::ParsedFile> parsed = parse_text(tables, p_source);
	if (parsed->has_errors()) {
		return;
	}
	const syntax::FormatResult result = syntax::format(*parsed);
	CHECK_MESSAGE(result.ok, result.error, " Formatting:\n", p_source);
	if (!result.ok) {
		return;
	}
	const syntax::FormatResult again = syntax::format(*parse_text(tables, result.text));
	CHECK_MESSAGE((again.ok && again.text == result.text), "formatting again changes:\n", result.text);
	std::string edited = p_source;
	const std::vector<base::CheckedEdit> edits = syntax::format_edits(p_source, result.text);
	for (auto edit = edits.rbegin(); edit != edits.rend(); ++edit) {
		edited.replace(edit->begin, edit->end - edit->begin, edit->new_text);
	}
	CHECK_MESSAGE(edited == result.text, "the edits of formatting give:\n", edited);
}

} // namespace petrichor::tests
