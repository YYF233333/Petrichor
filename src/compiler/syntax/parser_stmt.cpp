// The parser's cursor, recovery, levels, declarations and statements
// (chunks.md PARSE-STMT); expressions, types and patterns are in
// parser_expr.cpp. The grammar is docs/spec/01; the recovery and most messages
// are the old parser's (src/compiler/parser.cpp), whose lines the comments
// cite; the tree is cst.h's.

#include "compiler/syntax/parser_internal.h"

#include <algorithm>
#include <utility>

namespace petrichor::compiler::syntax {

namespace {

constexpr uint32_t LIMIT = MAX_NESTING;
// Room under MAX_TREE_DEPTH for the nodes one level opens before the next
// Level; PARSE-EXPR keeps the same margin in its frames.
constexpr uint32_t TREE_MARGIN = 32;

uint8_t bit(uint8_t p_slot) {
	return uint8_t(1u << p_slot);
}

bool starts_with(std::string_view p_text, std::string_view p_prefix) {
	return p_text.substr(0, p_prefix.size()) == p_prefix;
}

// The annotations of each place (old parser.cpp:18-24).
bool is_class_annotation(std::string_view p_name) {
	return p_name == "abstract" || p_name == "icon" || p_name == "owner" || p_name == "parent" || p_name == "static_unload" || p_name == "tool";
}

// Of a member besides the @export family, which later stages know.
bool is_member_annotation(std::string_view p_name) {
	return p_name == "abstract" || p_name == "late" || p_name == "onready" || p_name == "reflect" || p_name == "rpc";
}

// Standing alone among the members, as in GDScript.
bool is_group_annotation(std::string_view p_name) {
	return p_name == "export_category" || p_name == "export_group" || p_name == "export_subgroup";
}

// @warning_ignore_start and @warning_ignore_restore stand on a line of their
// own, as in GDScript (modules/gdscript/gdscript_parser.cpp:183-184).
bool is_warning_region(std::string_view p_name) {
	return p_name == "warning_ignore_start" || p_name == "warning_ignore_restore";
}

// Whether an expression that is a name may go on with `p_next`, which
// `p_after` follows.
bool continues_name(TokenKind p_next, TokenKind p_after) {
	switch (p_next) {
		case TokenKind::Identifier:
		case TokenKind::Int:
		case TokenKind::Float:
		case TokenKind::String:
		case TokenKind::StringName:
		case TokenKind::NodePath:
		case TokenKind::True:
		case TokenKind::False:
		case TokenKind::Null:
		case TokenKind::Self:
		case TokenKind::Super:
		case TokenKind::Await:
		case TokenKind::Bang:
		case TokenKind::Tilde:
		case TokenKind::Dollar:
		case TokenKind::BraceOpen:
		case TokenKind::Func:
			return false;
		case TokenKind::Not:
			return p_after == TokenKind::In;
		default:
			return true;
	}
}

std::string found(const char *p_expected, TokenKind p_found) {
	return std::string("Expected ") + p_expected + ", found " + token_name(p_found) + ".";
}

} // namespace

Parser::Parser(base::FileId p_file, const LexResult &p_lexed) :
		file_(p_file), lexed_(&p_lexed), builder_(p_lexed.tokens) {
	cursor_ = is_trivia(tokens().kind(0)) ? tokens().next_syntax(0) : 0;
}

Parser::Parser(base::FileId p_file, const LexResult &p_lexed, const LexHints &p_hints) :
		Parser(p_file, p_lexed) {
	unclosed_ = !p_hints.unclosed.empty();
	resets_ = p_hints.resets;
}

bool Parser::run_file() {
	class_items(true);
	return reset_ == NO_OFFSET;
}

std::vector<base::Diagnostic> Parser::take_diagnostics() {
	return sink_.take();
}

/* Building nodes */

TreeBuilder::Done Parser::finish_or_missing(const Start &p_start, NodeKind p_kind, uint8_t p_slots, uint8_t p_attrs) {
	if (!took(p_start)) {
		builder_.abandon(p_start.marker);
		return builder_.missing();
	}
	return finish(p_start, p_kind, p_slots, p_attrs);
}

void Parser::finish_or_drop(const Start &p_start, NodeKind p_kind, uint8_t p_slots, uint8_t p_attrs) {
	if (took(p_start)) {
		finish(p_start, p_kind, p_slots, p_attrs);
	} else {
		builder_.abandon(p_start.marker);
	}
}

TreeBuilder::Done Parser::unfinished(const Start &p_start, bool p_own) {
	if (p_own && took(p_start)) {
		return finish(p_start, NodeKind::Error);
	}
	builder_.abandon(p_start.marker);
	return {};
}

void Parser::make_progress(TokenIndex p_before) {
	if (cursor_ == p_before && !at_line_end()) {
		const Start skipped = start();
		advance();
		finish(skipped, NodeKind::Error);
	}
}

/* The cursor */

TokenIndex Parser::at() const {
	return cursor_;
}

TokenIndex Parser::ahead(uint32_t p_ahead) const {
	TokenIndex token = cursor_;
	for (uint32_t i = 0; i < p_ahead && tokens().kind(token) != TokenKind::EndOfFile; i++) {
		token = tokens().next_syntax(token);
	}
	return token;
}

TokenKind Parser::peek(uint32_t p_ahead) const {
	const TokenIndex token = ahead(p_ahead);
	const TokenKind kind = tokens().kind(token);
	return token >= line_end_ && kind != TokenKind::EndOfFile ? TokenKind::Newline : kind;
}

bool Parser::at_word(const char *p_word) const {
	return cursor_ != line_end_ && tokens().is_word(cursor_, p_word);
}

bool Parser::at_line_end() const {
	return is_layout(peek());
}

// The end of the file is never consumed: the file's node takes it last. The
// end of a lambda's line is not consumed either: what is there is not its own.
TokenIndex Parser::advance() {
	const TokenIndex token = cursor_;
	const TokenKind kind = tokens().kind(token);
	if (kind == TokenKind::EndOfFile || token == line_end_) {
		return token;
	}
	if (kind == TokenKind::Newline) {
		previous_line_failed_ = line_failed_;
	}
	if (is_layout(kind)) {
		line_failed_ = false;
	} else if (kind != TokenKind::Semicolon) {
		last_ = token;
	}
	builder_.consume_until(token + 1);
	cursor_ = tokens().next_syntax(token);
	return token;
}

bool Parser::match(TokenKind p_kind) {
	if (!at_kind(p_kind)) {
		return false;
	}
	advance();
	return true;
}

bool Parser::expect(TokenKind p_kind, const char *p_what) {
	if (match(p_kind)) {
		return true;
	}
	fail(cursor_, found(p_what, peek()));
	return false;
}

bool Parser::expect_name(const char *p_what, bool p_keywords) {
	if (p_keywords ? !is_name_like(peek()) : !at_kind(TokenKind::Identifier)) {
		fail(cursor_, found(p_what, peek()));
		return false;
	}
	// The name of a declaration that its bare name reaches, which a bare None
	// cannot, since it is always the empty Option (spec §2.2).
	const TokenIndex name = advance();
	if (!p_keywords && tokens().is_word(name, "None")) {
		report(name, std::string("None cannot be ") + p_what + ": a bare None is always the empty Option.", code::MISPLACED);
	}
	return true;
}

// What ends the statements of a lambda on one line.
bool Parser::ends_inline() const {
	switch (peek()) {
		case TokenKind::Newline:
		case TokenKind::Dedent:
		case TokenKind::EndOfFile:
		case TokenKind::ParenClose:
		case TokenKind::BracketClose:
		case TokenKind::BraceClose:
		case TokenKind::Comma:
			return true;
		default:
			return false;
	}
}

bool Parser::begins_expression(TokenKind p_kind) {
	switch (p_kind) {
		case TokenKind::Identifier:
		case TokenKind::Int:
		case TokenKind::Float:
		case TokenKind::String:
		case TokenKind::StringName:
		case TokenKind::NodePath:
		case TokenKind::True:
		case TokenKind::False:
		case TokenKind::Null:
		case TokenKind::Self:
		case TokenKind::Super:
		case TokenKind::Await:
		case TokenKind::Not:
		case TokenKind::Bang:
		case TokenKind::Minus:
		case TokenKind::Tilde:
		case TokenKind::Dollar:
		case TokenKind::Percent:
		case TokenKind::ParenOpen:
		case TokenKind::BracketOpen:
		case TokenKind::BraceOpen:
		case TokenKind::Func:
			return true;
		default:
			return false;
	}
}

// Whether the word `match` at the cursor begins a statement, not an expression
// about something of that name (spec 01 §1.3.1): the line ends in the colon
// before the branches. Without the colon, a statement cut short: a block comes
// next, or what follows the word goes on with no expression.
bool Parser::at_match_statement() const {
	const TokenKind next = peek(1);
	TokenIndex last = cursor_;
	TokenIndex token = tokens().next_syntax(cursor_);
	for (uint32_t open = 0;; token = tokens().next_syntax(token)) {
		const TokenKind kind = tokens().kind(token);
		if (kind == TokenKind::EndOfFile || (open == 0 && (is_layout(kind) || kind == TokenKind::Semicolon || is_closing(kind)))) {
			break;
		}
		if (open == 0 && (kind == TokenKind::Equal || compound_operator(kind) != TokenKind::EndOfFile)) {
			return false;
		}
		open += is_opening(kind);
		open -= is_closing(kind);
		last = token;
	}
	const bool block = tokens().kind(token) == TokenKind::Newline && tokens().kind(tokens().next_syntax(token)) == TokenKind::Indent;
	return tokens().kind(last) == TokenKind::Colon || block || !continues_name(next, peek(2));
}

// A statement where a match expects a pattern (old parser.cpp:1157-1162).
bool Parser::begins_statement_only() const {
	switch (peek()) {
		case TokenKind::Return:
		case TokenKind::If:
		case TokenKind::While:
		case TokenKind::For:
		case TokenKind::Pass:
		case TokenKind::Break:
		case TokenKind::Breakpoint:
		case TokenKind::Continue:
		case TokenKind::Const:
		case TokenKind::Assert:
			return true;
		default:
			// `match when x:` is a name with a guard.
			return at_word("match") && !continues_name(peek(1), peek(2)) && !(tokens().is_word(ahead(1), "when") && begins_expression(peek(2)));
	}
}

// Where the line break is a gap between two tokens, brackets around the lambda
// being open. Brackets that the body opens hold what lines they hold.
TokenIndex Parser::end_of_line_body(TokenIndex p_from) const {
	uint32_t open = 0;
	for (TokenIndex token = p_from;; token = tokens().next_syntax(token)) {
		const TokenKind kind = tokens().kind(token);
		if (is_layout(kind)) {
			return NO_TOKEN;
		}
		if (open == 0 && token != p_from && joined(token)) {
			return token;
		}
		if (is_opening(kind)) {
			open++;
		} else if (is_closing(kind) && open-- == 0) {
			return NO_TOKEN;
		}
	}
}

/* Recovery */

// `p_related` is the first of two things, or the other `if` that could take an
// `else`.
void Parser::error(base::Span p_span, std::string p_message, const char *p_code, TokenIndex p_related) {
	std::vector<base::Related> related;
	if (p_related != NO_TOKEN) {
		related.push_back({ { file_, tokens().source().fingerprint(), tokens().span(p_related) }, p_code == code::DANGLING_ELSE ? "This is one of them." : "The first one is here." });
	}
	(void)sink_.error({ file_, tokens().source().fingerprint(), p_span }, std::move(p_message), std::move(related), p_code);
}

void Parser::report(TokenIndex p_token, std::string p_message, const char *p_code, TokenIndex p_related) {
	if (!line_failed_) {
		// The line of a lambda's body ends after its last token.
		error(p_token == line_end_ ? base::Span{ tokens().end(last_), tokens().end(last_) } : tokens().span(p_token), std::move(p_message), p_code, p_related);
	}
}

void Parser::fail(TokenIndex p_token, std::string p_message, const char *p_code, TokenIndex p_related) {
	report(p_token, std::move(p_message), p_code, p_related);
	line_failed_ = true;
	skip_line();
}

bool Parser::comma() {
	if (match(TokenKind::Comma)) {
		return true;
	}
	if (!line_failed_ && begins_expression(peek())) {
		const uint32_t end = tokens().end(last_);
		error({ end, end }, "Missing \",\".");
		line_failed_ = true;
		skip_line();
	}
	return false;
}

void Parser::skip_line() {
	const Start skipped = start();
	while (!at_line_end() && skip_step()) {
	}
	finish_or_drop(skipped, NodeKind::Error);
}

bool Parser::skip_step() {
	// The line ended with the block of a lambda. The statement around it ends
	// there; stopping is bounded so that recovery always moves on.
	if (after_block() && block_end_stops_ < 8) {
		block_end_stops_++;
		line_failed_ = false;
		return false;
	}
	// Inside brackets the line ends at the next line break, where the lexer
	// takes them as closed when the parser asks for it and runs again. Each
	// run asks at a line break that no earlier run asked at, so the runs are
	// at most one more than the line breaks.
	if (unclosed_ && joined(cursor_)) {
		const uint32_t offset = line_break(tokens().previous_syntax(cursor_), cursor_);
		if (!std::binary_search(resets_.begin(), resets_.end(), offset)) {
			reset_ = offset;
			// This run's tree is dropped; what is left goes into the node at hand
			// so that every production around it ends.
			line_end_ = NO_TOKEN;
			while (!at_kind(TokenKind::EndOfFile)) {
				advance();
			}
			line_failed_ = true;
			return false;
		}
	}
	advance();
	return true;
}

// Whether the token begins a line that the lexer joined to the one before,
// because brackets were open.
bool Parser::joined(TokenIndex p_token) const {
	const TokenIndex previous = tokens().previous_syntax(p_token);
	return previous != NO_TOKEN && !is_layout(tokens().kind(previous)) && line_break(previous, p_token) != NO_OFFSET;
}

// The first line break between two tokens that no backslash continues.
uint32_t Parser::line_break(TokenIndex p_previous, TokenIndex p_next) const {
	const std::string_view text = tokens().source().text();
	const uint32_t from = tokens().end(p_previous);
	for (uint32_t i = from; i < tokens().offset(p_next); i++) {
		if (text[i] != '\n') {
			continue;
		}
		const uint32_t end = i > from && text[i - 1] == '\r' ? i - 1 : i;
		bool continued = false;
		for (TokenIndex token = p_previous + 1; token < p_next; token++) {
			continued = continued || (tokens().kind(token) == TokenKind::LineContinuation && tokens().end(token) == end);
		}
		if (!continued) {
			return i;
		}
	}
	return NO_OFFSET;
}

void Parser::drop_diagnostics_from(size_t p_count) {
	std::vector<base::Diagnostic> kept = sink_.take();
	kept.resize(std::min(kept.size(), p_count));
	for (base::Diagnostic &diagnostic : kept) {
		sink_.report(std::move(diagnostic));
	}
}

/* Levels */

Parser::Level::Level(Parser &p_parser, uint32_t p_levels) :
		parser_(p_parser), levels_(p_levels), too_deep_(false) {
	parser_.level_ += levels_;
	parser_.deepest_ = std::max(parser_.deepest_, parser_.level_);
	too_deep_ = parser_.level_ > LIMIT || parser_.builder_.open_depth() + TREE_MARGIN > MAX_TREE_DEPTH;
}

Parser::Level::~Level() {
	parser_.lower_level(parser_.level_ - levels_);
}

// Back out to a level: past two levels out from where nesting was reported,
// the structure it was reported for has ended (old parser.cpp:94-99).
void Parser::lower_level(uint32_t p_level) {
	level_ = p_level;
	if (reported_level_ != 0 && (level_ == 0 || level_ + 2 <= reported_level_)) {
		reported_level_ = 0;
	}
}

// A chain that goes on flat past the limit brings its later parts back to a
// shallower level while it lasts, which lower_level() would take for the end
// of the structure: the report, wherever in the chain it was made, then holds
// until the construct at `p_level` that holds the chain ends.
void Parser::hold_report(uint32_t p_level) {
	if (reported_level_ != 0) {
		reported_level_ = std::min(reported_level_, p_level + 1);
	}
}

void Parser::too_deep_error(TokenIndex p_token) {
	if (!line_failed_ && reported_level_ == 0) {
		error(tokens().span(p_token), "Code nested more than " + std::to_string(LIMIT) + " levels deep would overflow the compiler's stack; split it up, as into variables or functions.", code::NESTING);
		reported_level_ = std::max<uint32_t>(level_, 1);
	}
}

bool Parser::chain_link(uint32_t &r_chain_depth) {
	if (r_chain_depth + 1 > LIMIT) {
		too_deep_error(cursor_);
		return false;
	}
	r_chain_depth++;
	return true;
}

// An expression, a type or a pattern past the limit: up to its closing
// bracket, after which the line goes on, or else to the end of the line.
TreeBuilder::Done Parser::skip_too_deep() {
	too_deep_error(cursor_);
	if (at_line_end()) {
		return builder_.missing();
	}
	const Start skipped = start();
	bool closed = false;
	bool stopped = false;
	if (is_opening(peek())) {
		uint32_t open = 0;
		while (!at_line_end()) {
			const TokenKind kind = peek();
			if (!skip_step()) {
				stopped = true;
				break;
			}
			if (is_opening(kind)) {
				open++;
			} else if (is_closing(kind) && --open == 0) {
				closed = true;
				break;
			}
		}
	} else {
		while (!at_line_end()) {
			if (!skip_step()) {
				stopped = true;
				break;
			}
		}
	}
	if (!closed && !stopped) {
		line_failed_ = true;
	}
	return finish_or_missing(skipped, NodeKind::TooDeep);
}

// A statement, an inner class or a stray block past the limit, after its
// error: the rest of its line and the block under it (old skip_line() and
// skip_block(), parser.cpp:149-160).
TreeBuilder::Done Parser::take_too_deep_block() {
	const Start skipped = start();
	bool stopped = false;
	while (!at_line_end()) {
		if (!skip_step()) {
			stopped = true;
			break;
		}
	}
	if (!stopped) {
		line_failed_ = true;
		if (at_kind(TokenKind::Newline) && peek(1) == TokenKind::Indent) {
			advance();
		}
		if (at_kind(TokenKind::Indent)) {
			int open = 0;
			do {
				const TokenKind kind = tokens().kind(advance());
				open += kind == TokenKind::Indent ? 1 : (kind == TokenKind::Dedent ? -1 : 0);
			} while (open > 0 && !at_kind(TokenKind::EndOfFile));
		}
	}
	return finish_or_missing(skipped, NodeKind::TooDeep);
}

/* Statements and blocks */

void Parser::end_of_statement() {
	if (inline_lambdas_ > 0) {
		semicolon_ = match(TokenKind::Semicolon) && !ends_inline();
		if (!semicolon_ && !ends_inline() && !after_block()) {
			fail(cursor_, found("the end of the lambda", peek()));
		}
		return;
	}
	if (after_block()) {
		block_end_ = NO_TOKEN;
		return;
	}
	// `a = 1; b = 2`: the next statement follows on the same line.
	semicolon_ = match(TokenKind::Semicolon) && !at_kind(TokenKind::Newline) && !at_kind(TokenKind::Dedent) && !at_kind(TokenKind::EndOfFile);
	if (semicolon_) {
		return;
	}
	if (!at_kind(TokenKind::Dedent) && !at_kind(TokenKind::EndOfFile)) {
		expect(TokenKind::Newline, "a line break");
	}
}

// After the colon of a declaration with a block of its own: the line break
// and the indent, false without them.
bool Parser::open_block(const char *p_what) {
	if (!at_kind(TokenKind::Newline)) {
		fail(cursor_, found("a line break", peek()));
	}
	if (!match(TokenKind::Newline)) {
		return false;
	}
	if (match(TokenKind::Indent)) {
		return true;
	}
	if (!previous_line_failed_) {
		missing_block(p_what);
	}
	return false;
}

// At the colon, as GDScript reports it after the line break
// (modules/gdscript/gdscript_parser.cpp:238-240, 610, 1956), so that the
// error is that of the declaration or statement without its block.
void Parser::missing_block(const char *p_what) {
	report(last_, found(p_what, peek()));
	// The rest of a lambda's lines is not read as what follows the lambda.
	line_failed_ = line_failed_ || cursor_ == line_end_;
}

// After a colon: the statements on the same line, which semicolons separate,
// or an indented block, as in GDScript
// (modules/gdscript/gdscript_parser.cpp:1966-2010; ed1daf0). The block owns
// the line break that ends its last line.
TreeBuilder::Done Parser::block(bool p_if) {
	const uint32_t around = open_ifs_;
	open_ifs_ = at_kind(TokenKind::Newline) ? 0 : around + p_if;
	const TreeBuilder::Done done = block_body();
	open_ifs_ = around;
	return done;
}

// A string or a region of ignored warnings alone is no body (spec 01 §1.4.1
// item 2).
TreeBuilder::Done Parser::function_body() {
	const uint32_t before = statements_;
	const TokenIndex note = std::exchange(note_, NO_TOKEN);
	const TreeBuilder::Done done = block();
	if (statements_ == before && note_ != NO_TOKEN) {
		error(tokens().span(note_), "This function has only a comment for its body; write `pass` when it does nothing.");
	}
	note_ = note;
	// What runs in a lambda does nothing for the function around it.
	statements_ = before;
	return done;
}

TreeBuilder::Done Parser::block_body() {
	const Start body = start();
	if (!at_kind(TokenKind::Newline)) {
		if (at_line_end()) {
			// Only where recovery left the cursor at an indent, a dedent or the
			// end, which no statement begins at.
			fail(cursor_, found("an expression", peek()));
			return finish_or_missing(body, NodeKind::Block);
		}
		do {
			semicolon_ = false;
			while (at_kind(TokenKind::At) && text_ahead(1) == "warning_ignore") {
				lone_annotation(true, true);
			}
			statement();
		} while (!line_failed_ && semicolon_);
		semicolon_ = false;
		return finish_or_missing(body, NodeKind::Block);
	}
	advance();
	if (!at_kind(TokenKind::Indent)) {
		// A line that failed may have lost the colon that wanted a block.
		if (!previous_line_failed_) {
			missing_block("an indented block");
		}
		// The end of a lambda's line is no token to take.
		return finish_or_missing(body, NodeKind::Block);
	}
	advance();
	statements();
	match(TokenKind::Dedent);
	// A statement that failed may not have reached the end of its line.
	semicolon_ = false;
	return finish(body, NodeKind::Block);
}

void Parser::statements() {
	while (!at_kind(TokenKind::Dedent) && !at_kind(TokenKind::EndOfFile)) {
		const TokenIndex before = cursor_;
		if (at_kind(TokenKind::Indent)) {
			const Level level(*this);
			if (level.too_deep()) {
				too_deep_error(cursor_);
				take_too_deep_block();
			} else {
				stray_block();
			}
		} else if (at_kind(TokenKind::At)) {
			lone_annotation(true);
		} else if (!match(TokenKind::Newline)) {
			statement();
		}
		make_progress(before);
	}
}

// An indented block that nothing opens, whose statements are kept for the
// tools: an Error node around the Block. After a line that failed it is a
// consequence of that error, and its own errors are not reported.
TreeBuilder::Done Parser::stray_block() {
	const bool quiet = previous_line_failed_;
	const size_t reported = sink_.diagnostics().size();
	const Start error = start();
	const Start body = start();
	if (!quiet) {
		report(cursor_, "Unexpected indentation.", code::INDENT);
	}
	advance();
	statements();
	match(TokenKind::Dedent);
	finish(body, NodeKind::Block);
	if (quiet) {
		drop_diagnostics_from(reported);
	}
	return finish(error, NodeKind::Error);
}

TreeBuilder::Done Parser::statement() {
	const Level level(*this);
	if (level.too_deep()) {
		too_deep_error(cursor_);
		return take_too_deep_block();
	}
	if (at_kind(TokenKind::String) && (is_layout(peek(1)) || peek(1) == TokenKind::Semicolon || peek(1) == TokenKind::Comma || is_closing(peek(1)))) {
		note_ = std::min(note_, cursor_);
	} else {
		statements_++;
	}
	if (at_word("match") && at_match_statement()) {
		return match_statement();
	}
	const Start node = start();
	TreeBuilder::Done done;
	switch (peek()) {
		case TokenKind::Var:
		case TokenKind::Const: {
			const bool is_const = tokens().kind(advance()) == TokenKind::Const;
			uint8_t slots = 0;
			uint8_t attrs = 0;
			expect_name(is_const ? "a constant name" : "a variable name");
			if (match(TokenKind::Colon)) {
				if (at_kind(TokenKind::Equal)) {
					attrs |= attr::INFERRED;
				} else {
					type();
					slots |= bit(slot::Var::Type);
				}
			}
			if (is_const) {
				expect(TokenKind::Equal, "\"=\"");
				expression();
				slots |= bit(slot::Var::Initializer);
			} else if (match(TokenKind::Equal)) {
				expression();
				slots |= bit(slot::Var::Initializer);
			}
			done = finish(node, is_const ? NodeKind::ConstDecl : NodeKind::VarDecl, slots, attrs);
			end_of_statement();
			return done;
		}
		case TokenKind::If:
			return if_statement(node);
		case TokenKind::While:
			advance();
			expression();
			expect(TokenKind::Colon, "\":\"");
			block();
			return finish(node, NodeKind::WhileStmt, bit(slot::Branch::Condition) | bit(slot::Branch::Body));
		case TokenKind::For: {
			advance();
			uint8_t slots = bit(slot::For::Iterable) | bit(slot::For::Body);
			expect_name("a variable name");
			if (match(TokenKind::Colon)) {
				type();
				slots |= bit(slot::For::Type);
			}
			expect(TokenKind::In, "\"in\"");
			expression();
			expect(TokenKind::Colon, "\":\"");
			block();
			return finish(node, NodeKind::ForStmt, slots);
		}
		case TokenKind::Return: {
			advance();
			uint8_t slots = 0;
			if (!at_line_end() && !at_kind(TokenKind::Semicolon) && !(inline_lambdas_ > 0 && ends_inline())) {
				expression();
				slots = bit(slot::Single::Value);
			}
			done = finish(node, NodeKind::ReturnStmt, slots);
			end_of_statement();
			return done;
		}
		case TokenKind::Assert:
			advance();
			expect(TokenKind::ParenOpen, "\"(\"");
			expression();
			if (match(TokenKind::Comma) && !at_kind(TokenKind::ParenClose)) {
				expression();
				match(TokenKind::Comma);
			}
			expect(TokenKind::ParenClose, "\")\"");
			done = finish(node, NodeKind::AssertStmt);
			end_of_statement();
			return done;
		case TokenKind::Pass:
		case TokenKind::Break:
		case TokenKind::Breakpoint:
		case TokenKind::Continue: {
			const TokenKind keyword = tokens().kind(advance());
			const NodeKind kind = keyword == TokenKind::Pass ? NodeKind::PassStmt : (keyword == TokenKind::Break ? NodeKind::BreakStmt : (keyword == TokenKind::Breakpoint ? NodeKind::BreakpointStmt : NodeKind::ContinueStmt));
			done = finish(node, kind);
			end_of_statement();
			return done;
		}
		default:
			break;
	}

	expression_or_target();
	// Only right after a lambda's block, where recovery stops without taking
	// the token it fails at (skip_step()), does it take nothing.
	if (!took(node)) {
		make_progress(cursor_);
	}
	const TokenKind op = peek();
	if (op == TokenKind::Equal || compound_operator(op) != TokenKind::EndOfFile) {
		advance();
		expression();
		done = finish(node, NodeKind::AssignStmt, bit(slot::Assign::Target) | bit(slot::Assign::Value));
	} else {
		done = finish(node, NodeKind::ExprStmt, bit(slot::Single::Value));
	}
	end_of_statement();
	return done;
}

// `if c:`, then each `elif` and an `else`. The branches are one list, which
// adds no tree depth however long it is. For spec §2.7 each `elif` is one
// level deeper than the branch before it, as the old parser nested it
// (parser.cpp:1082-1105), and the `else` as deep as the last: the parts of the
// k-th `elif` are k levels deeper than those of the `if`. Where they would
// pass the limit, which the old parser reported at the condition, the chain
// is reported there once and goes on flat, its later branches parsed whole as
// the ternary chain's are (parser_expr.cpp).
TreeBuilder::Done Parser::if_statement(const Start &p_node) {
	const uint32_t outer = level_;
	const TokenIndex keyword = cursor_;
	const auto branch = [&](bool p_elif, uint32_t &r_depth, bool &r_past) {
		const Start node = start();
		advance();
		if (p_elif) {
			// Reported as of the level of the parts of the `if`, so that the
			// report holds for the rest of the chain and ends with the statement.
			level_ = outer + 1;
			r_past = !chain_link(r_depth) || r_past;
			if (r_past) {
				hold_report(outer);
			}
			level_ = r_past ? outer + 1 : r_depth - 1;
			deepest_ = std::max(deepest_, level_);
		}
		expression();
		expect(TokenKind::Colon, "\":\"");
		block(true);
		finish(node, NodeKind::IfBranch, bit(slot::Branch::Condition) | bit(slot::Branch::Body));
	};
	uint32_t depth = outer + 1;
	bool past = false;
	branch(false, depth, past);
	// By its indentation the branch is the outer `if`'s, in GDScript this one's.
	if (open_ifs_ > 0 && (at_kind(TokenKind::Elif) || at_kind(TokenKind::Else))) {
		report(cursor_, std::string(token_name(peek())) + " could belong to either \"if\" before it; write the one-line body as an indented block.", code::DANGLING_ELSE, keyword);
	}
	while (at_kind(TokenKind::Elif)) {
		branch(true, depth, past);
	}
	if (at_kind(TokenKind::Else)) {
		const Start node = start();
		advance();
		expect(TokenKind::Colon, "\":\"");
		block();
		finish(node, NodeKind::ElseBranch, bit(slot::Else::Body));
	}
	lower_level(outer);
	return finish(p_node, NodeKind::IfStmt);
}

// `match value:` and its branches (spec §5.6). The List of branches owns the
// layout tokens of their block.
TreeBuilder::Done Parser::match_statement() {
	const Start node = start();
	advance();
	expression();
	expect(TokenKind::Colon, "\":\"");
	const Start branches = start();
	if (open_block("an indented block of patterns")) {
		while (!at_kind(TokenKind::Dedent) && !at_kind(TokenKind::EndOfFile)) {
			const TokenIndex before = cursor_;
			if (at_kind(TokenKind::Indent)) {
				// The statements of a block without patterns.
				stray_block();
			} else if (begins_statement_only()) {
				// So is a statement where a pattern should be.
				const Start error = start();
				report(cursor_, found("a pattern", peek()));
				statement();
				finish(error, NodeKind::Error);
			} else {
				match_branch();
			}
			make_progress(before);
		}
		match(TokenKind::Dedent);
	}
	finish_or_missing(branches, NodeKind::List);
	return finish(node, NodeKind::MatchStmt, bit(slot::Match::Subject) | bit(slot::Match::Branches));
}

// A branch: its patterns, a `when` guard and a block. A line whose only
// pattern is a value or a call of values and that ends without a colon is a
// statement where a pattern should be, as when a line cut short leaves the
// first line of a branch's body there: it is kept as a statement, in an Error
// node with the block under it (old parser.cpp:1124-1146, with pattern_call(),
// ast.h:522-543). A value is told from a pattern after it is parsed, a call
// before, by its tokens, as a call and a constructor pattern make different
// nodes.
void Parser::match_branch() {
	const Start whole = start();
	const Start node = start();
	const Start patterns = start();
	bool statement_line = false;
	const bool value = !at_word("_") && !at_kind(TokenKind::Var) && !at_kind(TokenKind::BracketOpen) && !at_kind(TokenKind::BraceOpen) && !calls(cursor_);
	if (value || call_line()) {
		// The pattern's level, then its expression's, as pattern() counts them.
		const Level level(*this);
		if (level.too_deep()) {
			skip_too_deep();
		} else if (line_failed_ || at_line_end() || after_block()) {
			expression();
		} else {
			const Start part = start();
			expression();
			statement_line = !line_failed_ && at_kind(TokenKind::Newline);
			finish(part, statement_line ? NodeKind::ExprStmt : NodeKind::ValuePattern, bit(slot::Single::Value));
		}
	} else {
		pattern();
	}
	if (statement_line) {
		builder_.abandon(patterns.marker);
		builder_.abandon(node.marker);
		expect(TokenKind::Colon, "\":\"");
		block();
		finish(whole, NodeKind::Error);
		return;
	}
	builder_.abandon(whole.marker);
	while (match(TokenKind::Comma)) {
		pattern();
	}
	// Where the patterns took no token (a branch begun at a line break that a
	// failed line left, as the old parser began one), their only node is the
	// Missing one the first pattern gave, which then fills the slot itself.
	if (took(patterns)) {
		finish(patterns, NodeKind::List);
	} else {
		builder_.abandon(patterns.marker);
	}
	uint8_t slots = bit(slot::MatchBranch::Patterns) | bit(slot::MatchBranch::Body);
	if (at_word("when")) {
		advance();
		expression();
		slots |= bit(slot::MatchBranch::Guard);
	}
	expect(TokenKind::Colon, "\":\"");
	block();
	finish(node, NodeKind::MatchBranch, slots);
}

// Whether `A.B[T](` begins at `p_token`: a constructor pattern or a call.
bool Parser::calls(TokenIndex p_token) const {
	if (tokens().kind(p_token) != TokenKind::Identifier) {
		return false;
	}
	const TokenIndex end = after_type_path(tokens(), p_token);
	return end != NO_TOKEN && tokens().kind(end) == TokenKind::ParenOpen;
}

// Whether the line at the cursor is `A.B(...)` and nothing after it, each
// argument a value: no `_`, `var`, array or dictionary pattern, `..`, field
// `name =` or constructor, which pattern_call() refused (ast.h:522-543).
bool Parser::call_line() const {
	if (!calls(cursor_)) {
		return false;
	}
	TokenIndex token = after_type_path(tokens(), cursor_);
	uint32_t depth = 0;
	bool argument = true;
	while (true) {
		token = tokens().next_syntax(token);
		const TokenKind kind = tokens().kind(token);
		if (is_layout(kind)) {
			return false;
		}
		if (depth == 0 && argument) {
			const TokenKind after = tokens().kind(tokens().next_syntax(token));
			if (kind == TokenKind::Var || kind == TokenKind::BracketOpen || kind == TokenKind::BraceOpen || tokens().is_word(token, "_") || kind == TokenKind::PeriodPeriod || (kind == TokenKind::Identifier && (after == TokenKind::Equal || calls(token)))) {
				return false;
			}
		}
		argument = false;
		if (is_opening(kind)) {
			depth++;
		} else if (is_closing(kind)) {
			if (depth == 0) {
				break;
			}
			depth--;
		} else if (kind == TokenKind::Comma && depth == 0) {
			argument = true;
		}
	}
	return tokens().kind(tokens().next_syntax(token)) == TokenKind::Newline;
}

/* Annotations */

// `@name` or `@name(args)`, at the "@": an Annotation node, or an Error node
// after a syntax error, which drops it (old parser.cpp:1914-1940). Its
// arguments are its children, as in cst.h, not a CallLink.
TreeBuilder::Done Parser::annotation(TokenIndex &r_name) {
	const Start node = start();
	advance();
	r_name = cursor_;
	if (!expect(TokenKind::Identifier, "an annotation name")) {
		return finish(node, NodeKind::Error);
	}
	const std::string_view name = tokens().text(r_name);
	const bool type_argument = name == "owner" || name == "parent";
	if (!at_kind(TokenKind::ParenOpen)) {
		if (type_argument || name == "icon" || is_group_annotation(name) || is_warning_region(name)) {
			expect(TokenKind::ParenOpen, "\"(\"");
			return finish(node, NodeKind::Error);
		}
		return finish(node, NodeKind::Annotation);
	}
	advance();
	bool named = false;
	while (!line_failed_ && !at_kind(TokenKind::ParenClose)) {
		if (at_kind(TokenKind::Identifier) && peek(1) == TokenKind::Equal) {
			named = true;
			const Start argument = start();
			advance();
			advance();
			expression();
			finish(argument, NodeKind::NamedArg, bit(slot::Single::Value));
		} else if (type_argument) {
			const Start operand = start();
			type();
			if (took(operand)) {
				finish(operand, NodeKind::TypeOperand, bit(slot::Single::Value));
			} else {
				builder_.abandon(operand.marker);
			}
		} else {
			annotation_argument();
		}
		if (!comma()) {
			break;
		}
	}
	expect(TokenKind::ParenClose, "\")\"");
	if (line_failed_) {
		return finish(node, NodeKind::Error);
	}
	if (named) {
		fail(r_name, "An annotation takes its arguments by position.");
		return finish(node, NodeKind::Error);
	}
	return finish(node, NodeKind::Annotation, 0, attr::PARENS);
}

// An annotation on a line of its own, an item of the Block or class body it
// stands in: before a statement only @warning_ignore, which applies to the
// statement after it, and the regions it opens and closes
// (modules/gdscript/gdscript_parser.cpp:2124-2134); among class items those
// and the export groups (old parser.cpp:1944-1961, 1974-1984).
void Parser::lone_annotation(bool p_statement, bool p_inline) {
	const Start whole = start();
	TokenIndex name = NO_TOKEN;
	if (annotation(name).kind == NodeKind::Error) {
		builder_.abandon(whole.marker);
		return;
	}
	const std::string_view text = tokens().text(name);
	if (p_statement && !is_warning_region(text) && text != "warning_ignore") {
		fail(name, "A statement takes only @warning_ignore.", code::MISPLACED);
		finish(whole, NodeKind::Error);
		return;
	}
	builder_.abandon(whole.marker);
	if (text != "warning_ignore") {
		note_ = std::min(note_, tokens().previous_syntax(name));
		end_of_statement();
		return;
	}
	if (!p_inline) {
		match(TokenKind::Newline);
	}
	if (p_statement && at_line_end() && !line_failed_) {
		error(tokens().span(name), "@warning_ignore is for the statement after it, and none follows.");
	}
}

// The annotations before a member, by the old checks (parser.cpp:1965-2010),
// in the order they are made. A List, or no node where the member is dropped,
// as the old parser drops it: after an error (the line failed) or before an
// annotation that stands alone (an export group or a warning region), whose
// annotations before it stay items of the class. Which declaration takes which
// annotation is a rule of spec 02 §2.5, not of the grammar.
TreeBuilder::Done Parser::annotations(Members p_members) {
	annotated_.clear();
	const Start list = start();
	while (at_kind(TokenKind::At)) {
		const std::string_view name = text_ahead(1);
		if (is_group_annotation(name) || is_warning_region(name)) {
			// @warning_ignore is then for the member after the region's line.
			if (took(list) && (is_group_annotation(name) || !annotated_.empty())) {
				report(ahead(1), "@" + std::string(name) + " stands alone, so no annotation comes before it.", code::MISPLACED);
			}
			break;
		}
		TokenIndex name_token = NO_TOKEN;
		if (annotation(name_token).kind == NodeKind::Error) {
			break;
		}
		if (name == "warning_ignore") {
			match(TokenKind::Newline);
			continue;
		}
		if (p_members == Members::Interface ? name != "readonly" : p_members == Members::Struct) {
			fail(name_token, p_members == Members::Interface ? "An interface property takes only @readonly." : "A struct's member takes only @warning_ignore.", code::ANNOTATION);
			break;
		}
		if (name == "readonly" && p_members == Members::Class) {
			fail(name_token, "@readonly is only for interface properties.", code::ANNOTATION);
			break;
		}
		if (name != "abstract" && is_class_annotation(name)) {
			fail(name_token, "@" + std::string(name) + (inner_classes_ == 0 ? " belongs to the class header, before the members." : " belongs to the file's class."), code::ANNOTATION);
			break;
		}
		// Later stages know the members of the @export family.
		if (name != "readonly" && !starts_with(name, "export") && !is_member_annotation(name)) {
			fail(name_token, "The annotation @" + std::string(name) + " is not supported yet.", code::UNDECLARED);
			break;
		}
		annotated_.push_back(name_token);
		match(TokenKind::Newline);
	}
	if (line_failed_ || at_kind(TokenKind::At) || !took(list)) {
		builder_.abandon(list.marker);
		return {};
	}
	return finish(list, NodeKind::List);
}

// Whether @abstract at the start of the file is that of the function or class
// right after it, which no other annotation comes between (spec 01 §1.4.1
// item 1).
bool Parser::abstract_is_members() const {
	TokenIndex token = ahead(2);
	while (tokens().kind(token) == TokenKind::Newline) {
		token = tokens().next_syntax(token);
	}
	if (tokens().is_word(token, "pub")) {
		token = tokens().next_syntax(token);
	}
	if (tokens().kind(token) == TokenKind::Class) {
		return true;
	}
	if (tokens().kind(token) == TokenKind::Static) {
		token = tokens().next_syntax(token);
	}
	if (tokens().is_word(token, "async")) {
		token = tokens().next_syntax(token);
	}
	return tokens().kind(token) == TokenKind::Func;
}

// Whether @warning_ignore at the cursor stands before the class's header: it
// does when class_name, extends or an annotation only a class takes comes
// before any member, as in GDScript (modules/gdscript/gdscript_parser.cpp:715-754,
// 776-811); otherwise it is the member's after it.
bool Parser::annotation_heads_class() const {
	const auto next = [&](TokenIndex p_token) {
		return tokens().kind(p_token) == TokenKind::EndOfFile ? p_token : tokens().next_syntax(p_token);
	};
	TokenIndex token = cursor_;
	while (true) {
		const TokenKind kind = tokens().kind(token);
		if (kind == TokenKind::Newline) {
			token = next(token);
			continue;
		}
		if (kind != TokenKind::At) {
			return kind == TokenKind::ClassName || kind == TokenKind::Extends || kind == TokenKind::EndOfFile;
		}
		const TokenIndex name = next(token);
		const std::string_view text = tokens().text(name);
		if (text == "tool" || text == "icon" || text == "static_unload") {
			return true;
		}
		token = next(name);
		for (int depth = 0; tokens().kind(token) == TokenKind::ParenOpen || depth > 0; token = next(token)) {
			if (tokens().kind(token) == TokenKind::EndOfFile) {
				return false;
			}
			if (tokens().kind(token) == TokenKind::ParenOpen) {
				depth++;
			} else if (tokens().kind(token) == TokenKind::ParenClose) {
				depth--;
			}
		}
	}
}

// An annotation of the file's class, before its members (spec 02 §2.5): an
// Annotation item of the File. A second of the same is reported, and the first
// is the class's. The editor's icon of the class, which the runtime reads from
// the header, is a string literal, as in GDScript
// (modules/gdscript/gdscript_parser.cpp:4422-4440, 4465-4473).
void Parser::class_annotation(FileHeader &r_header) {
	const Start whole = start();
	TokenIndex name = NO_TOKEN;
	if (annotation(name).kind == NodeKind::Error) {
		builder_.abandon(whole.marker);
		return;
	}
	const std::string_view text = tokens().text(name);
	TokenIndex *const seen = text == "abstract" ? &r_header.abstract : (text == "tool" ? &r_header.tool : (text == "icon" ? &r_header.icon : (text == "owner" ? &r_header.owner : (text == "parent" ? &r_header.parent : nullptr))));
	if (seen && *seen != NO_TOKEN) {
		report(name, "The class already has @" + std::string(text) + ".", code::ANNOTATION, *seen);
		// Later stages take the only type there is.
		finish(whole, NodeKind::Error);
		match(TokenKind::Newline);
		return;
	}
	if (seen) {
		*seen = name;
	}
	if (text == "icon") {
		const TokenIndex path = tokens().next_syntax(tokens().next_syntax(name));
		TokenIndex end = tokens().next_syntax(path);
		if (tokens().kind(end) == TokenKind::Comma) {
			end = tokens().next_syntax(end);
		}
		if (tokens().kind(path) != TokenKind::String || tokens().kind(end) != TokenKind::ParenClose || string_value(tokens(), path).empty()) {
			report(path, "@icon takes the path to the icon.", code::ANNOTATION);
		}
	}
	builder_.abandon(whole.marker);
	match(TokenKind::Newline);
}

/* Classes */

// `class_name A[T]` (where `r_file` is the header of the file's class),
// `extends Base` or `implements A, B` at the cursor, false without one. The
// base is a type path or a script's path. Each stands once, `implements` last
// (spec 01 §1.4.1). A second is dropped as an Error; so is what comes after
// `implements` where `p_drop`, as in the line of an inner class, whose slots
// have the order of the source.
bool Parser::head_clause(FileHeader *r_file, bool p_drop) {
	const bool names = r_file && at_kind(TokenKind::ClassName);
	const bool extends = at_kind(TokenKind::Extends);
	if (!names && !extends && !at_word("implements")) {
		return false;
	}
	const Start clause = start();
	const TokenIndex keyword = advance();
	TokenIndex &seen = names ? r_file->class_name : (extends ? class_->extends : class_->implements);
	if (seen != NO_TOKEN) {
		fail(keyword, names ? "The class already has a name." : (extends ? "The class already has a base class." : "The class already names the interfaces it implements."), code::TWICE, seen);
		finish(clause, NodeKind::Error);
		return true;
	}
	seen = keyword;
	const bool late = (names || extends) && class_->implements != NO_TOKEN;
	if (late) {
		report(keyword, "\"" + std::string(tokens().text(keyword)) + "\" comes before \"implements\".", code::MISPLACED);
	}
	NodeKind kind = NodeKind::ImplementsClause;
	uint8_t slots = 0;
	if (names) {
		kind = NodeKind::ClassNameClause;
		expect_name("a class name");
		slots = type_params() ? bit(slot::ClassName::TypeParams) : 0;
	} else if (extends) {
		kind = NodeKind::ExtendsClause;
		slots = bit(slot::Extends::Target);
		if (at_kind(TokenKind::String)) {
			const Start path = start();
			advance();
			finish(path, NodeKind::Literal);
		} else if (at_kind(TokenKind::Identifier)) {
			type_path();
		} else {
			expect(TokenKind::Identifier, "a base class name or script path");
			builder_.missing();
		}
	} else {
		do {
			type();
		} while (match(TokenKind::Comma));
	}
	if (late && p_drop) {
		finish(clause, NodeKind::Error);
	} else {
		finish(clause, kind, slots);
	}
	return true;
}

// What may stand in any body of members beside the declarations: a line break
// that an item left, a block that nothing opens, `pass`, a string on a line of
// its own, which is a comment as in GDScript
// (modules/gdscript/gdscript_parser.cpp:798-806, 1182-1190), and a directive.
bool Parser::plain_member(Members p_members) {
	if (match(TokenKind::Newline)) {
		return true;
	}
	if (at_kind(TokenKind::Indent)) {
		stray_block();
		return true;
	}
	if (at_kind(TokenKind::Pass)) {
		const Start pass = start();
		advance();
		finish(pass, NodeKind::PassStmt);
		end_of_statement();
		return true;
	}
	if (at_kind(TokenKind::String) && p_members != Members::Interface) {
		const Start comment = start();
		advance();
		finish(comment, NodeKind::CommentString);
		if (!at_line_end()) {
			fail(cursor_, "Expected a line break after a comment string.");
		}
		return true;
	}
	if (at_kind(TokenKind::At) && (is_group_annotation(text_ahead(1)) || is_warning_region(text_ahead(1)))) {
		if (p_members != Members::Class && is_group_annotation(text_ahead(1))) {
			const Start dropped = start();
			advance();
			fail(cursor_, "@" + std::string(tokens().text(cursor_)) + " stands among the members of a class.", code::MISPLACED);
			finish(dropped, NodeKind::Error);
			end_of_statement();
		} else {
			lone_annotation(false);
		}
		return true;
	}
	return false;
}

TreeBuilder::Done Parser::class_items(bool p_file) {
	const Start node = start();
	const auto misplaced = [&]() {
		fail(cursor_, "\"" + std::string(tokens().text(cursor_)) + "\" belongs to the class header, before the members.", code::MISPLACED);
	};
	bool seen_member = false;
	if (!p_file) {
		// The body of an inner class, which may begin with `extends` and
		// `implements` lines (spec 01 §1.4.1 item 1).
		const bool in_line = !line_failed_ && !at_line_end();
		if (in_line) {
			// Its members on the line are kept, as GDScript takes them.
			report(cursor_, found("a line break", peek()));
			do {
				semicolon_ = false;
				if (!plain_member(Members::Class)) {
					member();
				}
			} while (!line_failed_ && semicolon_);
			semicolon_ = false;
		} else if (open_block("an indented block")) {
			while (!at_kind(TokenKind::Dedent) && !at_kind(TokenKind::EndOfFile)) {
				const TokenIndex before = cursor_;
				if (at_kind(TokenKind::ClassName)) {
					fail(cursor_, "class_name belongs to the file's class.", code::MISPLACED);
				} else if (at_kind(TokenKind::Extends) || at_word("implements")) {
					if (seen_member) {
						misplaced();
					} else {
						while (!line_failed_ && head_clause(nullptr, false)) {
						}
						end_of_statement();
					}
				} else {
					seen_member = seen_member || (!at_kind(TokenKind::Newline) && !at_kind(TokenKind::Indent) && !at_kind(TokenKind::String));
					if (!plain_member(Members::Class)) {
						member();
					}
				}
				make_progress(before);
			}
			match(TokenKind::Dedent);
		}
		return finish_or_missing(node, NodeKind::Block);
	}

	ClassHeader header;
	class_ = &header;
	FileHeader file;
	// One item of the file, or the layout between items.
	const auto item = [&]() {
		// Dedents balance indents; one that a block ending early left is skipped.
		if (match(TokenKind::Dedent)) {
			return;
		}
		if (!seen_member && at_kind(TokenKind::At)) {
			// The annotations of the class stand before the members (spec 01
			// §1.4.1 item 1), and so may @warning_ignore, as in GDScript
			// (modules/gdscript/gdscript_parser.cpp:182, 719-722, 776).
			const std::string_view name = text_ahead(1);
			if (name == "warning_ignore" && annotation_heads_class()) {
				lone_annotation(false);
				return;
			}
			if (is_class_annotation(name) && !(name == "abstract" && abstract_is_members())) {
				class_annotation(file);
				return;
			}
		}
		if (at_kind(TokenKind::ClassName) || at_kind(TokenKind::Extends) || at_word("implements")) {
			if (seen_member) {
				misplaced();
				return;
			}
			while (!line_failed_ && head_clause(&file, false)) {
			}
			end_of_statement();
			return;
		}
		const bool warnings = at_kind(TokenKind::At) && is_warning_region(text_ahead(1));
		seen_member = seen_member || (!warnings && !at_kind(TokenKind::Newline) && !at_kind(TokenKind::Indent) && !at_kind(TokenKind::String));
		if (!plain_member(Members::Class)) {
			member();
		}
	};
	while (!at_kind(TokenKind::EndOfFile)) {
		const TokenIndex before = cursor_;
		item();
		make_progress(before);
	}
	class_ = nullptr;
	builder_.consume_until(tokens().size());
	return finish(node, NodeKind::File);
}

// `[T, U: A & B[T]]` after the name of a type or a function (spec 01 §1.4.1
// item 5): a List of TypeParam nodes, or nothing and false without brackets.
bool Parser::type_params() {
	if (line_failed_ || !at_kind(TokenKind::BracketOpen)) {
		return false;
	}
	const Start list = start();
	advance();
	do {
		const Start param = start();
		if (!expect_name("a type parameter name")) {
			builder_.abandon(param.marker);
			break;
		}
		if (match(TokenKind::Colon)) {
			do {
				if (at_kind(TokenKind::Identifier)) {
					type_path();
				} else {
					builder_.missing();
					fail(cursor_, found("a type name", peek()));
				}
			} while (match(TokenKind::Ampersand));
		}
		finish(param, NodeKind::TypeParam);
	} while (comma() && !at_kind(TokenKind::BracketClose));
	expect(TokenKind::BracketClose, "\"]\"");
	finish(list, NodeKind::List);
	return true;
}

// After "class": the name, the header and a block of members (spec §2.1,
// §4.1). One level deeper than the class around it.
TreeBuilder::Done Parser::inner_class(const Start &p_decl, uint8_t p_slots, uint8_t p_attrs) {
	const Level level(*this);
	if (level.too_deep()) {
		// Reported at the name, as before; the name stays the class's.
		too_deep_error(cursor_);
		match(TokenKind::Identifier);
		take_too_deep_block();
		return finish(p_decl, NodeKind::ClassDecl, p_slots | bit(slot::Class::Body), p_attrs);
	}
	expect_name("a class name");
	p_slots |= type_params() ? bit(slot::Class::TypeParams) : 0;
	ClassHeader header;
	ClassHeader *const outer = class_;
	class_ = &header;
	inner_classes_++;
	while (!line_failed_) {
		const bool extends = at_kind(TokenKind::Extends) && header.extends == NO_TOKEN && header.implements == NO_TOKEN;
		const bool implements = header.implements == NO_TOKEN;
		if (!head_clause(nullptr, true)) {
			break;
		}
		p_slots |= extends ? bit(slot::Class::Extends) : (implements && header.implements != NO_TOKEN ? bit(slot::Class::Implements) : 0);
	}
	expect(TokenKind::Colon, "\":\"");
	class_items(false);
	inner_classes_--;
	class_ = outer;
	return finish(p_decl, NodeKind::ClassDecl, p_slots | bit(slot::Class::Body), p_attrs);
}

/* Members */

// With its annotations, `pub`, `static` and `async`, which the declaration
// owns (cst.h). Every declaration kind has its Annotations at slot 0.
TreeBuilder::Done Parser::member() {
	const Start decl = start();
	uint8_t slots = 0;
	std::vector<TokenIndex> names;
	if (at_kind(TokenKind::At)) {
		if (annotations(Members::Class).event == TreeBuilder::Done().event) {
			return unfinished(decl, line_failed_);
		}
		slots = bit(slot::Var::Annotations);
		names = annotated_;
	}
	const auto annotated = [&](std::string_view p_name) {
		return std::any_of(names.begin(), names.end(), [&](TokenIndex p_token) { return tokens().text(p_token) == p_name; });
	};
	const bool is_export = std::any_of(names.begin(), names.end(), [&](TokenIndex p_token) { return starts_with(tokens().text(p_token), "export"); });
	const bool is_onready = annotated("onready");
	uint8_t attrs = 0;
	if (at_word("pub")) {
		advance();
		attrs |= attr::PUB;
	}
	const bool is_static = match(TokenKind::Static);
	attrs |= is_static ? attr::STATIC : 0;
	const bool is_async = at_word("async");
	if (is_async) {
		advance();
		attrs |= attr::ASYNC;
	}
	if (is_async && !at_kind(TokenKind::Func)) {
		fail(cursor_, "async must precede func.");
		return unfinished(decl, true);
	}
	if (is_static && !at_kind(TokenKind::Func) && !at_kind(TokenKind::Var)) {
		// A constant is static anyway, so it stays in the tree, without a mark.
		if (!at_kind(TokenKind::Const) || !names.empty()) {
			fail(cursor_, "Only variables and functions can be static.", code::MISPLACED);
			return unfinished(decl, true);
		}
		report(cursor_, "Only variables and functions can be static.", code::MISPLACED);
		attrs &= uint8_t(~attr::STATIC);
	}
	if (is_static && (is_export || is_onready)) {
		fail(cursor_, std::string("@") + (is_onready ? "onready" : "export") + " cannot be applied to a static variable.", code::ANNOTATION);
		return unfinished(decl, true);
	}
	for (const TokenIndex name : names) {
		const std::string_view text = tokens().text(name);
		if ((text == "rpc" || text == "abstract") && !at_kind(TokenKind::Func) && !(text == "abstract" && at_kind(TokenKind::Class))) {
			fail(name, text == "rpc" ? "@rpc applies to functions." : "@abstract applies to classes and functions.", code::ANNOTATION);
			return unfinished(decl, true);
		}
	}

	if (at_kind(TokenKind::Class)) {
		for (const TokenIndex name : names) {
			if (tokens().text(name) != "abstract") {
				fail(name, "@" + std::string(tokens().text(name)) + " does not apply to classes.", code::ANNOTATION);
				return unfinished(decl, true);
			}
		}
		advance();
		return inner_class(decl, slots, attrs & attr::PUB);
	}
	if (match(TokenKind::Var)) {
		return member_var(decl, slots, attrs);
	}

	const char *plain = at_kind(TokenKind::Const) ? "A constant" : (at_word("interface") ? "An interface" : (at_word("struct") ? "A struct" : (at_kind(TokenKind::Enum) ? "An enum" : (at_kind(TokenKind::Signal) ? "A signal" : nullptr))));
	for (const TokenIndex name : names) {
		if (plain && !(at_kind(TokenKind::Signal) && tokens().text(name) == "reflect")) {
			fail(name, std::string(plain) + " does not take @" + std::string(tokens().text(name)) + ".", code::ANNOTATION);
			return unfinished(decl, true);
		}
	}
	if (match(TokenKind::Const)) {
		return member_const(decl, slots, attrs);
	}
	if (at_word("interface")) {
		advance();
		return interface_decl(decl, slots, attrs & attr::PUB);
	}
	if (at_word("struct")) {
		advance();
		return structure(decl, slots, attrs & attr::PUB);
	}
	if (match(TokenKind::Enum)) {
		return enumeration(decl, slots, attrs & attr::PUB);
	}
	if (match(TokenKind::Signal)) {
		return signal_decl(decl, slots, attrs & attr::PUB);
	}
	if (at_kind(TokenKind::Func)) {
		for (const TokenIndex name : names) {
			const std::string_view text = tokens().text(name);
			if (text != "rpc" && text != "abstract" && text != "reflect") {
				fail(cursor_, "@" + std::string(text) + " applies to variables.", code::ANNOTATION);
				return unfinished(decl, true);
			}
		}
		advance();
		const auto abstract = std::find_if(names.begin(), names.end(), [&](TokenIndex p_token) { return tokens().text(p_token) == "abstract"; });
		return member_func(decl, slots, attrs, abstract == names.end() ? NO_TOKEN : *abstract);
	}
	fail(cursor_, found("a declaration", peek()));
	return unfinished(decl, slots != 0 || attrs != 0);
}

// After "var": the name, the type, the value and the accessors.
TreeBuilder::Done Parser::member_var(const Start &p_decl, uint8_t p_slots, uint8_t p_attrs) {
	expect_name("a variable name");
	// Without a type, the accessors may follow the colon, as in GDScript
	// (modules/gdscript/gdscript_parser.cpp:1249-1270).
	const bool untyped = at_kind(TokenKind::Colon) && (peek(1) == TokenKind::Newline || (peek(2) == TokenKind::Equal && (tokens().is_word(ahead(1), "set") || tokens().is_word(ahead(1), "get"))));
	if (!untyped && match(TokenKind::Colon)) {
		if (at_kind(TokenKind::Equal)) {
			p_attrs |= attr::INFERRED;
		} else {
			type();
			p_slots |= bit(slot::Var::Type);
		}
	}
	if (match(TokenKind::Equal)) {
		expression();
		p_slots |= bit(slot::Var::Initializer);
	}
	bool in_line = true;
	if (match(TokenKind::Colon)) {
		accessors(in_line);
		p_slots |= bit(slot::Var::Accessors);
	}
	const TreeBuilder::Done done = finish(p_decl, NodeKind::VarDecl, p_slots, p_attrs);
	if (in_line) {
		end_of_statement();
	}
	return done;
}

TreeBuilder::Done Parser::member_const(const Start &p_decl, uint8_t p_slots, uint8_t p_attrs) {
	expect_name("a constant name");
	if (match(TokenKind::Colon)) {
		if (at_kind(TokenKind::Equal)) {
			p_attrs |= attr::INFERRED;
		} else {
			type();
			p_slots |= bit(slot::Var::Type);
		}
	}
	expect(TokenKind::Equal, "\"=\"");
	expression();
	const TreeBuilder::Done done = finish(p_decl, NodeKind::ConstDecl, p_slots | bit(slot::Var::Initializer), p_attrs);
	end_of_statement();
	return done;
}

// After "func": the name, the parameters, the return type and the body. An
// abstract function has no colon and no body, as in GDScript
// (modules/gdscript/gdscript_parser.cpp:1773-1774).
TreeBuilder::Done Parser::member_func(const Start &p_decl, uint8_t p_slots, uint8_t p_attrs, TokenIndex p_abstract) {
	expect_name("a function name");
	p_slots |= type_params() ? bit(slot::Func::TypeParams) : 0;
	const Optional optional = params();
	p_slots |= bit(slot::Func::Params);
	if (match(TokenKind::Arrow)) {
		type();
		p_slots |= bit(slot::Func::Return);
	}
	const bool body = p_abstract == NO_TOKEN || at_kind(TokenKind::Colon);
	if (p_abstract != NO_TOKEN && (p_attrs & attr::STATIC)) {
		report(p_abstract, "An abstract function is a method of the object, so it cannot be static.", code::ANNOTATION);
	} else if (p_abstract != NO_TOKEN && body) {
		report(p_abstract, "An abstract function has no body.", code::ANNOTATION);
	}
	check_optional(optional, body);
	if (!body) {
		const TreeBuilder::Done done = finish(p_decl, NodeKind::FuncDecl, p_slots, p_attrs);
		end_of_statement();
		return done;
	}
	expect(TokenKind::Colon, "\":\"");
	function_body();
	return finish(p_decl, NodeKind::FuncDecl, p_slots | bit(slot::Func::Body), p_attrs);
}

// `signal died` gives nothing, as `signal died()`.
TreeBuilder::Done Parser::signal_decl(const Start &p_decl, uint8_t p_slots, uint8_t p_attrs) {
	expect_name("a signal name");
	if (at_kind(TokenKind::ParenOpen)) {
		fields(true);
		p_slots |= bit(slot::Signal::Params);
	}
	const TreeBuilder::Done done = finish(p_decl, NodeKind::SignalDecl, p_slots, p_attrs);
	end_of_statement();
	return done;
}

// A parameter that may be left out has its default where there is a body to
// use it, and `...` where there is none (spec 01 §1.4.1 item 3).
void Parser::check_optional(const Optional &p_optional, bool p_body) {
	if (p_body && p_optional.elided != NO_TOKEN) {
		report(p_optional.elided, "`...` stands for a default value where a function has no body; write the default here.", code::MISPLACED);
	} else if (!p_body && p_optional.value != NO_TOKEN) {
		report(p_optional.value, "Without a body, a parameter that may be left out is written `x: T = ...`.", code::MISPLACED);
	}
}

// Parameters in parentheses; the List owns both.
Parser::Optional Parser::params() {
	const Start list = start();
	Optional optional;
	if (at_kind(TokenKind::Newline) && peek(1) == TokenKind::ParenOpen) {
		// Kept, as GDScript takes them.
		report(cursor_, found("\"(\"", peek()));
		advance();
	}
	expect(TokenKind::ParenOpen, "\"(\"");
	bool after_rest = false;
	while (!line_failed_ && !at_kind(TokenKind::ParenClose)) {
		const Start param = start();
		const TokenIndex first = cursor_;
		uint8_t slots = 0;
		if (after_rest) {
			report(cursor_, "The rest parameter must be the last.", code::PARAM_ORDER);
		}
		const bool is_rest = match(TokenKind::Ellipsis);
		uint8_t attrs = is_rest ? attr::REST : 0;
		expect_name("a parameter name");
		// `speed := 5.0` takes the type of its default value, as in GDScript
		// (modules/gdscript/gdscript_parser.cpp:1523-1526; ed1daf0).
		if (match(TokenKind::Colon)) {
			if (at_kind(TokenKind::Equal)) {
				attrs |= attr::INFERRED;
			} else {
				if (at_kind(TokenKind::Comma) || at_kind(TokenKind::ParenClose)) {
					// `x:`, which GDScript takes for `x`.
					report(cursor_, found("a type name", peek()));
					builder_.missing();
				} else {
					type();
				}
				slots |= bit(slot::Param::Type);
			}
		}
		if (at_kind(TokenKind::Equal) && is_rest) {
			report(cursor_, "The rest parameter cannot have a default value.", code::MISPLACED);
			drop_value();
			attrs &= uint8_t(~attr::INFERRED);
		} else if (match(TokenKind::Equal)) {
			const TokenIndex value = cursor_;
			if (match(TokenKind::Ellipsis)) {
				if (!(slots & bit(slot::Param::Type))) {
					report(value, "`...` says nothing of the parameter's type; write `x: T = ...`.", code::MISPLACED);
				}
				attrs = attr::ELIDED;
				optional.elided = std::min(optional.elided, value);
			} else {
				expression();
				slots |= bit(slot::Param::Default);
				optional.value = std::min(optional.value, value);
			}
		} else if (!is_rest && !line_failed_ && (optional.elided != NO_TOKEN || optional.value != NO_TOKEN)) {
			report(first, "A parameter after one that may be left out needs a default value too.", code::PARAM_ORDER);
		}
		finish_or_drop(param, NodeKind::Param, slots, attrs);
		after_rest = is_rest;
		if (!comma()) {
			break;
		}
	}
	expect(TokenKind::ParenClose, "\")\"");
	finish_or_missing(list, NodeKind::List);
	return optional;
}

// `= value` or `= ...` where none may be, which the error at it has told: an
// Error node, so that no later stage meets it.
void Parser::drop_value() {
	const Start value = start();
	advance();
	if (!match(TokenKind::Ellipsis)) {
		expression();
	}
	finish(value, NodeKind::Error);
}

// `(name: T, ...)` at the cursor, a List of Field nodes that owns both
// parentheses: what a value of an enum holds, at least one, or what a signal
// gives (`p_signal`), all of it and always (spec 03 §3.4.1).
void Parser::fields(bool p_signal) {
	const Start list = start();
	advance();
	bool first = true;
	while (!line_failed_ && (!at_kind(TokenKind::ParenClose) || (first && !p_signal))) {
		first = false;
		const Start field = start();
		if (p_signal && at_kind(TokenKind::Ellipsis)) {
			report(cursor_, "A signal cannot have a rest parameter.", code::MISPLACED);
			const Start rest = start();
			advance();
			finish(rest, NodeKind::Error);
		}
		const TokenIndex name = cursor_;
		if (!expect(TokenKind::Identifier, p_signal ? "a parameter name" : "the name of a field")) {
			unfinished(field, true);
			break;
		}
		if (p_signal && !at_kind(TokenKind::Colon)) {
			if (at_kind(TokenKind::Comma) || at_kind(TokenKind::ParenClose) || at_kind(TokenKind::Equal)) {
				report(name, "A signal's parameter needs a type, as in `a: int`.");
			}
			builder_.missing();
		} else if (!expect(TokenKind::Colon, "\":\" and the field's type") || (p_signal && at_kind(TokenKind::Equal))) {
			builder_.missing();
		} else {
			type();
		}
		if (p_signal && at_kind(TokenKind::Equal)) {
			report(cursor_, "A signal's parameter cannot have a default value.", code::MISPLACED);
			drop_value();
		}
		finish(field, NodeKind::Field, bit(slot::Field::Type));
		if (!comma()) {
			break;
		}
	}
	expect(TokenKind::ParenClose, "\")\"");
	finish(list, NodeKind::List);
}

// After `var x: T = v:`, the property's setter and getter (spec §4.4): `set
// = f, get = g` on the same line, or a block of `set(value):` and `get:` and
// of the named forms. `r_inline` says the statement goes on after them.
TreeBuilder::Done Parser::accessors(bool &r_inline) {
	const Start list = start();
	TokenIndex setter = NO_TOKEN;
	TokenIndex getter = NO_TOKEN;
	r_inline = !at_kind(TokenKind::Newline);
	if (r_inline) {
		named_accessors(false, setter, getter);
		return finish_or_missing(list, NodeKind::AccessorList);
	}
	if (open_block("an indented block of set and get")) {
		while (!at_kind(TokenKind::Dedent) && !at_kind(TokenKind::EndOfFile)) {
			const TokenIndex before = cursor_;
			if (at_kind(TokenKind::Indent)) {
				stray_block();
			} else if (peek(1) == TokenKind::Equal) {
				// Each may end in a comma, and more follow it on the line, but
				// after a `;` nothing does.
				named_accessors(true, setter, getter);
				match(TokenKind::Semicolon);
				expect(TokenKind::Newline, "a line break");
			} else {
				accessor(setter, getter);
			}
			make_progress(before);
		}
		match(TokenKind::Dedent);
	}
	return finish_or_missing(list, NodeKind::AccessorList);
}

// `set(value): body` or `get: body` (spec 01 §1.4.1). `async`, which no
// accessor takes (spec 02 §2.2), is reported and leaves no mark. A second
// setter or getter is dropped as an Error.
void Parser::accessor(TokenIndex &r_setter, TokenIndex &r_getter) {
	const Start node = start();
	const bool is_async = at_word("async");
	if (is_async) {
		report(cursor_, "A setter or getter cannot be async.", code::MISPLACED);
		advance();
	}
	const TokenIndex keyword = cursor_;
	if (!expect(TokenKind::Identifier, "set or get")) {
		unfinished(node, is_async);
		end_of_statement();
		return;
	}
	const bool is_set = tokens().text(keyword) == "set";
	if (!is_set && tokens().text(keyword) != "get") {
		fail(keyword, "Expected set or get.");
		finish(node, NodeKind::Error);
		end_of_statement();
		return;
	}
	uint8_t slots = 0;
	if (is_set) {
		const Start params = start();
		expect(TokenKind::ParenOpen, "\"(\"");
		const Start param = start();
		expect_name("the parameter's name");
		finish_or_drop(param, NodeKind::Param);
		expect(TokenKind::ParenClose, "\")\"");
		finish_or_missing(params, NodeKind::List);
		slots |= bit(slot::Setter::Params);
	} else if (match(TokenKind::ParenOpen)) {
		// `get():`, which means `get:`.
		expect(TokenKind::ParenClose, "\")\"");
	}
	TokenIndex &taken = is_set ? r_setter : r_getter;
	if (taken != NO_TOKEN) {
		fail(keyword, std::string("The property already has a ") + (is_set ? "setter." : "getter."), code::TWICE, taken);
		finish(node, NodeKind::Error);
		end_of_statement();
		return;
	}
	taken = keyword;
	expect(TokenKind::Colon, "\":\"");
	function_body();
	slots |= is_set ? bit(slot::Setter::Body) : bit(slot::Getter::Body);
	finish(node, is_set ? NodeKind::SetterDecl : NodeKind::GetterDecl, slots);
}

// `set = f` or `get = g`, separated by commas, and in a block a comma may end
// the line, as in GDScript (modules/gdscript/gdscript_parser.cpp:1353-1360).
void Parser::named_accessors(bool p_in_block, TokenIndex &r_setter, TokenIndex &r_getter) {
	do {
		const Start node = start();
		const TokenIndex keyword = cursor_;
		expect(TokenKind::Identifier, "set or get");
		const bool is_set = tokens().text(keyword) == "set";
		if (!line_failed_ && !is_set && tokens().text(keyword) != "get") {
			fail(keyword, "Expected set or get.");
		}
		expect(TokenKind::Equal, "\"=\"");
		expect(TokenKind::Identifier, "a function name");
		if (line_failed_) {
			unfinished(node, true);
			return;
		}
		TokenIndex &taken = is_set ? r_setter : r_getter;
		if (taken != NO_TOKEN) {
			fail(keyword, std::string("The property already has a ") + (is_set ? "setter." : "getter."), code::TWICE, taken);
			finish(node, NodeKind::Error);
			return;
		}
		taken = keyword;
		finish(node, NodeKind::NamedAccessor, 0, is_set ? attr::SETTER : 0);
	} while (match(TokenKind::Comma) && !(p_in_block && at_line_end()));
}

// After "enum": the name, if any, and the values in braces, each `NAME` or
// `NAME = value`, as in GDScript, or `NAME(field: Type, ...)` (spec §3.7).
// Only the values of an enum without a name are reached by their bare names.
TreeBuilder::Done Parser::enumeration(const Start &p_decl, uint8_t p_slots, uint8_t p_attrs) {
	const bool named = at_kind(TokenKind::Identifier);
	if (named) {
		expect_name("an enum name");
		p_slots |= type_params() ? bit(slot::Enum::TypeParams) : 0;
	}
	if (at_kind(TokenKind::Newline) && peek(1) == TokenKind::BraceOpen) {
		advance();
	}
	const Start values = start();
	if (expect(TokenKind::BraceOpen, "\"{\"") && at_kind(TokenKind::BraceClose)) {
		report(cursor_, "An enum has at least one value.");
	}
	while (!line_failed_ && !at_kind(TokenKind::BraceClose)) {
		const Start value = start();
		uint8_t slots = 0;
		if (!(named ? expect(TokenKind::Identifier, "the name of a value") : expect_name("the name of a value"))) {
			builder_.abandon(value.marker);
			break;
		}
		if (at_kind(TokenKind::ParenOpen)) {
			fields(false);
			slots |= bit(slot::EnumValue::Payload);
		}
		if (at_kind(TokenKind::Equal) && slots) {
			report(cursor_, "An enum value has a number or a payload, not both.", code::MISPLACED);
			const Start number = start();
			advance();
			expression();
			finish(number, NodeKind::Error);
		} else if (match(TokenKind::Equal)) {
			expression();
			slots |= bit(slot::EnumValue::Value);
		}
		finish(value, NodeKind::EnumValue, slots);
		if (!comma()) {
			break;
		}
	}
	expect(TokenKind::BraceClose, "\"}\"");
	finish_or_missing(values, NodeKind::List);
	const TreeBuilder::Done done = finish(p_decl, NodeKind::EnumDecl, p_slots | bit(slot::Enum::Values), p_attrs);
	end_of_statement();
	return done;
}

// After "struct": the name and a block of fields and methods (spec §2.4,
// §3.6). The methods stay in the struct.
TreeBuilder::Done Parser::structure(const Start &p_decl, uint8_t p_slots, uint8_t p_attrs) {
	expect_name("a struct name");
	p_slots |= type_params() ? bit(slot::Struct::TypeParams) : 0;
	expect(TokenKind::Colon, "\":\"");
	const Start body = start();
	if (open_block("an indented block")) {
		while (!at_kind(TokenKind::Dedent) && !at_kind(TokenKind::EndOfFile)) {
			const TokenIndex before = cursor_;
			if (!plain_member(Members::Struct)) {
				struct_member();
			}
			make_progress(before);
		}
		match(TokenKind::Dedent);
	}
	finish_or_missing(body, NodeKind::Block);
	return finish(p_decl, NodeKind::StructDecl, p_slots | bit(slot::Struct::Body), p_attrs);
}

// A field or a method with its annotations. The names in a method find the
// struct's own first, which later stages decide from where the method stands.
void Parser::struct_member() {
	const Start member = start();
	uint8_t slots = 0;
	if (at_kind(TokenKind::At)) {
		if (annotations(Members::Struct).event == TreeBuilder::Done().event) {
			unfinished(member, line_failed_);
			return;
		}
		slots = bit(slot::Var::Annotations);
	}
	if (at_word("pub")) {
		fail(cursor_, "A struct's fields and methods are visible wherever it is, so they take no pub.", code::MISPLACED);
		unfinished(member, true);
		end_of_statement();
		return;
	}
	uint8_t attrs = 0;
	if (match(TokenKind::Var)) {
		expect_name("a field name");
		if (match(TokenKind::Colon)) {
			if (at_kind(TokenKind::Equal)) {
				attrs |= attr::INFERRED;
			} else {
				type();
				slots |= bit(slot::Var::Type);
			}
		}
		if (match(TokenKind::Equal)) {
			expression();
			slots |= bit(slot::Var::Initializer);
		}
		if (at_kind(TokenKind::Colon)) {
			fail(cursor_, "A field has no setter or getter.", code::MISPLACED);
		}
		finish(member, NodeKind::VarDecl, slots, attrs);
		end_of_statement();
		return;
	}
	if (!at_kind(TokenKind::Func) && !at_kind(TokenKind::Static) && !at_word("async")) {
		fail(cursor_, found("a field or a method", peek()));
		unfinished(member, slots != 0);
		end_of_statement();
		return;
	}
	attrs = match(TokenKind::Static) ? attr::STATIC : 0;
	if (at_word("async")) {
		advance();
		attrs |= attr::ASYNC;
	}
	expect(TokenKind::Func, "\"func\"");
	member_func(member, slots, attrs, NO_TOKEN);
}

// After "interface": the name, the interfaces it extends, and a block of
// method signatures, properties and signals (spec §3.9). The Extends List
// owns its `extends`, so that it is never empty.
TreeBuilder::Done Parser::interface_decl(const Start &p_decl, uint8_t p_slots, uint8_t p_attrs) {
	expect_name("an interface name");
	p_slots |= type_params() ? bit(slot::Interface::TypeParams) : 0;
	if (at_kind(TokenKind::Extends)) {
		const Start bases = start();
		advance();
		do {
			type();
		} while (match(TokenKind::Comma));
		finish(bases, NodeKind::List);
		p_slots |= bit(slot::Interface::Extends);
	}
	expect(TokenKind::Colon, "\":\"");
	const Start body = start();
	if (open_block("an indented block")) {
		while (!at_kind(TokenKind::Dedent) && !at_kind(TokenKind::EndOfFile)) {
			const TokenIndex before = cursor_;
			if (!plain_member(Members::Interface)) {
				interface_member();
			}
			make_progress(before);
		}
		match(TokenKind::Dedent);
	}
	finish_or_missing(body, NodeKind::Block);
	return finish(p_decl, NodeKind::InterfaceDecl, p_slots | bit(slot::Interface::Body), p_attrs);
}

// A property, a signal or a method without a body, with its annotations, of
// which only a property takes `@readonly`. Interface members are all public: no
// `pub`.
void Parser::interface_member() {
	const Start member = start();
	uint8_t slots = 0;
	bool readonly = false;
	if (at_kind(TokenKind::At)) {
		if (annotations(Members::Interface).event == TreeBuilder::Done().event) {
			unfinished(member, line_failed_);
			return;
		}
		readonly = !annotated_.empty();
		slots = bit(slot::Var::Annotations);
	}
	if (match(TokenKind::Var)) {
		expect_name("a property name");
		expect(TokenKind::Colon, "\":\" and the property's type");
		type();
		finish(member, NodeKind::VarDecl, slots | bit(slot::Var::Type));
		end_of_statement();
		return;
	}
	if (readonly) {
		fail(cursor_, "@readonly is only for interface properties.", code::ANNOTATION);
		finish(member, NodeKind::Error);
		return;
	}
	if (match(TokenKind::Signal)) {
		expect_name("a signal name");
		if (at_kind(TokenKind::ParenOpen)) {
			fields(true);
			slots |= bit(slot::Signal::Params);
		}
		finish(member, NodeKind::SignalDecl, slots);
		end_of_statement();
		return;
	}
	uint8_t attrs = 0;
	if (at_word("async")) {
		advance();
		attrs = attr::ASYNC;
	}
	if (!expect(TokenKind::Func, attrs ? "\"func\"" : "a property, a signal or a method")) {
		unfinished(member, slots != 0 || attrs != 0);
		end_of_statement();
		return;
	}
	expect_name("a method name");
	slots |= type_params() ? bit(slot::Func::TypeParams) : 0;
	check_optional(params(), false);
	slots |= bit(slot::Func::Params);
	if (match(TokenKind::Arrow)) {
		type();
		slots |= bit(slot::Func::Return);
	}
	if (at_kind(TokenKind::Colon)) {
		fail(cursor_, "Default methods of interfaces are not supported yet.", code::MISPLACED);
	}
	finish(member, NodeKind::FuncDecl, slots, attrs);
	end_of_statement();
}

} // namespace petrichor::compiler::syntax
