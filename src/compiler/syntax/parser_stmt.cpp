#include "compiler/syntax/parser_internal.h"

#include <algorithm>
#include <utility>

namespace petrichor::compiler::syntax {

namespace {

constexpr uint32_t LIMIT = MAX_NESTING;
// Room under MAX_TREE_DEPTH for the nodes one level opens before the next
// Level. The expression parser reserves the same margin.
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

bool stands_alone(std::string_view p_name) {
	return is_group_annotation(p_name) || is_warning_region(p_name);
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

} // namespace

Parser::Parser(base::FileId p_file, LexResult &r_lexed, bool p_lines) :
		file_(p_file), lexed_(&r_lexed), lines_(p_file, r_lexed, p_lines), builder_(r_lexed.tokens) {}

void Parser::run_file() {
	file_items();
}

std::vector<base::Diagnostic> Parser::take_diagnostics() {
	return std::move(diagnostics_);
}

// The text of an error at the cursor. What stands there is shown as the source has it, in
// quotes, which a string has itself.
std::string Parser::found(const std::string &p_expected) const {
	std::string what;
	switch (peek()) {
		case TokenKind::Newline:
			what = "the end of the line";
			break;
		case TokenKind::EndOfFile:
			what = "the end of the file";
			break;
		case TokenKind::Indent:
			what = "an indented line";
			break;
		case TokenKind::Dedent:
			what = "the end of the block";
			break;
		case TokenKind::String:
		case TokenKind::StringName:
		case TokenKind::NodePath:
			what = tokens().text(at());
			if (what.size() > 40 || what.find('\n') != std::string::npos) {
				what = "a string";
			}
			break;
		default:
			what = "\"" + std::string(tokens().text(at())) + "\"";
			break;
	}
	return "Expected " + p_expected + ", found " + what + ".";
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
	if (at() == p_before && !at_line_end()) {
		const Start skipped = start();
		advance();
		finish(skipped, NodeKind::Error);
	}
}

/* The cursor */

Ahead Parser::ahead(uint32_t p_ahead) const {
	Ahead result(lines_, at());
	for (uint32_t i = 0; i < p_ahead; i++) {
		result.next();
	}
	return result;
}

// The end of the file is never consumed: the file's node takes it last. The
// end of a lambda's line is not consumed either: what is there is not its own.
TokenIndex Parser::advance() {
	const TokenIndex token = at();
	const TokenKind kind = peek();
	const size_t recovered = lines_.recovered().size();
	if (!lines_.advance()) {
		return token;
	}
	if (kind == TokenKind::Newline) {
		previous_line_failed_ = line_failed_;
		line_failed_ = false;
	} else if (kind != TokenKind::Semicolon) {
		last_ = token;
	}
	// What was in brackets that are never closed ends here.
	if (lines_.recovered().size() > recovered) {
		line_failed_ = true;
		failures_++;
	}
	if (at() != token) {
		builder_.consume_until(token + 1);
	}
	return token;
}

bool Parser::match(TokenKind p_kind) {
	// A bracket or comma after a lambda belongs to what is around it.
	if (!at_kind(p_kind) || at_outer()) {
		return false;
	}
	advance();
	return true;
}

bool Parser::expect(TokenKind p_kind, const char *p_what) {
	if (match(p_kind)) {
		return true;
	}
	fail(at(), found(p_what));
	return false;
}

bool Parser::expect_name(const char *p_what, bool p_keywords) {
	if (p_keywords ? !is_name_like(peek()) : !at_kind(TokenKind::Identifier)) {
		fail(at(), !p_keywords && is_keyword(peek()) ? "\"" + std::string(tokens().text(at())) + "\" is a keyword, so it cannot be a name." : found(p_what));
		return false;
	}
	// The name of a declaration that its bare name reaches, which a bare None
	// cannot, since it is always the empty Option (spec §2.2).
	const TokenIndex name = advance();
	if (!p_keywords && tokens().is_word(name, "None")) {
		report(name, "\"None\" is the empty value, like null, so it cannot be a name.", code::MISPLACED);
	}
	return true;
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
		case TokenKind::Plus:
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
// next, or what follows the word goes on with no expression. The colon and the
// block of a lambda on the line are the lambda's.
bool Parser::at_match_statement() const {
	const bool alone = !continues_name(peek(1), peek(2));
	bool lambda = false;
	bool type = false; // Whether a type stands here, whose `func` is no lambda.
	TokenKind last = TokenKind::Identifier;
	Ahead at = ahead(1);
	while (true) {
		const TokenKind token = kind(at);
		if (is_layout(token) || token == TokenKind::Semicolon || token == TokenKind::Comma || is_closing(token)) {
			break;
		}
		if (token == TokenKind::Equal || compound_operator(token) != TokenKind::EndOfFile) {
			return false;
		}
		lambda = lambda || (token == TokenKind::Func && last != TokenKind::Period && !type);
		type = token == TokenKind::As || token == TokenKind::Is || token == TokenKind::Arrow || (token == TokenKind::Not && last == TokenKind::Is) || (type && is_word(at, "async"));
		last = token;
		if (!is_opening(token)) {
			at.next();
		} else if (!at.skip_brackets()) {
			return alone;
		}
	}
	const bool branches = (last == TokenKind::Colon && kind(at) == TokenKind::Newline) || (!lines_.in_line() && lines_.opens_block(at.at()));
	return (branches && !lambda) || alone;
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
			return at_word("match") && !continues_name(peek(1), peek(2)) && !(is_word(ahead(1), "when") && begins_expression(peek(2)));
	}
}

/* Recovery */

// `p_related` is the first of two things, or the other `if` that could take an
// `else`.
void Parser::error(base::Span p_span, std::string p_message, const char *p_code, TokenIndex p_related) {
	if (silent_ > 0) {
		return;
	}
	std::vector<base::Related> related;
	if (p_related != NO_TOKEN) {
		related.push_back({ { file_, tokens().source().fingerprint(), tokens().span(p_related) }, p_code == code::DANGLING_ELSE ? "One of them." : "The first one." });
	}
	diagnostics_.push_back({ base::Severity::Error, { file_, tokens().source().fingerprint(), p_span }, std::move(p_message), {}, p_code, std::move(related) });
}

void Parser::report(TokenIndex p_token, std::string p_message, const char *p_code, TokenIndex p_related) {
	if (!told(p_token)) {
		// A block that ended the line left no token for its end.
		const bool ended = p_token == at() && lines_.at_edge() && peek() == TokenKind::Newline;
		error(ended ? base::Span{ tokens().end(last_), tokens().end(last_) } : tokens().span(p_token), std::move(p_message), p_code, p_related);
	}
}

void Parser::fail(TokenIndex p_token, std::string p_message, const char *p_code, TokenIndex p_related) {
	const bool given_up = p_token == at() && lines_.give_up_line();
	if (!given_up) {
		report(p_token, std::move(p_message), p_code, p_related);
	}
	line_failed_ = true;
	failures_++;
	if (!given_up) {
		skip_rest();
	}
}

// To the end of the line, or in brackets to their next comma or the bracket that
// closes them.
void Parser::skip_rest() {
	const Start skipped = start();
	take_rest();
	finish_or_drop(skipped, NodeKind::Error);
}

void Parser::take_rest() {
	size_t depth = lines_.depth();
	lines_.set_recovering(true);
	while (!at_line_end() && !(lines_.brackets() != NO_TOKEN && lines_.depth() == depth && (at_kind(TokenKind::Comma) || is_closing(peek())))) {
		advance();
		depth = std::min(depth, lines_.depth());
	}
	lines_.set_recovering(false);
}

void Parser::go_on() {
	line_failed_ = false;
	if (last_ < told_until_) {
		return;
	}
	for (told_until_ = last_; told_until_ < tokens().size(); told_until_++) {
		const TokenKind kind = tokens().kind(told_until_);
		if (kind == TokenKind::Newline || kind == TokenKind::LineGap) {
			told_until_++;
			break;
		}
	}
}

/* Brackets */

TokenIndex Parser::open_brackets(TokenKind p_open) {
	const TokenIndex open = at();
	return expect(p_open, p_open == TokenKind::ParenOpen ? "\"(\"" : "\"{\"") ? open : NO_TOKEN;
}

const char *Parser::closing_of(TokenIndex p_open) const {
	const TokenKind open = tokens().kind(p_open);
	return open == TokenKind::ParenOpen ? "\")\"" : (open == TokenKind::BracketOpen ? "\"]\"" : "\"}\"");
}

bool Parser::comma(TokenIndex p_open) {
	if (!in_brackets(p_open)) {
		return false;
	}
	if (line_failed_) {
		skip_rest();
	} else if (match(TokenKind::Comma)) {
		return true;
	} else if (is_closing(peek())) {
		return false;
	} else if (lines_.give_up_line()) {
		line_failed_ = true;
		failures_++;
		return false;
	} else if (begins_expression(peek())) {
		if (!told(last_)) {
			report(at(), found("\",\""));
		}
		failures_++;
		go_on();
		return true;
	} else {
		fail(at(), found(closing_of(p_open)));
	}
	if (!in_brackets(p_open) || !at_kind(TokenKind::Comma)) {
		return false;
	}
	advance();
	go_on();
	return true;
}

bool Parser::close_brackets(TokenIndex p_open) {
	if (!in_brackets(p_open)) {
		return false;
	}
	const bool right = tokens().text(at()) == std::string_view(closing_of(p_open)).substr(1, 1);
	if (!line_failed_ && !right) {
		fail(at(), found(closing_of(p_open)));
	}
	const bool failed = line_failed_;
	const Start skipped = start();
	while (in_brackets(p_open) && !is_closing(peek())) {
		advance();
		take_rest();
	}
	finish_or_drop(skipped, NodeKind::Error);
	if (!in_brackets(p_open)) {
		return false;
	}
	advance();
	if (failed) {
		go_on();
	}
	return true;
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
	if (!told(p_token) && reported_level_ == 0) {
		error(tokens().span(p_token), "This is nested more than " + std::to_string(LIMIT) + " levels deep. Move a part of it into a variable or a function.", code::NESTING);
		reported_level_ = std::max<uint32_t>(level_, 1);
	}
}

bool Parser::chain_link(uint32_t &r_chain_depth) {
	if (r_chain_depth + 1 > LIMIT) {
		too_deep_error(at());
		return false;
	}
	r_chain_depth++;
	return true;
}

// An expression, a type or a pattern past the limit: up to its closing
// bracket, after which the line goes on, or else to the end of the line.
TreeBuilder::Done Parser::skip_too_deep() {
	too_deep_error(at());
	if (at_line_end()) {
		return builder_.missing();
	}
	const Start skipped = start();
	bool closed = false;
	if (is_opening(peek())) {
		uint32_t open = 0;
		lines_.set_recovering(true);
		while (!closed && !at_line_end()) {
			const TokenKind kind = peek();
			advance();
			open += is_opening(kind);
			closed = is_closing(kind) && --open == 0;
		}
		lines_.set_recovering(false);
	} else {
		take_rest();
	}
	line_failed_ = line_failed_ || !closed;
	return finish_or_missing(skipped, NodeKind::TooDeep);
}

// A statement, an inner class or a stray block past the limit, after its
// error: the rest of its line and the block under it.
TreeBuilder::Done Parser::take_too_deep_block() {
	const Start skipped = start();
	if (at_kind(TokenKind::Indent)) {
		lines_.enter_stray_block();
	} else {
		take_rest();
		line_failed_ = true;
		if (!begin_block(true)) {
			return finish_or_missing(skipped, NodeKind::TooDeep);
		}
	}
	while (!at_kind(TokenKind::Dedent) && !at_kind(TokenKind::EndOfFile) && !at_outer()) {
		if (at_kind(TokenKind::Indent)) {
			lines_.enter_stray_block();
		} else {
			advance();
		}
	}
	close_block();
	return finish_or_missing(skipped, NodeKind::TooDeep);
}

/* Statements and blocks */

void Parser::end_of_statement() {
	semicolon_ = semicolons() && !at_line_end();
	if (!semicolon_) {
		end_of_line();
	}
}

// Spec 01 §1.1 item 4: several are as one.
bool Parser::semicolons() {
	bool any = false;
	while (match(TokenKind::Semicolon)) {
		any = true;
	}
	return any;
}

void Parser::end_of_line() {
	if (lines_.in_line()) {
		if (!at_line_end()) {
			fail(at(), found("the end of the lambda"));
		}
	} else if (!at_kind(TokenKind::Dedent) && !at_kind(TokenKind::EndOfFile) && !at_outer()) {
		expect(TokenKind::Newline, "the end of the line");
	}
}

// At the line break before a block, which it takes, if one begins there. In a
// `p_flat` one deeper lines are like the others.
bool Parser::begin_block(bool p_flat) {
	if (!lines_.enter_block(p_flat)) {
		return false;
	}
	semicolon_ = false;
	advance();
	return true;
}

// Whether the block ends at the cursor; asked before each of its items.
bool Parser::block_ends() {
	return at_kind(TokenKind::Dedent) || at_kind(TokenKind::EndOfFile) || at_outer();
}

void Parser::close_block() {
	lines_.leave_block();
	// A block that ends within a line leaves no line break to tell so.
	previous_line_failed_ = previous_line_failed_ || line_failed_;
	line_failed_ = false;
}

// At the end of a line with a colon: the block, which the caller closes, or false
// without one.
bool Parser::open_block() {
	if (begin_block()) {
		return true;
	}
	const bool failed = line_failed_;
	if (match(TokenKind::Newline) && !failed) {
		missing_block();
	}
	return false;
}

// At the colon, as GDScript reports it after the line break
// (modules/gdscript/gdscript_parser.cpp:238-240, 610, 1956), so that the
// error is that of the declaration or statement without its block.
void Parser::missing_block() {
	report(last_, "The next line has to be indented.");
	// The rest of a lambda's lines is not read as what follows the lambda.
	line_failed_ = line_failed_ || lines_.in_line();
}

// After a colon: the statements on the same line, which semicolons separate,
// or an indented block, as in GDScript
// (modules/gdscript/gdscript_parser.cpp:1966-2010; ed1daf0). The block owns
// the line break that ends its last line.
TreeBuilder::Done Parser::block(Body p_body) {
	const uint32_t ifs = open_ifs_;
	const bool patterns = std::exchange(patterns_, false);
	open_ifs_ = at_kind(TokenKind::Newline) ? 0 : ifs + (p_body == Body::If);
	const TreeBuilder::Done done = block_body(p_body);
	open_ifs_ = ifs;
	patterns_ = patterns;
	return done;
}

// From the colon on (spec 01 §1.2 item 4): statements up to the end of the line,
// or up to the comma or bracket that ends the expression the lambda is in, or an
// indented block, which ends the expression and the statement around it unless
// brackets go on.
TreeBuilder::Done Parser::lambda_body() {
	if (!at_kind(TokenKind::Colon)) {
		expect(TokenKind::Colon, "\":\"");
		return builder_.missing();
	}
	// Nor does one after brackets go to an `if` in them.
	const uint32_t ifs = open_ifs_;
	open_ifs_ = lines_.enclosed() ? 0 : ifs;
	lines_.enter_line();
	advance();
	const TreeBuilder::Done body = block();
	lines_.leave_line();
	open_ifs_ = ifs;
	return body;
}

TreeBuilder::Done Parser::block_body(Body p_body) {
	const Start body = start();
	if (!at_kind(TokenKind::Newline)) {
		if (at_line_end()) {
			// Only where recovery left the cursor at an indent, a dedent or the
			// end, which no statement begins at.
			fail(at(), found("an expression"));
			return finish_or_missing(body, NodeKind::Block);
		}
		do {
			semicolon_ = false;
			if (at_kind(TokenKind::At) && peek(1) == TokenKind::Identifier) {
				// Spec 01 §1.4.2.
				report(ahead(1).at(), "@" + std::string(text_ahead(1)) + " cannot stand in the line of the \":\" before it. Write it above that line.", code::MISPLACED);
				go_on();
				annotations_in_line();
			}
			if (at_line_end()) {
				end_of_line();
			} else {
				statement();
			}
		} while (!line_failed_ && semicolon_);
		semicolon_ = false;
		return finish_or_missing(body, NodeKind::Block);
	}
	if (!begin_block()) {
		// A line that failed may have lost the colon that wanted a block.
		const bool failed = line_failed_;
		advance();
		if (!failed) {
			missing_block();
		}
		// The end of a lambda's line is no token to take.
		return finish_or_missing(body, NodeKind::Block);
	}
	const TokenIndex directive = statements();
	if (p_body == Body::Function && directive != NO_TOKEN) {
		error(tokens().span(directive), "A function needs a statement. Write \"pass\" if it does nothing.");
	}
	close_block();
	// A statement that failed may not have reached the end of its line.
	semicolon_ = false;
	return finish(body, NodeKind::Block);
}

// Gives the first directive of a block that has nothing else, or NO_TOKEN.
TokenIndex Parser::statements() {
	pending_ = NO_TOKEN;
	TokenIndex directive = NO_TOKEN;
	bool others = false;
	while (!block_ends()) {
		const TokenIndex before = at();
		if (at_kind(TokenKind::Indent)) {
			others = true;
			const Level level(*this);
			if (level.too_deep()) {
				too_deep_error(at());
				take_too_deep_block();
			} else {
				stray_block();
			}
		} else if (at_kind(TokenKind::At) && is_warning_region(text_ahead(1))) {
			const uint32_t failures = failures_;
			if (semicolon_) {
				report(ahead(1).at(), "@" + std::string(text_ahead(1)) + " needs a line of its own.", code::MISPLACED);
			}
			lone_annotation();
			others = others || failures_ != failures;
			directive = std::min(directive, before);
		} else if (at_kind(TokenKind::At)) {
			ignore_annotation("cannot stand inside a function.");
		} else if (!match(TokenKind::Newline)) {
			others = true;
			statement();
		}
		make_progress(before);
	}
	others = others || pending_ != NO_TOKEN;
	end_of_items("statement");
	return others ? NO_TOKEN : directive;
}

// An indented block that nothing opens, whose statements are kept for the
// tools: an Error node around the Block. After a line that failed it is a
// consequence of that error, and its own errors are not reported.
TreeBuilder::Done Parser::stray_block() {
	// What failed right before it, as annotations without a declaration do, is
	// not of this line.
	const bool quiet = previous_line_failed_ || line_failed_;
	line_failed_ = false;
	const Start outer = start();
	const Start body = start();
	if (!quiet && !lines_.check_misaligned()) {
		report(at(), "This line is indented deeper, but the one before it begins no block.", code::INDENT);
	}
	silent_ += quiet;
	lines_.enter_stray_block();
	statements();
	close_block();
	silent_ -= quiet;
	finish_or_drop(body, NodeKind::Block);
	return finish_or_missing(outer, NodeKind::Error);
}

TreeBuilder::Done Parser::statement() {
	pending_ = NO_TOKEN;
	const Level level(*this);
	if (level.too_deep()) {
		too_deep_error(at());
		return take_too_deep_block();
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
			type_and_value(is_const, slots, attrs);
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
			if (!at_line_end() && !at_kind(TokenKind::Semicolon)) {
				expression();
				slots = bit(slot::Single::Value);
			}
			done = finish(node, NodeKind::ReturnStmt, slots);
			end_of_statement();
			return done;
		}
		case TokenKind::Assert: {
			advance();
			const TokenIndex open = open_brackets(TokenKind::ParenOpen);
			expression();
			if (comma(open) && at_item(open)) {
				expression();
				comma(open);
			}
			close_brackets(open);
			done = finish(node, NodeKind::AssertStmt);
			end_of_statement();
			return done;
		}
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

	const TokenIndex first = at();
	const TreeBuilder::Done value = expression();
	const TokenKind op = peek();
	if (op == TokenKind::Equal || compound_operator(op) != TokenKind::EndOfFile) {
		advance();
		expression();
		done = finish(node, NodeKind::AssignStmt, bit(slot::Assign::Target) | bit(slot::Assign::Value));
	} else {
		if (value.kind == NodeKind::Lambda || (value.kind == NodeKind::Paren && value.event == lambda_)) {
			report(first, "Nothing calls a function that stands alone. Give it to a variable, as in \"var f = func(): ...\".", code::MISPLACED);
		}
		done = finish(node, NodeKind::ExprStmt, bit(slot::Single::Value));
	}
	end_of_statement();
	return done;
}

// Whether `elif` or `else` follows a branch: at the cursor, or, where the body
// of a lambda on one line ends with the branch, on the next line (spec 01 §1.2
// items 3 and 4), which then goes on with that body. An `else` without a colon
// there is that of a conditional expression around the lambda.
bool Parser::at_branch(TokenKind p_kind) {
	const TokenIndex next = lines_.in_line() ? lines_.next_line() : NO_TOKEN;
	if (next != NO_TOKEN && tokens().kind(next) == p_kind && (p_kind != TokenKind::Else || tokens().kind(tokens().next_syntax(next)) == TokenKind::Colon)) {
		builder_.consume_until(lines_.resume_line());
		line_failed_ = false;
	}
	return at_kind(p_kind);
}

// `if c:`, then each `elif` and an `else`. The branches are one list, and all
// of them one level (spec 01 §1.1 item 5).
TreeBuilder::Done Parser::if_statement(const Start &p_node) {
	const TokenIndex keyword = at();
	const auto branch = [&]() {
		const Start node = start();
		advance();
		expression();
		expect(TokenKind::Colon, "\":\"");
		block(Body::If);
		finish(node, NodeKind::IfBranch, bit(slot::Branch::Condition) | bit(slot::Branch::Body));
	};
	branch();
	// By its indentation the branch is the outer `if`'s, in GDScript this one's.
	if (open_ifs_ > 0 && (at_branch(TokenKind::Elif) || at_branch(TokenKind::Else))) {
		report(at(), std::string(token_name(peek())) + " could belong to either \"if\" before it. Write the one-line body as an indented block.", code::DANGLING_ELSE, keyword);
	}
	while (at_branch(TokenKind::Elif)) {
		branch();
	}
	if (at_branch(TokenKind::Else)) {
		const Start node = start();
		advance();
		expect(TokenKind::Colon, "\":\"");
		block();
		finish(node, NodeKind::ElseBranch, bit(slot::Else::Body));
	}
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
	if (!line_failed_ && !at_line_end()) {
		fail(at(), "The first branch of \"match\" begins on the next line.");
	}
	if (open_block()) {
		// No branch after the block goes to an `if` inside it.
		const uint32_t ifs = std::exchange(open_ifs_, 0);
		pending_ = NO_TOKEN;
		while (!block_ends()) {
			if (match(TokenKind::Newline)) {
				continue; // Of a line that failed.
			}
			const TokenIndex before = at();
			if (at_kind(TokenKind::Indent)) {
				// The statements of a block without patterns.
				stray_block();
			} else if (at_kind(TokenKind::At)) {
				ignore_annotation("cannot stand before a branch of \"match\".");
			} else if (at_kind(TokenKind::Pass) && pending_ == NO_TOKEN) {
				const Start pass = start();
				advance();
				finish(pass, NodeKind::PassStmt);
				end_of_line();
			} else if (begins_statement_only()) {
				// So is a statement where a pattern should be.
				const Start error = start();
				report(at(), found("a pattern"));
				statement();
				finish(error, NodeKind::Error);
			} else {
				match_branch();
			}
			make_progress(before);
		}
		end_of_items("branch");
		open_ifs_ = ifs;
		close_block();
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
	pending_ = NO_TOKEN;
	const Start whole = start();
	const Start node = start();
	const Start patterns = start();
	bool statement_line = false;
	patterns_ = true;
	const bool value = !at_word("_") && !at_kind(TokenKind::Var) && !at_kind(TokenKind::BracketOpen) && !at_kind(TokenKind::BraceOpen) && !calls(ahead());
	if (value || call_line()) {
		// The pattern's level, then its expression's, as pattern() counts them.
		const Level level(*this);
		if (level.too_deep()) {
			skip_too_deep();
		} else if (line_failed_ || at_line_end()) {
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
		patterns_ = false;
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
	finish(patterns, NodeKind::List);
	uint8_t slots = bit(slot::MatchBranch::Patterns) | bit(slot::MatchBranch::Body);
	if (at_word("when")) {
		advance();
		expression();
		slots |= bit(slot::MatchBranch::Guard);
	}
	expect(TokenKind::Colon, "\":\"");
	patterns_ = false;
	block();
	finish(node, NodeKind::MatchBranch, slots);
}

bool Parser::calls(Ahead p_at) const {
	return kind(p_at) == TokenKind::Identifier && skip_type_path(p_at) && kind(p_at) == TokenKind::ParenOpen;
}

// Whether the line at the cursor is `A.B(...)` and nothing after it, each
// argument a value: no `_`, `var`, array or dictionary pattern, `..`, field
// `name =` or constructor, which pattern_call() refused (ast.h:522-543).
bool Parser::call_line() const {
	Ahead at = ahead();
	if (!calls(at)) {
		return false;
	}
	skip_type_path(at);
	const TokenIndex close = lines_.closing(at.at());
	if (close == NO_TOKEN) {
		return false;
	}
	bool argument = true;
	for (at.next(); at.at() < close;) {
		const TokenKind token = kind(at);
		if (argument) {
			Ahead after = at;
			if (token == TokenKind::Var || token == TokenKind::BracketOpen || token == TokenKind::BraceOpen || is_word(at, "_") || token == TokenKind::PeriodPeriod || (token == TokenKind::Identifier && (kind(after.next()) == TokenKind::Equal || calls(at)))) {
				return false;
			}
		}
		argument = token == TokenKind::Comma;
		if (!is_opening(token) || !at.skip_brackets()) {
			at.next();
		}
	}
	return kind(at.next()) == TokenKind::Newline;
}

/* Annotations */

// `@name` or `@name(args)`, at the "@": an Annotation node, or an Error node
// after a syntax error, which drops it (old parser.cpp:1914-1940). Its
// arguments are its children, as in cst.h, not a CallLink.
TreeBuilder::Done Parser::annotation(TokenIndex &r_name) {
	const Start node = start();
	advance();
	r_name = at();
	if (!expect(TokenKind::Identifier, "an annotation name")) {
		return finish(node, NodeKind::Error);
	}
	const std::string_view name = tokens().text(r_name);
	const bool type_argument = name == "owner" || name == "parent";
	if (!at_kind(TokenKind::ParenOpen)) {
		if (type_argument || name == "icon" || is_group_annotation(name) || is_warning_region(name) || name == "warning_ignore") {
			expect(TokenKind::ParenOpen, "\"(\"");
			return finish(node, NodeKind::Error);
		}
		return finish(node, NodeKind::Annotation);
	}
	const uint32_t failures = failures_;
	const TokenIndex open = open_brackets(TokenKind::ParenOpen);
	bool named = false;
	if (at_kind(TokenKind::ParenClose) && (is_warning_region(name) || name == "warning_ignore")) {
		fail(at(), found("the name of a warning"));
	}
	while (at_item(open)) {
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
			expression();
		}
		if (!comma(open)) {
			break;
		}
	}
	close_brackets(open);
	if (failures_ != failures) {
		return finish(node, NodeKind::Error);
	}
	if (named) {
		fail(r_name, "The arguments of an annotation have no names.");
		return finish(node, NodeKind::Error);
	}
	return finish(node, NodeKind::Annotation, 0, attr::PARENS);
}

// A directive or an export group.
void Parser::lone_annotation() {
	TokenIndex name = NO_TOKEN;
	if (annotation(name).kind == NodeKind::Error) {
		return;
	}
	if (at_kind(TokenKind::Semicolon)) {
		report(at(), found("the end of the line"));
	}
	end_of_statement();
}

// @warning_ignore before a statement or a branch, an item of what holds these.
// `p_wrong` says that no other can stand there.
void Parser::ignore_annotation(const char *p_wrong) {
	const Start whole = start();
	TokenIndex name = NO_TOKEN;
	if (annotation(name).kind == NodeKind::Error) {
		builder_.abandon(whole.marker);
		return;
	}
	if (tokens().text(name) != "warning_ignore") {
		fail(name, "@" + std::string(tokens().text(name)) + " " + p_wrong, code::MISPLACED);
		finish(whole, NodeKind::Error);
		return;
	}
	builder_.abandon(whole.marker);
	pending_ = name;
	match(TokenKind::Newline);
}

void Parser::annotations_in_line() {
	while (at_kind(TokenKind::At)) {
		TokenIndex name = NO_TOKEN;
		annotation(name);
	}
}

void Parser::nothing_follows(TokenIndex p_name, const char *p_wanted) {
	if (!line_failed_) {
		const uint32_t end = tokens().end(last_);
		error({ end, end }, "@" + std::string(tokens().text(p_name)) + " is for the " + p_wanted + " after it, and none follows.");
	}
}

void Parser::end_of_items(const char *p_items) {
	const TokenIndex pending = std::exchange(pending_, NO_TOKEN);
	if (pending != NO_TOKEN) {
		nothing_follows(pending, p_items);
	}
}

// What else may stand between the annotations and their member is in the List too:
// directives and export groups, after one of these any item that is no declaration,
// and a text where `p_texts` (spec 01 §1.4.1 item 1).
Parser::Annotated Parser::annotations(Members p_members, bool p_texts) {
	annotated_.clear();
	bool any = false;
	bool others = p_texts;
	const TokenIndex first = ahead(1).at();
	const Start list = start();
	while (!line_failed_) {
		const std::string_view name = at_kind(TokenKind::At) ? text_ahead(1) : std::string_view();
		if (!at_kind(TokenKind::At) || stands_alone(name)) {
			others = others || at_kind(TokenKind::At);
			if (!others || !other_item(p_members)) {
				break;
			}
			any = true;
			continue;
		}
		others = p_texts && name == "abstract"; // Any other annotation ends the head, and with it the texts.
		TokenIndex name_token = NO_TOKEN;
		if (annotation(name_token).kind == NodeKind::Error) {
			if (!line_failed_) {
				match(TokenKind::Newline);
			}
			continue;
		}
		const bool leads = !std::exchange(any, true);
		if (name == "warning_ignore") {
			match(TokenKind::Newline);
			continue;
		}
		const std::string written = "@" + std::string(name);
		std::string wrong;
		const char *code = code::ANNOTATION;
		if (p_members == Members::Interface ? name != "readonly" : p_members == Members::Struct) {
			wrong = written + (p_members == Members::Interface ? " cannot stand in an interface." : " cannot stand in a struct.");
		} else if (name == "readonly" && p_members == Members::Class) {
			wrong = written + " is only for the properties of an interface.";
		} else if (name != "abstract" && is_class_annotation(name)) {
			wrong = written + (inner_classes_ == 0 ? " stands before \"class_name\", \"extends\" and the members of the class." : " is for the class of the file, not for an inner class.");
		} else if (name != "readonly" && !starts_with(name, "export") && !is_member_annotation(name)) {
			// Later stages know the members of the @export family.
			wrong = "There is no annotation " + written + ".";
			code = code::UNDECLARED;
		}
		match(TokenKind::Newline);
		if (wrong.empty()) {
			annotated_.push_back(name_token);
			continue;
		}
		report(name_token, std::move(wrong), code);
		go_on();
		if (leads) {
			builder_.abandon(list.marker);
			return Annotated::Dropped;
		}
	}
	if (block_ends()) {
		nothing_follows(first, "declaration");
	}
	if (line_failed_ || block_ends()) {
		builder_.abandon(list.marker);
		return Annotated::Dropped;
	}
	if (!any) {
		builder_.abandon(list.marker);
		return Annotated::None;
	}
	finish(list, NodeKind::List);
	return Annotated::List;
}

// False where its brackets never close.
bool Parser::skip_annotation(Ahead &r_at) const {
	if (kind(r_at.next().next()) == TokenKind::ParenOpen && !r_at.skip_brackets()) {
		return false;
	}
	skip_line_breaks(r_at);
	return true;
}

void Parser::skip_line_breaks(Ahead &r_at) const {
	while (kind(r_at) == TokenKind::Newline) {
		r_at.next();
	}
}

// Whether the @abstract there, at the start of the file, is that of the function or
// class after it, and not the file's (spec 01 §1.4.1 item 1).
bool Parser::abstract_is_members(Ahead p_at) const {
	std::string_view name;
	do {
		if (kind(p_at) == TokenKind::String) {
			skip_line_breaks(p_at.next());
		} else if (!skip_annotation(p_at)) {
			return false;
		}
		Ahead after = p_at;
		name = kind(p_at) == TokenKind::At ? tokens().text(after.next().at()) : std::string_view();
	} while (kind(p_at) == TokenKind::String || name == "warning_ignore" || stands_alone(name));
	if (is_word(p_at, "pub")) {
		p_at.next();
	}
	if (kind(p_at) == TokenKind::Class) {
		return true;
	}
	if (kind(p_at) == TokenKind::Static) {
		p_at.next();
	}
	if (is_word(p_at, "async")) {
		p_at.next();
	}
	return kind(p_at) == TokenKind::Func;
}

bool Parser::at_clause(const Ahead &p_at) const {
	return kind(p_at) == TokenKind::ClassName || kind(p_at) == TokenKind::Extends || is_word(p_at, "implements");
}

// The same of the @warning_ignore at the cursor.
bool Parser::ignore_is_members() const {
	Ahead at = ahead();
	while (true) {
		if (kind(at) == TokenKind::String) {
			skip_line_breaks(at.next());
			continue;
		}
		if (kind(at) != TokenKind::At) {
			return !at_clause(at) && kind(at) != TokenKind::EndOfFile;
		}
		Ahead after = at;
		const std::string_view name = tokens().text(after.next().at());
		const bool files = is_class_annotation(name) && !(name == "abstract" && abstract_is_members(at));
		if ((!files && !is_warning_region(name) && name != "warning_ignore") || !skip_annotation(at)) {
			return true;
		}
	}
}

// Whether the annotation at the cursor stands before the class's header, with
// none but others between them.
bool Parser::annotation_heads_class() const {
	Ahead at = ahead();
	while (kind(at) == TokenKind::At) {
		Ahead after = at;
		if (stands_alone(tokens().text(after.next().at())) || !skip_annotation(at)) {
			return false;
		}
	}
	return at_clause(at);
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
		report(name, "@" + std::string(text) + " is written twice.", code::ANNOTATION, *seen);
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
			report(path, "@icon takes the path of an image, as in \"@icon(\"res://icon.svg\")\".", code::ANNOTATION);
		}
	}
	builder_.abandon(whole.marker);
	match(TokenKind::Newline);
}

/* Classes */

// `class_name A[T]` (where `r_file` is the header of the file's class),
// `extends Base` or `implements A, B` at the cursor, false without one. The
// base is a type path or a script's path. Each stands once, and `implements` last
// but in the block of an inner class (spec 01 §1.4.1). A second is dropped as an
// Error; so is what comes after `implements` where `p_drop`, in the line of an
// inner class, whose slots have the order of the source.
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
		fail(keyword, names ? "The class already has a name." : (extends ? "The class already has a base class." : "The class already has an \"implements\". Write all interfaces there, with \",\" between them."), code::TWICE, seen);
		finish(clause, NodeKind::Error);
		return true;
	}
	seen = keyword;
	const bool late = (names || extends) && class_->implements != NO_TOKEN && (r_file || p_drop);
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
		if (at_kind(TokenKind::String) && peek(1) != TokenKind::Period) {
			const Start path = start();
			advance();
			finish(path, NodeKind::Literal);
		} else if (at_kind(TokenKind::String) || at_kind(TokenKind::Identifier)) {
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

// A string on a line of its own, which is a comment as in GDScript
// (modules/gdscript/gdscript_parser.cpp:798-806, 1182-1190).
void Parser::comment_string() {
	const Start comment = start();
	advance();
	finish(comment, NodeKind::CommentString);
	if (!at_line_end()) {
		fail(at(), "A string used as a comment has a line to itself.");
	}
	match(TokenKind::Newline);
}

void Parser::lone_member_annotation(Members p_members) {
	if (p_members == Members::Class || !is_group_annotation(text_ahead(1))) {
		lone_annotation();
		return;
	}
	const Start dropped = start();
	advance();
	fail(at(), "@" + std::string(tokens().text(at())) + " can only stand in a class.", code::MISPLACED);
	finish(dropped, NodeKind::Error);
	end_of_statement();
}

// What is no declaration, if it is at the cursor.
bool Parser::other_item(Members p_members) {
	if (at_kind(TokenKind::Pass)) {
		const Start pass = start();
		advance();
		finish(pass, NodeKind::PassStmt);
		end_of_statement();
	} else if (at_kind(TokenKind::String) && p_members != Members::Interface) {
		comment_string();
	} else if (at_kind(TokenKind::At) && stands_alone(text_ahead(1))) {
		lone_member_annotation(p_members);
	} else {
		return false;
	}
	return true;
}

void Parser::item(Members p_members, bool p_texts) {
	if (match(TokenKind::Newline)) {
		return;
	}
	if (at_kind(TokenKind::Indent)) {
		stray_block();
	} else if (other_item(p_members)) {
		return;
	} else if (p_members == Members::Class) {
		member(p_texts);
	} else if (p_members == Members::Struct) {
		struct_member();
	} else {
		interface_member();
	}
}

// All but texts and directives (spec 01 §1.4.1 item 1).
bool Parser::ends_header() const {
	return !at_kind(TokenKind::Newline) && !at_kind(TokenKind::Indent) && !at_kind(TokenKind::String) && !(at_kind(TokenKind::At) && is_warning_region(text_ahead(1)));
}

void Parser::misplaced_clause() {
	fail(at(), "\"" + std::string(tokens().text(at())) + "\" comes before the variables and functions of the class.", code::MISPLACED);
}

// After the colon of a class, a struct or an interface.
TreeBuilder::Done Parser::members(Members p_members) {
	const Start body = start();
	if (!line_failed_ && !at_line_end()) {
		member_in_line(p_members);
	} else if (open_block()) {
		const bool of_class = p_members == Members::Class;
		bool seen_member = false;
		while (!block_ends()) {
			const TokenIndex before = at();
			if (of_class && at_kind(TokenKind::ClassName)) {
				fail(at(), "\"class_name\" is for the class of the file. An inner class has its name after \"class\".", code::MISPLACED);
			} else if (of_class && at_clause()) {
				if (seen_member) {
					misplaced_clause();
				} else {
					while (!line_failed_ && head_clause(nullptr, false)) {
					}
					end_of_statement();
				}
			} else {
				seen_member = seen_member || ends_header();
				item(p_members);
			}
			make_progress(before);
		}
		close_block();
	}
	return finish_or_missing(body, NodeKind::Block);
}

// Spec 01 §1.2 item 3. What the line has too much is kept.
void Parser::member_in_line(Members p_members) {
	const uint32_t modifier = at_word("pub") ? 1 : 0;
	if (at_kind(TokenKind::At) || peek(modifier) == TokenKind::Static) {
		report(ahead(modifier).at(), "In the line of its class, struct or interface a member has no annotation and no \"static\". Write it on the next line.");
		go_on();
		annotations_in_line();
	}
	if (at_line_end()) {
		match(TokenKind::Newline);
		return;
	}
	item(p_members);
	while (!line_failed_ && semicolon_) {
		report(at(), found("the end of the line"));
		go_on();
		item(p_members);
	}
	semicolon_ = false;
}

TreeBuilder::Done Parser::file_items() {
	const Start node = start();
	ClassHeader header;
	class_ = &header;
	FileHeader file;
	bool seen_member = false;
	bool ignores = false; // Whether each @warning_ignore before the header is the class's.
	while (!block_ends()) {
		const TokenIndex before = at();
		// Where the annotations of the class can stand (spec 01 §1.4.1 item 1).
		const bool first = !seen_member && file.class_name == NO_TOKEN && header.extends == NO_TOKEN && header.implements == NO_TOKEN;
		const std::string_view name = at_kind(TokenKind::At) ? text_ahead(1) : std::string_view();
		const bool abstract = first && name == "abstract" && abstract_is_members(ahead());
		ignores = ignores || (first && name == "warning_ignore" && !ignore_is_members());
		if (first && !abstract && (is_class_annotation(name) || (ignores && name == "warning_ignore"))) {
			class_annotation(file);
		} else if (!seen_member && at_kind(TokenKind::At) && !stands_alone(name) && annotation_heads_class()) {
			const Start dropped = start();
			do {
				report(ahead(1).at(), "@" + std::string(text_ahead(1)) + " is for a declaration, and what follows is the header of the class.", code::MISPLACED);
				TokenIndex token = NO_TOKEN;
				annotation(token);
				match(TokenKind::Newline);
			} while (at_kind(TokenKind::At) && !(first && is_class_annotation(text_ahead(1))) && !stands_alone(text_ahead(1)));
			finish(dropped, NodeKind::Error);
		} else if (at_clause()) {
			if (seen_member) {
				misplaced_clause();
			} else {
				while (!line_failed_ && head_clause(&file, false)) {
				}
				end_of_statement();
			}
		} else {
			seen_member = seen_member || ends_header();
			item(Members::Class, abstract);
		}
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
	const TokenIndex open = advance();
	do {
		const Start param = start();
		if (!expect_name("a type parameter name")) {
			builder_.abandon(param.marker);
			continue;
		}
		if (match(TokenKind::Colon)) {
			do {
				if (at_kind(TokenKind::Identifier)) {
					type_path();
				} else {
					builder_.missing();
					fail(at(), found("a type name"));
				}
			} while (match(TokenKind::Ampersand));
		}
		finish(param, NodeKind::TypeParam);
	} while (comma(open) && at_item(open));
	close_brackets(open);
	finish(list, NodeKind::List);
	return true;
}

// After "class": the name, the header and a block of members (spec §2.1,
// §4.1). One level deeper than the class around it.
TreeBuilder::Done Parser::inner_class(const Start &p_decl, uint8_t p_slots, uint8_t p_attrs) {
	const Level level(*this);
	if (level.too_deep()) {
		// Reported at the name, as before; the name stays the class's.
		too_deep_error(at());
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
	members(Members::Class);
	inner_classes_--;
	class_ = outer;
	return finish(p_decl, NodeKind::ClassDecl, p_slots | bit(slot::Class::Body), p_attrs);
}

/* Members */

// With its annotations, `pub`, `static` and `async`, which the declaration
// owns (cst.h). Every declaration kind has its Annotations at slot 0.
TreeBuilder::Done Parser::member(bool p_texts) {
	const Start decl = start();
	uint8_t slots = 0;
	std::vector<TokenIndex> names;
	if (at_kind(TokenKind::At)) {
		const Annotated annotated = annotations(Members::Class, p_texts);
		if (annotated == Annotated::Dropped) {
			return unfinished(decl, line_failed_);
		}
		slots = annotated == Annotated::List ? bit(slot::Var::Annotations) : 0;
		names = annotated_;
	}
	if (took(decl) && at_clause()) {
		misplaced_clause();
		return unfinished(decl, true);
	}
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
		fail(at(), at_kind(TokenKind::Static) ? "\"static\" comes before \"async\", as in \"static async func\"." : "Only functions can be async.");
		return unfinished(decl, true);
	}
	if (is_static && !at_kind(TokenKind::Func) && !at_kind(TokenKind::Var)) {
		// A constant is static anyway, so it stays in the tree, without a mark.
		if (!at_kind(TokenKind::Const) || !names.empty()) {
			fail(at(), "Only variables and functions can be static.", code::MISPLACED);
			return unfinished(decl, true);
		}
		report(at(), "Only variables and functions can be static.", code::MISPLACED);
		attrs &= uint8_t(~attr::STATIC);
	}
	for (const TokenIndex name : names) {
		const std::string_view text = tokens().text(name);
		if ((text == "rpc" || text == "abstract") && !at_kind(TokenKind::Func) && !(text == "abstract" && at_kind(TokenKind::Class))) {
			fail(name, text == "rpc" ? "@rpc is for functions." : "@abstract is for classes and functions.", code::ANNOTATION);
			return unfinished(decl, true);
		}
	}

	if (at_kind(TokenKind::Class)) {
		for (const TokenIndex name : names) {
			if (tokens().text(name) != "abstract") {
				fail(name, "A class cannot have @" + std::string(tokens().text(name)) + ".", code::ANNOTATION);
				return unfinished(decl, true);
			}
		}
		advance();
		return inner_class(decl, slots, attrs & attr::PUB);
	}
	// What a static member has, belongs to no object: of the annotations of members, only `@late`
	// is for it too (spec 02 §2.5). The member stays, for those that name it.
	const auto static_annotations = [&](const char *p_member) {
		const auto name = std::find_if(names.begin(), names.end(), [&](TokenIndex p_token) { return tokens().text(p_token) != "late"; });
		if (is_static && name != names.end()) {
			report(*name, std::string(p_member) + " cannot have @" + std::string(tokens().text(*name)) + ".", code::ANNOTATION);
		}
	};
	if (match(TokenKind::Var)) {
		static_annotations("A static variable");
		return member_var(decl, slots, attrs);
	}

	const char *plain = at_kind(TokenKind::Const) ? "A constant" : (at_word("interface") ? "An interface" : (at_word("struct") ? "A struct" : (at_kind(TokenKind::Enum) ? "An enum" : (at_kind(TokenKind::Signal) ? "A signal" : nullptr))));
	for (const TokenIndex name : names) {
		if (plain && !(at_kind(TokenKind::Signal) && tokens().text(name) == "reflect")) {
			fail(name, std::string(plain) + " cannot have @" + std::string(tokens().text(name)) + ".", code::ANNOTATION);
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
				fail(name, "@" + std::string(text) + " is for variables.", code::ANNOTATION);
				return unfinished(decl, true);
			}
		}
		static_annotations("A static function");
		advance();
		const auto abstract = std::find_if(names.begin(), names.end(), [&](TokenIndex p_token) { return tokens().text(p_token) == "abstract"; });
		return member_func(decl, slots, attrs, abstract == names.end() ? NO_TOKEN : *abstract);
	}
	fail(at(), found("a declaration"));
	return unfinished(decl, slots != 0 || attrs != 0);
}

// `[ ":" type ] [ ( "=" | ":=" ) expr ]` after the name of a variable or, with a
// value in any case, of a constant.
void Parser::type_and_value(bool p_const, uint8_t &r_slots, uint8_t &r_attrs) {
	if (match(TokenKind::Colon)) {
		if (at_kind(TokenKind::Equal)) {
			r_attrs |= attr::INFERRED;
		} else {
			type();
			r_slots |= bit(slot::Var::Type);
			if (at_kind(TokenKind::Colon) && peek(1) == TokenKind::Equal) {
				report(at(), "\":=\" works out the type. Leave out the type before it, or write \"=\".");
				advance();
			}
		}
	}
	if (p_const) {
		expect(TokenKind::Equal, "\"=\"");
	} else if (!match(TokenKind::Equal)) {
		return;
	}
	expression();
	r_slots |= bit(slot::Var::Initializer);
}

// After "var": the name, the type, the value and the accessors.
TreeBuilder::Done Parser::member_var(const Start &p_decl, uint8_t p_slots, uint8_t p_attrs) {
	expect_name("a variable name");
	// Without a type, the accessors may follow the colon, as in GDScript
	// (modules/gdscript/gdscript_parser.cpp:1249-1270).
	const bool untyped = at_kind(TokenKind::Colon) && (peek(1) == TokenKind::Newline || (peek(2) == TokenKind::Equal && (is_word(ahead(1), "set") || is_word(ahead(1), "get"))));
	if (!untyped) {
		type_and_value(false, p_slots, p_attrs);
	}
	bool in_line = true;
	// After the block of a lambda they may follow on a line of their own.
	lines_.resume(TokenKind::Colon);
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
	type_and_value(true, p_slots, p_attrs);
	const TreeBuilder::Done done = finish(p_decl, NodeKind::ConstDecl, p_slots, p_attrs);
	end_of_statement();
	return done;
}

// After "func": the name, the parameters, the return type and the body. An
// abstract function has no colon and no body, as in GDScript
// (modules/gdscript/gdscript_parser.cpp:1773-1774).
TreeBuilder::Done Parser::member_func(const Start &p_decl, uint8_t p_slots, uint8_t p_attrs, TokenIndex p_abstract) {
	expect_name("a function name");
	p_slots |= type_params() ? bit(slot::Func::TypeParams) : 0;
	opens_on_next_line(TokenKind::ParenOpen);
	in_method_ = true;
	const Optional optional = params();
	p_slots |= bit(slot::Func::Params);
	if (match(TokenKind::Arrow)) {
		type();
		p_slots |= bit(slot::Func::Return);
	}
	const bool body = p_abstract == NO_TOKEN || at_kind(TokenKind::Colon);
	if (p_abstract != NO_TOKEN && body && !(p_attrs & attr::STATIC)) {
		report(p_abstract, "A function with @abstract has no body.", code::ANNOTATION);
	}
	check_optional(optional, body);
	if (body) {
		expect(TokenKind::Colon, "\":\"");
		block(Body::Function);
		p_slots |= bit(slot::Func::Body);
	}
	in_method_ = false;
	const TreeBuilder::Done done = finish(p_decl, NodeKind::FuncDecl, p_slots, p_attrs);
	if (!body) {
		end_of_statement();
	}
	return done;
}

// Spec 01 §1.4.1 item 2: the `(` of a function and the `{` of an enum.
void Parser::opens_on_next_line(TokenKind p_open) {
	const TokenIndex next = lines_.next_line();
	if (next != NO_TOKEN && tokens().kind(next) == p_open) {
		advance();
	}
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
		report(p_optional.elided, "\"= ...\" is for functions without a body. Write the default value here.", code::MISPLACED);
	} else if (!p_body && p_optional.value != NO_TOKEN) {
		report(p_optional.value, "A function without a body does not say the default value. Write \"= ...\" instead.", code::MISPLACED);
	}
}

// Parameters in parentheses; the List owns both.
Parser::Optional Parser::params() {
	const Start list = start();
	Optional optional;
	const TokenIndex open = open_brackets(TokenKind::ParenOpen);
	bool after_rest = false;
	while (at_item(open)) {
		const Start param = start();
		const TokenIndex first = at();
		uint8_t slots = 0;
		if (after_rest) {
			report(at(), "The parameter with \"...\" takes all further arguments, so it has to be the last.", code::PARAM_ORDER);
		}
		const bool is_rest = match(TokenKind::Ellipsis);
		uint8_t attrs = is_rest ? attr::REST : 0;
		expect_name("a parameter name");
		// `speed := 5.0` takes the type of its default value, as in GDScript
		// (modules/gdscript/gdscript_parser.cpp:1523-1526; ed1daf0).
		if (match(TokenKind::Colon)) {
			if (at_kind(TokenKind::Equal)) {
				attrs |= attr::INFERRED;
			} else if (!at_kind(TokenKind::Comma) && !at_kind(TokenKind::ParenClose)) {
				type();
				slots |= bit(slot::Param::Type);
			}
		}
		if (at_kind(TokenKind::Equal) && is_rest) {
			report(at(), "The parameter with \"...\" takes all further arguments, so it has no default value.", code::MISPLACED);
			drop_value();
			attrs &= uint8_t(~attr::INFERRED);
		} else if (match(TokenKind::Equal)) {
			const TokenIndex value = at();
			if (match(TokenKind::Ellipsis)) {
				if (!(slots & bit(slot::Param::Type))) {
					report(value, "Write the type of the parameter, as in \"x: int = ...\".", code::MISPLACED);
				}
				attrs = attr::ELIDED;
				optional.elided = std::min(optional.elided, value);
			} else {
				expression();
				slots |= bit(slot::Param::Default);
				optional.value = std::min(optional.value, value);
			}
		} else if (!is_rest && !line_failed_ && (optional.elided != NO_TOKEN || optional.value != NO_TOKEN)) {
			report(first, "A parameter before this one can be left out, so this one needs a default value too.", code::PARAM_ORDER);
		}
		finish_or_drop(param, NodeKind::Param, slots, attrs);
		after_rest = is_rest;
		if (!comma(open)) {
			break;
		}
	}
	close_brackets(open);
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
	const TokenIndex open = open_brackets(TokenKind::ParenOpen);
	bool first = !p_signal;
	while (at_item(open) || (first && !line_failed_)) {
		first = false;
		const Start field = start();
		if (p_signal && at_kind(TokenKind::Ellipsis)) {
			report(at(), "A signal cannot have a parameter with \"...\".", code::MISPLACED);
			const Start rest = start();
			advance();
			finish(rest, NodeKind::Error);
		}
		if (!expect(TokenKind::Identifier, p_signal ? "a parameter name" : "the name of a field")) {
			unfinished(field, true);
			if (!comma(open)) {
				break;
			}
			continue;
		}
		if (p_signal && !at_kind(TokenKind::Colon)) {
			if (at_kind(TokenKind::Comma) || at_kind(TokenKind::ParenClose) || at_kind(TokenKind::Equal)) {
				report(at(), "A signal's parameter needs a type, as in \"a: int\".");
			}
			builder_.missing();
		} else if (!expect(TokenKind::Colon, "\":\" and the type of the field") || (p_signal && at_kind(TokenKind::Equal))) {
			builder_.missing();
		} else {
			type();
		}
		if (p_signal && at_kind(TokenKind::Equal)) {
			report(at(), "A signal's parameter cannot have a default value.", code::MISPLACED);
			drop_value();
		}
		finish(field, NodeKind::Field, bit(slot::Field::Type));
		if (!comma(open)) {
			break;
		}
	}
	close_brackets(open);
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
	if (open_block()) {
		while (!block_ends()) {
			const TokenIndex before = at();
			if (at_kind(TokenKind::Indent)) {
				stray_block();
			} else if (peek(1) == TokenKind::Equal) {
				// Each may end in a comma, and more follow it on the line, but
				// after a `;` nothing does.
				named_accessors(true, setter, getter);
				semicolons();
				end_of_line();
			} else {
				accessor(setter, getter);
			}
			make_progress(before);
		}
		close_block();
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
		report(at(), text_ahead(1) == "set" ? "\"set\" cannot be async. Move the part that waits into an async function, and start it with \".detach()\"." : "\"get\" cannot be async, because its value is needed at once.", code::MISPLACED);
		advance();
	}
	const TokenIndex keyword = at();
	if (!expect(TokenKind::Identifier, "\"get\" or \"set\"")) {
		unfinished(node, is_async);
		end_of_statement();
		return;
	}
	const bool is_set = tokens().text(keyword) == "set";
	if (!is_set && tokens().text(keyword) != "get") {
		fail(keyword, "Expected \"get\" or \"set\", found \"" + std::string(tokens().text(keyword)) + "\".");
		finish(node, NodeKind::Error);
		end_of_statement();
		return;
	}
	uint8_t slots = 0;
	if (is_set) {
		const Start params = start();
		const TokenIndex open = open_brackets(TokenKind::ParenOpen);
		const Start param = start();
		expect_name("the parameter's name");
		finish_or_drop(param, NodeKind::Param);
		close_brackets(open);
		finish_or_missing(params, NodeKind::List);
		slots |= bit(slot::Setter::Params);
	} else if (at_kind(TokenKind::ParenOpen)) {
		// `get():`, which means `get:`.
		close_brackets(advance());
	}
	TokenIndex &taken = is_set ? r_setter : r_getter;
	if (taken != NO_TOKEN) {
		fail(keyword, std::string("The property already has a ") + (is_set ? "\"set\"." : "\"get\"."), code::TWICE, taken);
		finish(node, NodeKind::Error);
		end_of_statement();
		return;
	}
	taken = keyword;
	expect(TokenKind::Colon, "\":\"");
	in_method_ = true;
	block();
	in_method_ = false;
	slots |= is_set ? bit(slot::Setter::Body) : bit(slot::Getter::Body);
	finish(node, is_set ? NodeKind::SetterDecl : NodeKind::GetterDecl, slots);
}

// `set = f` or `get = g`, separated by commas, and in a block a comma may end
// the line, as in GDScript (modules/gdscript/gdscript_parser.cpp:1353-1360).
void Parser::named_accessors(bool p_in_block, TokenIndex &r_setter, TokenIndex &r_getter) {
	do {
		const Start node = start();
		const TokenIndex keyword = at();
		expect(TokenKind::Identifier, "\"get\" or \"set\"");
		const bool is_set = tokens().text(keyword) == "set";
		if (!line_failed_ && !is_set && tokens().text(keyword) != "get") {
			fail(keyword, "Expected \"get\" or \"set\", found \"" + std::string(tokens().text(keyword)) + "\".");
		}
		expect(TokenKind::Equal, "\"=\"");
		expect(TokenKind::Identifier, "a function name");
		if (line_failed_) {
			unfinished(node, true);
			return;
		}
		TokenIndex &taken = is_set ? r_setter : r_getter;
		if (taken != NO_TOKEN) {
			fail(keyword, std::string("The property already has a ") + (is_set ? "\"set\"." : "\"get\"."), code::TWICE, taken);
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
	opens_on_next_line(TokenKind::BraceOpen);
	const Start values = start();
	const TokenIndex open = open_brackets(TokenKind::BraceOpen);
	bool numbers = false;
	bool payloads = false;
	while (at_item(open)) {
		const Start value = start();
		uint8_t slots = 0;
		if (!(named ? expect(TokenKind::Identifier, "the name of a value") : expect_name("the name of a value"))) {
			builder_.abandon(value.marker);
			if (!comma(open)) {
				break;
			}
			continue;
		}
		// Spec 02 §2.1.4.
		const char *const mixed = "In one enum, either all values have numbers or some carry data, as in \"Fire(heat: int)\", but not both.";
		if (at_kind(TokenKind::ParenOpen)) {
			if (!named || numbers) {
				report(at(), named ? mixed : "Only the values of an enum with a name can carry data.", code::MISPLACED);
			}
			payloads = true;
			fields(false);
			slots |= bit(slot::EnumValue::Payload);
		}
		if (at_kind(TokenKind::Equal) && payloads) {
			report(at(), slots ? "An enum value has a number or carries data, not both." : mixed, code::MISPLACED);
			const Start number = start();
			advance();
			expression();
			finish(number, NodeKind::Error);
		} else if (match(TokenKind::Equal)) {
			numbers = true;
			expression();
			slots |= bit(slot::EnumValue::Value);
		}
		finish(value, NodeKind::EnumValue, slots);
		if (!comma(open)) {
			break;
		}
	}
	close_brackets(open);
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
	members(Members::Struct);
	return finish(p_decl, NodeKind::StructDecl, p_slots | bit(slot::Struct::Body), p_attrs);
}

// Whether the cursor stands before what is a declaration elsewhere.
bool Parser::begins_declaration() const {
	switch (peek()) {
		case TokenKind::Var:
		case TokenKind::Const:
		case TokenKind::Enum:
		case TokenKind::Signal:
		case TokenKind::Static:
		case TokenKind::Func:
		case TokenKind::Class:
		case TokenKind::ClassName:
		case TokenKind::Extends:
			return true;
		default:
			return at_word("pub") || ((at_word("struct") || at_word("interface")) && peek(1) == TokenKind::Identifier);
	}
}

// A field or a method with its annotations. The names in a method find the
// struct's own first, which later stages decide from where the method stands.
void Parser::struct_member() {
	const Start member = start();
	uint8_t slots = 0;
	if (at_kind(TokenKind::At)) {
		const Annotated annotated = annotations(Members::Struct);
		if (annotated == Annotated::Dropped) {
			unfinished(member, line_failed_);
			return;
		}
		slots = annotated == Annotated::List ? bit(slot::Var::Annotations) : 0;
	}
	if (at_word("pub")) {
		fail(at(), "The fields and functions of a struct are always public. Leave out \"pub\".", code::MISPLACED);
		unfinished(member, true);
		end_of_statement();
		return;
	}
	uint8_t attrs = 0;
	if (match(TokenKind::Var)) {
		expect_name("a field name");
		type_and_value(false, slots, attrs);
		if (at_kind(TokenKind::Colon)) {
			fail(at(), "A field of a struct cannot have \"get\" or \"set\".", code::MISPLACED);
		}
		finish(member, NodeKind::VarDecl, slots, attrs);
		end_of_statement();
		return;
	}
	if (!at_kind(TokenKind::Func) && !at_kind(TokenKind::Static) && !at_word("async")) {
		fail(at(), found("\"var\" or \"func\""), begins_declaration() ? code::MISPLACED : code::EXPECTED);
		unfinished(member, slots != 0);
		end_of_statement();
		return;
	}
	if (at_kind(TokenKind::Static) && peek(1) == TokenKind::Var) {
		fail(at(), "A struct cannot have static variables.", code::MISPLACED);
		unfinished(member, true);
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
	members(Members::Interface);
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
		const Annotated annotated = annotations(Members::Interface);
		if (annotated == Annotated::Dropped) {
			unfinished(member, line_failed_);
			return;
		}
		readonly = !annotated_.empty();
		slots = annotated == Annotated::List ? bit(slot::Var::Annotations) : 0;
	}
	if (match(TokenKind::Var)) {
		expect_name("a property name");
		expect(TokenKind::Colon, "\":\" and the property's type");
		type();
		if (at_kind(TokenKind::Equal)) {
			report(at(), "A property in an interface has no value. The class that implements it gives one.", code::MISPLACED);
			drop_value();
		}
		if (at_kind(TokenKind::Colon)) {
			fail(at(), "A property in an interface has no \"get\" or \"set\". Only @readonly can stand before it.", code::MISPLACED);
		}
		finish(member, NodeKind::VarDecl, slots | bit(slot::Var::Type));
		end_of_statement();
		return;
	}
	if (at_word("pub")) {
		fail(at(), "Everything in an interface is public. Leave out \"pub\".", code::MISPLACED);
		unfinished(member, true);
		end_of_statement();
		return;
	}
	if (readonly) {
		fail(at(), "@readonly is only for the properties of an interface.", code::ANNOTATION);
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
	if (!match(TokenKind::Func)) {
		fail(at(), found(attrs ? "\"func\"" : "\"var\", \"signal\" or \"func\""), begins_declaration() ? code::MISPLACED : code::EXPECTED);
		unfinished(member, slots != 0 || attrs != 0);
		end_of_statement();
		return;
	}
	expect_name("a method name");
	slots |= type_params() ? bit(slot::Func::TypeParams) : 0;
	opens_on_next_line(TokenKind::ParenOpen);
	check_optional(params(), false);
	slots |= bit(slot::Func::Params);
	if (match(TokenKind::Arrow)) {
		type();
		slots |= bit(slot::Func::Return);
	}
	if (at_kind(TokenKind::Colon)) {
		fail(at(), "A function in an interface has no body. The class that implements it writes one.", code::MISPLACED);
	}
	finish(member, NodeKind::FuncDecl, slots, attrs);
	end_of_statement();
}

} // namespace petrichor::compiler::syntax
