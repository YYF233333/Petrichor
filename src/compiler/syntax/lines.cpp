#include "compiler/syntax/lines.h"

#include <algorithm>

namespace petrichor::compiler::syntax {

Lines::Lines(base::FileId p_file, LexResult &r_lexed, bool p_lines) :
		file_(p_file), tokens_(r_lexed.tokens), pairs_(r_lexed.brackets), layers_{ { Reads::Block } } {
	cursor_ = is_trivia(tokens_.kind(0)) ? tokens_.next_syntax(0) : 0;
	line_start_ = p_lines;
	line_first_ = cursor_;
	width_ = indentation(cursor_);
	set_edge();
}

Ahead &Ahead::next() {
	const TokenArray &tokens = lines_.tokens_;
	const TokenKind kind = tokens.kind(token_);
	if (kind == TokenKind::EndOfFile) {
		return *this;
	}
	if (is_opening(kind)) {
		open_ += lines_.closing(token_) != NO_TOKEN;
	} else if (is_closing(kind) && open_ > 0) {
		open_--;
	}
	do {
		lines_.reads_++;
		token_ = tokens.next_syntax(token_);
	} while (tokens.kind(token_) == TokenKind::Newline && (open_ > 0 || lines_.brackets() != NO_TOKEN));
	return *this;
}

bool Ahead::skip_brackets() {
	const TokenIndex close = lines_.closing(token_);
	if (close == NO_TOKEN) {
		return false;
	}
	open_++;
	token_ = close;
	next();
	return true;
}

TokenIndex Lines::closing(TokenIndex p_open) const {
	const auto pair = std::lower_bound(pairs_.begin(), pairs_.end(), p_open, [](const Bracket &p_pair, TokenIndex p_token) { return p_pair.open < p_token; });
	return pair != pairs_.end() && pair->open == p_open ? pair->close : NO_TOKEN;
}

bool Lines::advance() {
	if (over_) {
		over_ = false;
		set_edge();
		return true;
	}
	const TokenKind kind = tokens_.kind(cursor_);
	if (edge_ != NO_EDGE || kind == TokenKind::EndOfFile || (kind == TokenKind::Newline && in_line())) {
		return false;
	}
	if (is_opening(kind)) {
		push_brackets(cursor_);
	} else if (is_closing(kind)) {
		// Its own, as settle() left those that are never closed.
		layers_.pop_back();
		brackets_--;
	}
	reads_++;
	line_start_ = kind == TokenKind::Newline;
	cursor_ = line_start_ ? take_line_break() : tokens_.next_syntax(cursor_);
	line_first_ = line_start_ ? cursor_ : line_first_;
	width_ = line_start_ ? indentation(cursor_) : 0;
	ended_deeper_ = false;
	settle();
	return true;
}

/* Layers */

void Lines::enter_line() {
	layers_.push_back({ Reads::Line });
	set_edge();
}

void Lines::leave_line() {
	layers_.pop_back();
	settle();
	// Where a block ended the Line, it ended the statement around it too, unless
	// brackets go on.
	over_ = line_start_ && layers_.back().reads == Reads::Block;
	set_edge();
}

bool Lines::ends_outside(TokenKind p_kind) const {
	return brackets_ > 0 && (is_closing(p_kind) || p_kind == TokenKind::Comma);
}

// The first token of the next line of code. A line of nothing but closing
// brackets that close none (they are trivia) is none.
TokenIndex Lines::line_after(TokenIndex p_newline) const {
	TokenIndex first = tokens_.next_syntax(p_newline);
	while (tokens_.kind(first) == TokenKind::Newline) {
		first = tokens_.next_syntax(first);
	}
	return first;
}

// Of the Newline at the cursor: the first token after it.
TokenIndex Lines::take_line_break() {
	const TokenIndex first = line_after(cursor_);
	for (TokenIndex token = cursor_ + 1; token < first; token++) {
		if (tokens_.kind(token) == TokenKind::Newline) {
			tokens_.join_line(token);
		}
	}
	return first;
}

bool Lines::opens_block(TokenIndex p_newline) const {
	if (tokens_.kind(p_newline) != TokenKind::Newline) {
		return false;
	}
	const TokenIndex first = line_after(p_newline);
	const TokenKind kind = tokens_.kind(first);
	return kind != TokenKind::EndOfFile && !ends_outside(kind) && indentation(first) > base_width();
}

bool Lines::enter_block(bool p_flat) {
	if (edge_ != NO_EDGE || !opens_block(cursor_)) {
		return false;
	}
	// The block of a lambda goes on until a line of the block around it.
	const uint32_t width = indentation(line_after(cursor_));
	layers_.push_back({ Reads::Block, width, in_line() ? base_width() + 1 : width, p_flat });
	return true;
}

void Lines::enter_stray_block() {
	layers_.push_back({ Reads::Block, width_, width_ });
	ended_deeper_ = false;
	set_edge();
}

void Lines::leave_block() {
	ended_deeper_ = line_start_ && width_ < layers_.back().width;
	layers_.pop_back();
	set_edge();
}

bool Lines::at_outer() const {
	return edge_ == NO_EDGE && layers_.back().reads != Reads::Brackets && ends_outside(tokens_.kind(cursor_));
}

bool Lines::resume(TokenKind p_kind) {
	if (!over_ || tokens_.kind(cursor_) != p_kind || width_ != layers_.back().width) {
		return false;
	}
	check_indentation();
	over_ = false;
	line_start_ = false;
	set_edge();
	return true;
}

TokenIndex Lines::next_line() const {
	if (peek() != TokenKind::Newline) {
		return NO_TOKEN;
	}
	const TokenIndex first = line_start_ ? cursor_ : line_after(cursor_);
	return indentation(first) == base_width() ? first : NO_TOKEN;
}

bool Lines::enclosed() const {
	size_t layer = layers_.size() - 1;
	while (layers_[layer].reads == Reads::Line) {
		layer--;
	}
	return layers_[layer].reads == Reads::Brackets;
}

TokenIndex Lines::resume_line() {
	if (!line_start_) {
		cursor_ = take_line_break();
		line_first_ = cursor_;
		width_ = indentation(cursor_);
	}
	check_indentation();
	line_start_ = false;
	set_edge();
	return cursor_;
}

/* Brackets */

void Lines::push_brackets(TokenIndex p_open) {
	while (pairs_[pair_].open < p_open) {
		pair_++;
	}
	const Bracket &pair = pairs_[pair_];
	brackets_++;
	Layer layer{ Reads::Brackets };
	layer.brackets = &pair;
	if (layer.unclosed()) {
		layer.width = line_indentation();
	}
	layers_.push_back(layer);
}

// Moves the cursor past the line breaks inside brackets, and leaves those that
// the text never closes where they are taken as closed: at a closing bracket,
// which closes others, and before the next statement.
void Lines::settle() {
	while (layers_.back().reads == Reads::Brackets) {
		const TokenKind kind = tokens_.kind(cursor_);
		if (is_closing(kind) && layers_.back().unclosed()) {
			give_up(layers_.size() - 1, tokens_.offset(cursor_));
		} else if (line_start_ || kind == TokenKind::EndOfFile) {
			const TokenIndex newline = tokens_.previous_syntax(cursor_);
			give_up(first_ended(newline, cursor_), tokens_.offset(newline));
			break;
		} else if (kind == TokenKind::Newline) {
			give_up(first_ended(cursor_, line_after(cursor_)), tokens_.offset(cursor_));
			if (layers_.back().reads == Reads::Brackets) {
				const TokenIndex newline = cursor_;
				cursor_ = take_line_break();
				tokens_.join_line(newline);
				line_first_ = cursor_;
				reads_++;
			}
		} else {
			break;
		}
	}
	set_edge();
}

// What stands at the start of a line in a statement rather than in an
// expression that goes on.
bool Lines::begins_statement(TokenKind p_kind) {
	switch (p_kind) {
		case TokenKind::EndOfFile:
		case TokenKind::At:
		case TokenKind::Assert:
		case TokenKind::Break:
		case TokenKind::Breakpoint:
		case TokenKind::Class:
		case TokenKind::ClassName:
		case TokenKind::Const:
		case TokenKind::Continue:
		case TokenKind::Enum:
		case TokenKind::Extends:
		case TokenKind::For:
		case TokenKind::If:
		case TokenKind::Pass:
		case TokenKind::Return:
		case TokenKind::Signal:
		case TokenKind::Static:
		case TokenKind::Var:
		case TokenKind::While:
			return true;
		default:
			return false;
	}
}

// Between two lines inside brackets, which `p_newline` separates: the outermost
// layer of brackets that end there, as the text never closes them and the second
// line looks like the next statement. It does unless it begins with a closing
// bracket, if it is indented no more than the line the bracket stands on or
// begins as a statement does. While the parser skips tokens after an error, a
// line also ends at a colon, which a block follows, and in parentheses. What is
// in brackets that do close is never read so.
size_t Lines::first_ended(TokenIndex p_newline, TokenIndex p_first) const {
	const TokenKind kind = tokens_.kind(p_first);
	size_t first = layers_.size();
	if (is_closing(kind) || !layers_.back().unclosed()) {
		return first;
	}
	const bool statement = begins_statement(kind) || (recovering_ && tokens_.kind(tokens_.previous_syntax(p_newline)) == TokenKind::Colon);
	const uint32_t width = indentation(p_first);
	const auto ended = [&](const Layer &p_layer) {
		return p_layer.unclosed() && (statement || width <= p_layer.width || (recovering_ && tokens_.kind(p_layer.brackets->open) == TokenKind::ParenOpen));
	};
	while (ended(layers_[first - 1])) {
		first--;
	}
	return first;
}

// Leaves the layers from `p_layer` on, all of them brackets that the text never
// closes, each with an error, taken as closed at `p_offset`.
void Lines::give_up(size_t p_layer, uint32_t p_offset) {
	for (; layers_.size() > p_layer; layers_.pop_back(), brackets_--) {
		const TokenIndex open = layers_.back().brackets->open;
		const base::Span span = tokens_.span(open);
		error(span, "\"" + std::string(tokens_.text(open)) + "\" is never closed.", code::BRACKET);
		recovered_.push_back({ span.begin, p_offset });
	}
}

bool Lines::give_up_line() {
	if (!layers_.back().unclosed() || tokens_.kind(layers_.back().brackets->open) != TokenKind::ParenOpen) {
		return false;
	}
	TokenIndex newline = cursor_ - 1;
	while (tokens_.kind(newline) != TokenKind::LineGap && is_trivia(tokens_.kind(newline))) {
		newline--;
	}
	if (tokens_.kind(newline) != TokenKind::LineGap) {
		return false;
	}
	tokens_.split_line(newline);
	cursor_ = newline;
	give_up(layers_.size() - 1, tokens_.offset(newline));
	settle();
	return true;
}

/* Lines */

void Lines::set_edge() {
	edge_ = NO_EDGE;
	const Layer &layer = layers_.back();
	if (layer.reads == Reads::Brackets) {
		line_start_ = false;
		over_ = false;
		return;
	}
	if (over_) {
		edge_ = TokenKind::Newline;
		return;
	}
	const TokenKind kind = tokens_.kind(cursor_);
	if (!line_start_ || kind == TokenKind::EndOfFile) {
		return;
	}
	if (layer.reads == Reads::Line) {
		edge_ = TokenKind::Newline;
		return;
	}
	if (ends_outside(kind) || width_ < layer.least) {
		edge_ = TokenKind::Dedent;
		return;
	}
	if (width_ < layer.width || (width_ > layer.width && !layer.flat)) {
		edge_ = TokenKind::Indent;
	}
	check_indentation();
}

uint32_t Lines::base_width() const {
	for (size_t i = layers_.size(); i-- > 0;) {
		if (layers_[i].reads == Reads::Block) {
			return layers_[i].width;
		}
	}
	return 0;
}

uint32_t Lines::indentation(TokenIndex p_token) const {
	return indentation_before(tokens_, p_token).size();
}

// Of the line of code that the cursor is in.
uint32_t Lines::line_indentation() {
	if (measured_ != line_first_) {
		measured_ = line_first_;
		line_width_ = indentation(line_first_);
	}
	return line_width_;
}

// Whether the line at the cursor begins with spaces where the file uses tabs, or
// the other way round. Asked of the lines of blocks alone: in brackets blanks
// only align.
void Lines::check_indentation() {
	if (checked_ == cursor_ || width_ == 0) {
		return;
	}
	checked_ = cursor_;
	const base::Span blanks = indentation_before(tokens_, cursor_);
	const std::string_view indentation = tokens_.source().text().substr(blanks.begin, width_);
	if (indent_char_ == 0) {
		indent_char_ = indentation[0];
	}
	if (indentation.find_first_not_of(indent_char_) != std::string_view::npos) {
		error(blanks, indent_char_ == '\t' ? "This file is indented with tabs, and this line has spaces." : "This file is indented with spaces, and this line has tabs.", code::INDENT);
	}
}

bool Lines::check_misaligned() {
	if (!ended_deeper_ && width_ >= layers_.back().width) {
		return false;
	}
	error(indentation_before(tokens_, cursor_), "The indentation of this line matches no block before it.", code::INDENT);
	return true;
}

void Lines::error(base::Span p_span, std::string p_message, const char *p_code) {
	base::Diagnostic diagnostic;
	diagnostic.code = p_code;
	diagnostic.location = { file_, tokens_.source().fingerprint(), p_span };
	diagnostic.message = std::move(p_message);
	errors_.push_back(std::move(diagnostic));
}

} // namespace petrichor::compiler::syntax
