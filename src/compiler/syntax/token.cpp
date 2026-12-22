#include "compiler/syntax/token.h"

namespace petrichor::compiler::syntax {

#define PETRICHOR_SYNTAX_TOKEN_NAME(m_name, m_text) m_text,
#define PETRICHOR_SYNTAX_TOKEN_QUOTED(m_name, m_text) "\"" m_text "\"",
#define PETRICHOR_SYNTAX_TOKEN_NULL(m_name, m_text) nullptr,

const char *token_name(TokenKind p_kind) {
	static const char *const names[] = { PETRICHOR_SYNTAX_TOKENS(PETRICHOR_SYNTAX_TOKEN_NAME, PETRICHOR_SYNTAX_TOKEN_QUOTED, PETRICHOR_SYNTAX_TOKEN_QUOTED) };
	return names[size_t(p_kind)];
}

const char *token_spelling(TokenKind p_kind) {
	static const char *const spellings[] = { PETRICHOR_SYNTAX_TOKENS(PETRICHOR_SYNTAX_TOKEN_NULL, PETRICHOR_SYNTAX_TOKEN_NAME, PETRICHOR_SYNTAX_TOKEN_NAME) };
	return spellings[size_t(p_kind)];
}

bool is_opening(TokenKind p_kind) {
	return p_kind == TokenKind::ParenOpen || p_kind == TokenKind::BracketOpen || p_kind == TokenKind::BraceOpen;
}

bool is_closing(TokenKind p_kind) {
	return p_kind == TokenKind::ParenClose || p_kind == TokenKind::BracketClose || p_kind == TokenKind::BraceClose;
}

TokenKind compound_operator(TokenKind p_assign) {
	switch (p_assign) {
		case TokenKind::PlusEqual:
			return TokenKind::Plus;
		case TokenKind::MinusEqual:
			return TokenKind::Minus;
		case TokenKind::StarEqual:
			return TokenKind::Star;
		case TokenKind::StarStarEqual:
			return TokenKind::StarStar;
		case TokenKind::SlashEqual:
			return TokenKind::Slash;
		case TokenKind::PercentEqual:
			return TokenKind::Percent;
		case TokenKind::AmpersandEqual:
			return TokenKind::Ampersand;
		case TokenKind::PipeEqual:
			return TokenKind::Pipe;
		case TokenKind::CaretEqual:
			return TokenKind::Caret;
		case TokenKind::ShiftLeftEqual:
			return TokenKind::ShiftLeft;
		case TokenKind::ShiftRightEqual:
			return TokenKind::ShiftRight;
		default:
			return TokenKind::EndOfFile;
	}
}

bool ends_operand(TokenKind p_kind) {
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
		case TokenKind::ParenClose:
		case TokenKind::BracketClose:
		case TokenKind::BraceClose:
		case TokenKind::Question:
			return true;
		default:
			return false;
	}
}

namespace {

bool is_gap(char p_byte) {
	return p_byte == ' ' || p_byte == '\t' || p_byte == '\r' || p_byte == '\n';
}

} // namespace

TokenArray::TokenArray(std::shared_ptr<const base::SourceText> p_text, std::vector<TokenKind> p_kinds, std::vector<uint32_t> p_offsets) :
		text_(std::move(p_text)), kinds_(std::move(p_kinds)), offsets_(std::move(p_offsets)) {}

uint32_t TokenArray::end(TokenIndex p_token) const {
	const uint32_t begin = offsets_[p_token];
	if (p_token + 1 >= size()) {
		return begin;
	}
	const std::string_view text = text_->text();
	uint32_t at = offsets_[p_token + 1];
	while (at > begin && is_gap(text[at - 1])) {
		at--;
	}
	return at;
}

std::string_view TokenArray::text(TokenIndex p_token) const {
	const uint32_t begin = offset(p_token);
	return text_->text().substr(begin, end(p_token) - begin);
}

TokenIndex TokenArray::next_syntax(TokenIndex p_token) const {
	for (TokenIndex i = p_token + 1; i < size(); i++) {
		if (!is_trivia(kinds_[i])) {
			return i;
		}
	}
	return NO_TOKEN;
}

TokenIndex TokenArray::previous_syntax(TokenIndex p_token) const {
	for (TokenIndex i = p_token; i > 0; i--) {
		if (!is_trivia(kinds_[i - 1])) {
			return i - 1;
		}
	}
	return NO_TOKEN;
}

bool TokenArray::is_word(TokenIndex p_token, std::string_view p_word) const {
	return kind(p_token) == TokenKind::Identifier && text(p_token) == p_word;
}

TokenIndex TokenArray::token_at(uint32_t p_offset) const {
	// Ends do not decrease: a token ends at or before the next one's offset.
	uint32_t low = 0;
	uint32_t high = size();
	while (low < high) {
		const uint32_t middle = low + (high - low) / 2;
		if (end(middle) > p_offset) {
			high = middle;
		} else {
			low = middle + 1;
		}
	}
	return low < size() ? low : NO_TOKEN;
}

size_t TokenArray::heap_bytes() const {
	return kinds_.capacity() * sizeof(TokenKind) + offsets_.capacity() * sizeof(uint32_t);
}

TokenIndex line_begin(const TokenArray &p_tokens, TokenIndex p_first) {
	const std::string_view text = p_tokens.source().text();
	TokenIndex first = p_first;
	for (TokenIndex token = p_first; token > 0 && is_trivia(p_tokens.kind(token - 1)); token--) {
		const uint32_t before = p_tokens.end(token - 1);
		if (p_tokens.kind(token - 1) == TokenKind::LineContinuation || (first == token && text.substr(before, p_tokens.offset(token) - before).find('\n') == std::string_view::npos)) {
			first = token - 1;
		}
	}
	return first;
}

base::Span indentation_before(const TokenArray &p_tokens, TokenIndex p_first) {
	const std::string_view text = p_tokens.source().text();
	const uint32_t end = p_tokens.offset(line_begin(p_tokens, p_first));
	uint32_t begin = end;
	while (begin > 0 && (text[begin - 1] == ' ' || text[begin - 1] == '\t')) {
		begin--;
	}
	return { begin, end };
}

} // namespace petrichor::compiler::syntax
