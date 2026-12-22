#include "compiler/syntax/cst.h"

#include <algorithm>

namespace petrichor::compiler::syntax {

#define PETRICHOR_NODE_KIND_NAME(m_name, m_layout) #m_name,
#define PETRICHOR_NODE_KIND_LAYOUT(m_name, m_layout) Layout::m_layout,

const char *node_kind_name(NodeKind p_kind) {
	static const char *const names[] = { PETRICHOR_NODE_KINDS(PETRICHOR_NODE_KIND_NAME) };
	return names[size_t(p_kind)];
}

Layout layout_of(NodeKind p_kind) {
	static const Layout layouts[] = { PETRICHOR_NODE_KINDS(PETRICHOR_NODE_KIND_LAYOUT) };
	return layouts[size_t(p_kind)];
}

base::Span SyntaxTree::span(const TokenArray &p_tokens, NodeIndex p_node) const {
	if (is_empty(p_node)) {
		const uint32_t at = begin_[p_node] < p_tokens.size() ? p_tokens.offset(begin_[p_node]) : p_tokens.source().size();
		return { at, at };
	}
	return { p_tokens.offset(begin_[p_node]), p_tokens.end(end_[p_node] - 1) };
}

NodeIndex SyntaxTree::slot(NodeIndex p_node, uint8_t p_slot) const {
	if (!has(p_node, p_slot)) {
		return NO_NODE;
	}
	// The present parts before it.
	uint32_t before = 0;
	for (uint32_t mask = slots_[p_node] & ((1u << p_slot) - 1); mask; mask &= mask - 1) {
		before++;
	}
	for (const NodeIndex part : children(p_node)) {
		if (kinds_[part] != NodeKind::Error && before-- == 0) {
			return part;
		}
	}
	return NO_NODE;
}

uint32_t SyntaxTree::child_count(NodeIndex p_node) const {
	uint32_t count = 0;
	for (NodeIndex each = p_node + 1; each < p_node + sizes_[p_node]; each += sizes_[each]) {
		count++;
	}
	return count;
}

NodeIndex SyntaxTree::child(NodeIndex p_node, uint32_t p_index) const {
	for (const NodeIndex each : children(p_node)) {
		if (p_index-- == 0) {
			return each;
		}
	}
	return NO_NODE;
}

size_t SyntaxTree::heap_bytes() const {
	return kinds_.capacity() * sizeof(NodeKind) + slots_.capacity() + attrs_.capacity() + (begin_.capacity() + end_.capacity()) * sizeof(TokenIndex) + sizes_.capacity() * sizeof(uint32_t);
}

namespace {

// The first own syntax token of `p_node` at or after `p_from` for which
// `p_wanted` holds: own tokens are those of its range that no child covers.
template <typename F>
TokenIndex find_own(const SyntaxTree &p_tree, const TokenArray &p_tokens, NodeIndex p_node, TokenIndex p_from, F &&p_wanted) {
	TokenIndex token = std::max(p_from, p_tree.begin_token(p_node));
	const auto scan = [&](TokenIndex p_until) {
		for (; token < p_until; token++) {
			if (!is_trivia(p_tokens.kind(token)) && p_wanted(token)) {
				return true;
			}
		}
		return false;
	};
	for (const NodeIndex child : p_tree.children(p_node)) {
		if (p_tree.end_token(child) <= token) {
			continue;
		}
		if (scan(p_tree.begin_token(child))) {
			return token;
		}
		token = std::max(token, p_tree.end_token(child));
	}
	return scan(p_tree.end_token(p_node)) ? token : NO_TOKEN;
}

TokenIndex first_own(const SyntaxTree &p_tree, const TokenArray &p_tokens, NodeIndex p_node, TokenIndex p_from = 0) {
	return find_own(p_tree, p_tokens, p_node, p_from, [](TokenIndex) { return true; });
}

// The keyword that kinds with modifiers (`pub`, `static`, `async`) have
// after them; EndOfFile for the others.
TokenKind keyword_of(NodeKind p_kind, const char *&r_word) {
	r_word = nullptr;
	switch (p_kind) {
		case NodeKind::ClassDecl:
			return TokenKind::Class;
		case NodeKind::VarDecl:
			return TokenKind::Var;
		case NodeKind::ConstDecl:
			return TokenKind::Const;
		case NodeKind::FuncDecl:
		case NodeKind::Lambda:
		case NodeKind::FuncType:
			return TokenKind::Func;
		case NodeKind::SignalDecl:
			return TokenKind::Signal;
		case NodeKind::EnumDecl:
			return TokenKind::Enum;
		case NodeKind::StructDecl:
			r_word = "struct";
			return TokenKind::Identifier;
		case NodeKind::InterfaceDecl:
			r_word = "interface";
			return TokenKind::Identifier;
		case NodeKind::SetterDecl:
			r_word = "set";
			return TokenKind::Identifier;
		case NodeKind::GetterDecl:
			r_word = "get";
			return TokenKind::Identifier;
		default:
			return TokenKind::EndOfFile;
	}
}

// The `p_index`th child that is not an Error node, from 0.
NodeIndex operand(const SyntaxTree &p_tree, NodeIndex p_node, uint32_t p_index) {
	for (const NodeIndex child : p_tree.children(p_node)) {
		if (p_tree.kind(child) != NodeKind::Error && p_index-- == 0) {
			return child;
		}
	}
	return NO_NODE;
}

} // namespace

TokenIndex name_token(const SyntaxTree &p_tree, const TokenArray &p_tokens, NodeIndex p_node) {
	const auto name_like = [&](TokenIndex p_token) { return p_token != NO_TOKEN && is_name_like(p_tokens.kind(p_token)); };
	switch (p_tree.kind(p_node)) {
		case NodeKind::ClassDecl:
		case NodeKind::ClassNameClause:
		case NodeKind::VarDecl:
		case NodeKind::ConstDecl:
		case NodeKind::FuncDecl:
		case NodeKind::SignalDecl:
		case NodeKind::EnumDecl:
		case NodeKind::StructDecl:
		case NodeKind::InterfaceDecl:
		case NodeKind::ForStmt:
		case NodeKind::BindPattern:
		case NodeKind::Lambda:
		case NodeKind::Annotation:
		case NodeKind::MemberLink: {
			const TokenIndex keyword = lead_token(p_tree, p_tokens, p_node);
			if (keyword == NO_TOKEN) {
				return NO_TOKEN;
			}
			const TokenIndex name = first_own(p_tree, p_tokens, p_node, keyword + 1);
			return name_like(name) ? name : NO_TOKEN;
		}
		case NodeKind::Param: {
			TokenIndex name = first_own(p_tree, p_tokens, p_node);
			if (name != NO_TOKEN && p_tokens.kind(name) == TokenKind::Ellipsis) {
				name = first_own(p_tree, p_tokens, p_node, name + 1);
			}
			return name != NO_TOKEN && p_tokens.kind(name) == TokenKind::Identifier ? name : NO_TOKEN;
		}
		case NodeKind::EnumValue:
		case NodeKind::Field:
		case NodeKind::TypeParam: {
			const TokenIndex name = first_own(p_tree, p_tokens, p_node);
			return name_like(name) ? name : NO_TOKEN;
		}
		case NodeKind::NamedArg:
		case NodeKind::FieldPattern: {
			const TokenIndex equal = find_own(p_tree, p_tokens, p_node, 0, [&](TokenIndex p_token) { return p_tokens.kind(p_token) == TokenKind::Equal; });
			const TokenIndex name = first_own(p_tree, p_tokens, p_node);
			return name_like(name) && name < equal ? name : NO_TOKEN;
		}
		case NodeKind::NamedAccessor: {
			const TokenIndex equal = find_own(p_tree, p_tokens, p_node, 0, [&](TokenIndex p_token) { return p_tokens.kind(p_token) == TokenKind::Equal; });
			if (equal == NO_TOKEN) {
				return NO_TOKEN;
			}
			const TokenIndex name = first_own(p_tree, p_tokens, p_node, equal + 1);
			return name_like(name) ? name : NO_TOKEN;
		}
		default:
			return NO_TOKEN;
	}
}

TokenIndex lead_token(const SyntaxTree &p_tree, const TokenArray &p_tokens, NodeIndex p_node) {
	if (p_tree.is_empty(p_node)) {
		return NO_TOKEN;
	}
	const char *word = nullptr;
	const TokenKind keyword = keyword_of(p_tree.kind(p_node), word);
	if (keyword != TokenKind::EndOfFile) {
		const TokenIndex found = find_own(p_tree, p_tokens, p_node, 0, [&](TokenIndex p_token) {
			return p_tokens.kind(p_token) == keyword && (!word || p_tokens.is_word(p_token, word));
		});
		if (found != NO_TOKEN) {
			return found;
		}
	}
	return first_own(p_tree, p_tokens, p_node);
}

TokenIndex binary_operator_token_after(const SyntaxTree &p_tree, const TokenArray &p_tokens, NodeIndex p_chain, NodeIndex p_left) {
	const NodeIndex end = p_chain + p_tree.subtree_size(p_chain);
	if (p_left <= p_chain || p_left >= end) {
		return NO_TOKEN;
	}
	// The chain's own tokens up to the next operand, passing over Error nodes.
	TokenIndex token = p_tree.end_token(p_left);
	for (NodeIndex next = p_left + p_tree.subtree_size(p_left);; next += p_tree.subtree_size(next)) {
		const TokenIndex until = next < end ? p_tree.begin_token(next) : p_tree.end_token(p_chain);
		for (; token < until; token++) {
			if (!is_trivia(p_tokens.kind(token))) {
				return token;
			}
		}
		if (next >= end || p_tree.kind(next) != NodeKind::Error) {
			return NO_TOKEN;
		}
		token = std::max(token, p_tree.end_token(next));
	}
}

BinaryOp binary_operator_after(const SyntaxTree &p_tree, const TokenArray &p_tokens, NodeIndex p_chain, NodeIndex p_left) {
	const TokenIndex token = binary_operator_token_after(p_tree, p_tokens, p_chain, p_left);
	switch (token == NO_TOKEN ? TokenKind::EndOfFile : p_tokens.kind(token)) {
		case TokenKind::Or:
		case TokenKind::PipePipe:
			return BinaryOp::Or;
		case TokenKind::And:
		case TokenKind::AmpersandAmpersand:
			return BinaryOp::And;
		case TokenKind::In:
			return BinaryOp::In;
		case TokenKind::Not:
			return BinaryOp::NotIn;
		case TokenKind::EqualEqual:
			return BinaryOp::Equal;
		case TokenKind::BangEqual:
			return BinaryOp::NotEqual;
		case TokenKind::Less:
			return BinaryOp::Less;
		case TokenKind::LessEqual:
			return BinaryOp::LessEqual;
		case TokenKind::Greater:
			return BinaryOp::Greater;
		case TokenKind::GreaterEqual:
			return BinaryOp::GreaterEqual;
		case TokenKind::Pipe:
			return BinaryOp::BitOr;
		case TokenKind::Caret:
			return BinaryOp::BitXor;
		case TokenKind::Ampersand:
			return BinaryOp::BitAnd;
		case TokenKind::ShiftLeft:
			return BinaryOp::ShiftLeft;
		case TokenKind::ShiftRight:
			return BinaryOp::ShiftRight;
		case TokenKind::Plus:
			return BinaryOp::Add;
		case TokenKind::Minus:
			return BinaryOp::Subtract;
		case TokenKind::Star:
			return BinaryOp::Multiply;
		case TokenKind::Slash:
			return BinaryOp::Divide;
		case TokenKind::Percent:
			return BinaryOp::Modulo;
		case TokenKind::StarStar:
			return BinaryOp::Power;
		default:
			// Only a tree the parser did not make has no operator here.
			return BinaryOp::Add;
	}
}

// A missing operand is NO_NODE, which the functions above take as no operand.
TokenIndex binary_operator_token(const SyntaxTree &p_tree, const TokenArray &p_tokens, NodeIndex p_chain, uint32_t p_operand) {
	const NodeIndex left = p_operand == 0 ? NO_NODE : operand(p_tree, p_chain, p_operand - 1);
	return binary_operator_token_after(p_tree, p_tokens, p_chain, left);
}

BinaryOp binary_operator(const SyntaxTree &p_tree, const TokenArray &p_tokens, NodeIndex p_chain, uint32_t p_operand) {
	const NodeIndex left = p_operand == 0 ? NO_NODE : operand(p_tree, p_chain, p_operand - 1);
	return binary_operator_after(p_tree, p_tokens, p_chain, left);
}

UnaryOp unary_operator(const SyntaxTree &p_tree, const TokenArray &p_tokens, NodeIndex p_unary) {
	const TokenIndex token = lead_token(p_tree, p_tokens, p_unary);
	switch (token == NO_TOKEN ? TokenKind::EndOfFile : p_tokens.kind(token)) {
		case TokenKind::Plus:
			return UnaryOp::Plus;
		case TokenKind::Tilde:
			return UnaryOp::BitNot;
		case TokenKind::Not:
		case TokenKind::Bang:
			return UnaryOp::Not;
		default:
			return UnaryOp::Negate;
	}
}

TokenIndex assign_operator_token(const SyntaxTree &p_tree, const TokenArray &p_tokens, NodeIndex p_assign) {
	return find_own(p_tree, p_tokens, p_assign, 0, [&](TokenIndex p_token) {
		const TokenKind kind = p_tokens.kind(p_token);
		return kind == TokenKind::Equal || compound_operator(kind) != TokenKind::EndOfFile;
	});
}

std::vector<TokenIndex> dotted_name(const SyntaxTree &p_tree, NodeIndex p_node) {
	std::vector<TokenIndex> names;
	if (p_tree.kind(p_node) == NodeKind::ExtendsClause) {
		p_node = p_tree.slot(p_node, slot::Extends::Target);
	} else if (p_tree.kind(p_node) == NodeKind::ConstructorPattern) {
		p_node = p_tree.slot(p_node, slot::Constructor::Type);
	}
	if (p_node == NO_NODE || p_tree.kind(p_node) != NodeKind::TypeName) {
		return names;
	}
	for (const NodeIndex child : p_tree.children(p_node)) {
		if (p_tree.kind(child) == NodeKind::TypeSegment) {
			names.push_back(p_tree.begin_token(child));
		}
	}
	return names;
}

Walker::Walker(const SyntaxTree &p_tree, NodeIndex p_root) :
		tree_(&p_tree) {
	if (p_root < p_tree.size()) {
		next_ = p_root;
		end_ = p_root + p_tree.subtree_size(p_root);
	}
}

bool Walker::next(Step &r_step) {
	if (!open_.empty()) {
		const NodeIndex top = open_.back();
		const NodeIndex after = top + tree_->subtree_size(top);
		if (pending_exit_ || next_ >= after) {
			pending_exit_ = false;
			open_.pop_back();
			next_ = after;
			r_step = { top, true };
			return true;
		}
	}
	if (next_ == NO_NODE || next_ >= end_) {
		return false;
	}
	open_.push_back(next_);
	r_step = { next_, false };
	next_++;
	return true;
}

void Walker::skip_children() {
	pending_exit_ = !open_.empty();
}

std::vector<NodeIndex> path_to(const SyntaxTree &p_tree, const TokenArray &p_tokens, uint32_t p_offset) {
	std::vector<NodeIndex> path;
	if (p_tree.size() == 0) {
		return path;
	}
	NodeIndex node = p_tree.root();
	path.push_back(node);
	for (;;) {
		NodeIndex containing = NO_NODE;
		NodeIndex touching = NO_NODE;
		for (const NodeIndex child : p_tree.children(node)) {
			const base::Span span = p_tree.span(p_tokens, child);
			if (span.begin > p_offset) {
				break;
			}
			if (span.contains(p_offset)) {
				containing = child;
				break;
			}
			if (span.end == p_offset) {
				touching = child;
			}
		}
		node = containing != NO_NODE ? containing : touching;
		if (node == NO_NODE) {
			return path;
		}
		path.push_back(node);
	}
}

std::vector<NodeIndex> parents_of(const SyntaxTree &p_tree) {
	std::vector<NodeIndex> parents(p_tree.size(), NO_NODE);
	std::vector<NodeIndex> open;
	for (NodeIndex node = 0; node < p_tree.size(); node++) {
		while (!open.empty() && node >= open.back() + p_tree.subtree_size(open.back())) {
			open.pop_back();
		}
		if (!open.empty()) {
			parents[node] = open.back();
		}
		open.push_back(node);
	}
	return parents;
}

} // namespace petrichor::compiler::syntax
