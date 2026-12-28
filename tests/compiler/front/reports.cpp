#include "front/reports.h"

#include "compiler/front/input.h"

#include <variant>

namespace petrichor::compiler::front {

using base::Span;
using syntax::NO_NODE;
using syntax::NO_TOKEN;
using syntax::NodeIndex;
using syntax::NodeKind;
using syntax::SyntaxTree;
using syntax::TokenArray;
using syntax::TokenIndex;
using syntax::TokenKind;

namespace {

// The node from which the ids of a piece count.
NodeIndex root_of(const outline::Script &p_script, const wire::Piece &p_piece) {
	const auto *body = p_piece.if_is<wire::Piece::Body>();
	const uint32_t path = body ? body->b.owner.path : p_piece.if_is<wire::Piece::Decl>()->d.path;
	const uint32_t place = p_script.outline->find(path);
	if (place == outline::NONE) {
		return NO_NODE;
	}
	if (!body) {
		return p_script.outline->decls[place].node;
	}
	for (const Code &code : bodies_of(p_script, place)) {
		if (code.role == body->b.role) {
			return code.root;
		}
	}
	return NO_NODE;
}

NodeIndex child_of_kind(const SyntaxTree &p_tree, NodeIndex p_node, NodeKind p_kind) {
	for (const NodeIndex child : p_tree.children(p_node)) {
		if (p_tree.kind(child) == p_kind) {
			return child;
		}
	}
	return NO_NODE;
}

Span between(const TokenArray &p_tokens, TokenIndex p_first, TokenIndex p_last) {
	return { p_tokens.offset(p_first), p_tokens.end(p_last) };
}

TokenIndex next_syntax_token(const TokenArray &p_tokens, TokenIndex p_token) {
	do {
		p_token++;
	} while (syntax::is_trivia(p_tokens.kind(p_token)));
	return p_token;
}

// A node without the line breaks at its ends, which a block has.
std::optional<Span> span_of(const SyntaxTree &p_tree, const TokenArray &p_tokens, NodeIndex p_node) {
	if (p_tree.kind(p_node) == NodeKind::File) {
		// An error of a class without a name stands at what makes it a class, not at all
		// that is in it.
		for (const NodeKind clause : { NodeKind::ExtendsClause, NodeKind::ImplementsClause }) {
			const NodeIndex found = child_of_kind(p_tree, p_node, clause);
			if (found != NO_NODE) {
				return p_tree.span(p_tokens, found);
			}
		}
	}
	const auto blank = [&](TokenIndex p_token) { return syntax::is_trivia(p_tokens.kind(p_token)) || p_tokens.kind(p_token) == TokenKind::Newline; };
	TokenIndex first = p_tree.begin_token(p_node);
	TokenIndex end = p_tree.end_token(p_node);
	while (first < end && blank(first)) {
		first++;
	}
	while (first < end && blank(end - 1)) {
		end--;
	}
	if (first == end) {
		return p_tree.span(p_tokens, p_node);
	}
	return p_tree.kind(p_node) == NodeKind::File ? p_tokens.span(first) : between(p_tokens, first, end - 1);
}

// The name that a node writes (Syntax.Raw.name?).
std::optional<Span> name_of(const SyntaxTree &p_tree, const TokenArray &p_tokens, NodeIndex p_node) {
	TokenIndex token = NO_TOKEN;
	switch (p_tree.kind(p_node)) {
		case NodeKind::File: {
			const NodeIndex clause = child_of_kind(p_tree, p_node, NodeKind::ClassNameClause);
			token = clause == NO_NODE ? NO_TOKEN : name_token(p_tree, p_tokens, clause);
			break;
		}
		case NodeKind::Name:
		case NodeKind::TypeSegment:
			token = p_tree.begin_token(p_node);
			break;
		default:
			token = name_token(p_tree, p_tokens, p_node);
			break;
	}
	return token == NO_TOKEN ? std::nullopt : std::optional<Span>(p_tokens.span(token));
}

// An operator that a node writes (Syntax.Raw.operators), counted from 0.
std::optional<Span> operator_of(const SyntaxTree &p_tree, const TokenArray &p_tokens, NodeIndex p_node, uint32_t p_index) {
	const NodeKind kind = p_tree.kind(p_node);
	if (kind == NodeKind::BinaryChain) {
		uint32_t operands = 0;
		for (const NodeIndex child : p_tree.children(p_node)) {
			operands += p_tree.kind(child) != NodeKind::Error;
		}
		if (p_index + 1 >= operands) {
			return std::nullopt;
		}
		const TokenIndex first = binary_operator_token(p_tree, p_tokens, p_node, p_index + 1);
		const bool two = binary_operator(p_tree, p_tokens, p_node, p_index + 1) == syntax::BinaryOp::NotIn;
		return between(p_tokens, first, two ? next_syntax_token(p_tokens, first) : first);
	}
	if (p_index != 0) {
		return std::nullopt;
	}
	switch (kind) {
		case NodeKind::AssignStmt:
			return p_tokens.span(assign_operator_token(p_tree, p_tokens, p_node));
		case NodeKind::Unary:
			return p_tokens.span(lead_token(p_tree, p_tokens, p_node));
		case NodeKind::TypeTest: {
			const TokenIndex first = lead_token(p_tree, p_tokens, p_node);
			const bool two = p_tree.attrs(p_node) & syntax::attr::NEGATED;
			return between(p_tokens, first, two ? next_syntax_token(p_tokens, first) : first);
		}
		default:
			return std::nullopt;
	}
}

} // namespace

std::optional<base::Location> location_of(const wire::Place &p_place, const outline::DeclFacts &p_decls) {
	const wire::Piece &piece = p_place.piece;
	const auto *body = piece.if_is<wire::Piece::Body>();
	const outline::Script *script = p_decls.script(body ? body->b.owner.file : piece.if_is<wire::Piece::Decl>()->d.file);
	const NodeIndex root = script ? root_of(*script, piece) : NO_NODE;
	if (root == NO_NODE) {
		return std::nullopt;
	}
	const SyntaxTree &tree = script->tree->tree;
	const TokenArray &tokens = script->tree->tokens;
	const uint32_t id = std::visit([](const auto &p_spot) { return p_spot.id; }, p_place.spot.v);
	if (id >= tree.subtree_size(root)) {
		return std::nullopt;
	}
	const NodeIndex node = root + id;
	std::optional<Span> span;
	if (const auto *spot = p_place.spot.if_is<wire::Spot::Operator>()) {
		span = operator_of(tree, tokens, node, spot->i);
	} else if (p_place.spot.if_is<wire::Spot::Name>()) {
		span = name_of(tree, tokens, node);
	} else {
		span = span_of(tree, tokens, node);
	}
	if (!span) {
		return std::nullopt;
	}
	return base::Location{ script->tree->file, script->tree->text().fingerprint(), *span };
}

} // namespace petrichor::compiler::front
