#include "syntax/tree_text.h"

#include <cstddef>
#include <cstdint>
#include <iterator>
#include <vector>

namespace petrichor::tests {

using syntax::NodeIndex;
using syntax::NodeKind;
using syntax::TokenIndex;
using syntax::TokenKind;

namespace {

// By syntax::BinaryOp and syntax::UnaryOp.
const char *const BINARY[] = { "or", "and", "in", "not in", "==", "!=", "<", "<=", ">", ">=", "|", "^", "&", "<<", ">>", "+", "-", "*", "/", "%", "**" };
const char *const UNARY[] = { "-", "+", "~", "not" };
static_assert(std::size(BINARY) == size_t(syntax::BinaryOp::Power) + 1);
static_assert(std::size(UNARY) == size_t(syntax::UnaryOp::Not) + 1);

// The names of a kind's slots; empty where it has at most one.
std::vector<const char *> slot_names(NodeKind p_kind) {
	switch (p_kind) {
		case NodeKind::ClassDecl:
			return { "Annotations", "TypeParams", "Extends", "Implements", "Body" };
		case NodeKind::VarDecl:
		case NodeKind::ConstDecl:
			return { "Annotations", "Type", "Initializer", "Accessors" };
		case NodeKind::FuncDecl:
		case NodeKind::Lambda:
			return { "Annotations", "TypeParams", "Params", "Return", "Body" };
		case NodeKind::SignalDecl:
			return { "Annotations", "Params" };
		case NodeKind::EnumDecl:
			return { "Annotations", "TypeParams", "Values" };
		case NodeKind::EnumValue:
			return { "Payload", "Value" };
		case NodeKind::StructDecl:
			return { "Annotations", "TypeParams", "Body" };
		case NodeKind::InterfaceDecl:
			return { "Annotations", "TypeParams", "Extends", "Body" };
		case NodeKind::Param:
			return { "Type", "Default" };
		case NodeKind::SetterDecl:
			return { "Params", "Body" };
		case NodeKind::AssignStmt:
			return { "Target", "Value" };
		case NodeKind::IfBranch:
		case NodeKind::WhileStmt:
			return { "Condition", "Body" };
		case NodeKind::ForStmt:
			return { "Type", "Iterable", "Body" };
		case NodeKind::MatchStmt:
			return { "Subject", "Branches" };
		case NodeKind::MatchBranch:
			return { "Patterns", "Guard", "Body" };
		case NodeKind::DictEntry:
		case NodeKind::DictPatternEntry:
			return { "Key", "Value" };
		case NodeKind::Cast:
		case NodeKind::TypeTest:
			return { "Operand", "Type" };
		case NodeKind::ConstructorPattern:
			return { "Type", "Parts" };
		case NodeKind::FuncType:
			return { "Params", "Return" };
		default:
			return {};
	}
}

bool keeps_errors(NodeKind p_kind) {
	return p_kind == NodeKind::Block || p_kind == NodeKind::File;
}

std::string quoted(const std::string &p_text) {
	return "\"" + p_text + "\"";
}

std::string joined(const std::vector<std::string> &p_parts, const char *p_between) {
	std::string text;
	for (const std::string &part : p_parts) {
		text += (text.empty() ? "" : p_between) + part;
	}
	return text;
}

std::string attributes(NodeKind p_kind, uint8_t p_attrs) {
	const char *const names[] = { p_kind == NodeKind::NamedAccessor ? "SETTER" : "PUB", "STATIC", "ASYNC", "INFERRED", "REST", "ELIDED", "NEGATED", "PARENS" };
	std::string text;
	for (int bit = 0; bit < 8; bit++) {
		if (p_attrs >> bit & 1) {
			text += (text.empty() ? "{" : " ") + std::string(names[bit]);
		}
	}
	return text.empty() ? text : text + "}";
}

class Writer {
public:
	explicit Writer(const syntax::ParsedFile &p_file) :
			tree_(p_file.tree), tokens_(p_file.tokens) {}

	// Recurses along the tree, which is at most MAX_TREE_DEPTH deep.
	std::string node(NodeIndex p_node) const {
		const NodeKind kind = tree_.kind(p_node);
		const std::string own = said(p_node);
		const std::string damaged = is_damaged(p_node) ? "!" : "";
		const std::vector<std::string> parts = parts_of(p_node);
		switch (kind) {
			case NodeKind::Name:
			case NodeKind::Literal:
				return own + damaged;
			case NodeKind::SelfExpr:
				return "self";
			case NodeKind::GetNode:
				return "$" + own;
			case NodeKind::MemberLink:
				return "." + own + damaged;
			case NodeKind::TypeSegment:
				return own + damaged + (parts.empty() ? "" : "[" + joined(parts, ", ") + "]");
			case NodeKind::TypeName:
				return joined(parts, ".") + damaged + std::string(tree_.attrs(p_node), '?');
			case NodeKind::ParenType:
				return "(" + joined(parts, " ") + ")" + damaged + std::string(tree_.attrs(p_node), '?');
			default:
				return std::string(syntax::node_kind_name(kind)) + damaged + (own.empty() ? "" : ":" + own) + attributes(kind, tree_.attrs(p_node)) + (parts.empty() ? "" : "(" + joined(parts, " ") + ")");
		}
	}

private:
	bool is_damaged(NodeIndex p_node) const {
		const NodeKind kind = tree_.kind(p_node);
		if (kind == NodeKind::Error || keeps_errors(kind)) {
			return false;
		}
		for (const NodeIndex child : tree_.children(p_node)) {
			if (tree_.kind(child) == NodeKind::Error) {
				return true;
			}
		}
		return false;
	}

	std::vector<std::string> parts_of(NodeIndex p_node) const {
		const NodeKind kind = tree_.kind(p_node);
		std::vector<std::string> parts;
		if (kind == NodeKind::Error) {
			return parts;
		}
		if (syntax::layout_of(kind) == syntax::Layout::Slots) {
			const std::vector<const char *> names = slot_names(kind);
			for (uint8_t slot = 0; slot < 8; slot++) {
				if (tree_.has(p_node, slot)) {
					parts.push_back((slot < names.size() ? std::string(names[slot]) + "=" : "") + node(tree_.slot(p_node, slot)));
				}
			}
			return parts;
		}
		NodeIndex last = syntax::NO_NODE;
		for (const NodeIndex child : tree_.children(p_node)) {
			const NodeKind part = tree_.kind(child);
			if (part == NodeKind::Error && !keeps_errors(kind)) {
				continue;
			}
			if (kind == NodeKind::TypeName && part == NodeKind::Missing) {
				parts.push_back("!");
			} else if (kind == NodeKind::BinaryChain && last != syntax::NO_NODE) {
				parts.push_back(BINARY[size_t(syntax::binary_operator_after(tree_, tokens_, p_node, last))] + (" " + node(child)));
			} else {
				parts.push_back(node(child));
			}
			last = child;
		}
		return parts;
	}

	// What the node's own tokens say; empty for most kinds.
	std::string said(NodeIndex p_node) const {
		const TokenIndex first = tree_.begin_token(p_node);
		switch (tree_.kind(p_node)) {
			case NodeKind::Name:
			case NodeKind::TypeSegment:
				return std::string(tokens_.text(first));
			case NodeKind::NamedEntry:
				return quoted(tokens_.kind(first) == TokenKind::String ? syntax::string_value(tokens_, first) : std::string(tokens_.text(first)));
			case NodeKind::Literal:
				return literal(first);
			case NodeKind::GetNode:
				return node_path(p_node);
			case NodeKind::Unary:
				return UNARY[size_t(syntax::unary_operator(tree_, tokens_, p_node))];
			case NodeKind::AssignStmt:
				return std::string(tokens_.text(syntax::assign_operator_token(tree_, tokens_, p_node)));
			case NodeKind::ClassNameClause:
			case NodeKind::Annotation:
			case NodeKind::ClassDecl:
			case NodeKind::VarDecl:
			case NodeKind::ConstDecl:
			case NodeKind::FuncDecl:
			case NodeKind::SignalDecl:
			case NodeKind::EnumDecl:
			case NodeKind::EnumValue:
			case NodeKind::Field:
			case NodeKind::TypeParam:
			case NodeKind::StructDecl:
			case NodeKind::InterfaceDecl:
			case NodeKind::Param:
			case NodeKind::NamedAccessor:
			case NodeKind::ForStmt:
			case NodeKind::Lambda:
			case NodeKind::MemberLink:
			case NodeKind::NamedArg:
			case NodeKind::BindPattern:
			case NodeKind::FieldPattern: {
				const TokenIndex name = syntax::name_token(tree_, tokens_, p_node);
				return name == syntax::NO_TOKEN ? "-" : std::string(tokens_.text(name));
			}
			default:
				return std::string();
		}
	}

	std::string literal(TokenIndex p_token) const {
		switch (tokens_.kind(p_token)) {
			case TokenKind::Int: {
				const syntax::IntLiteral value = syntax::int_value(tokens_, p_token);
				return value.is_two_to_63 ? "2^63" : std::to_string(value.value);
			}
			case TokenKind::Float:
				return std::to_string(syntax::float_value(tokens_, p_token));
			case TokenKind::String:
				return quoted(syntax::string_value(tokens_, p_token));
			case TokenKind::StringName:
				return "&" + quoted(syntax::string_value(tokens_, p_token));
			case TokenKind::NodePath:
				return "^" + quoted(syntax::string_value(tokens_, p_token));
			default:
				return std::string(tokens_.text(p_token));
		}
	}

	// The path as the engine joins its names, strings, `/` and `%`; `cut` where
	// the source breaks off in it.
	std::string node_path(NodeIndex p_node) const {
		std::string path;
		bool complete = false; // Whether a name ends it.
		for (TokenIndex token = tree_.begin_token(p_node); token < tree_.end_token(p_node); token++) {
			const TokenKind kind = tokens_.kind(token);
			if (syntax::is_trivia(kind)) {
				continue;
			}
			complete = kind == TokenKind::String || syntax::is_name_like(kind);
			if (kind == TokenKind::String) {
				path += syntax::string_value(tokens_, token);
			} else if (kind != TokenKind::Dollar) {
				path += tokens_.text(token);
			}
		}
		return complete ? quoted(path) : "cut";
	}

	const syntax::SyntaxTree &tree_;
	const syntax::TokenArray &tokens_;
};

} // namespace

std::string tree_text(const syntax::ParsedFile &p_file, NodeIndex p_root) {
	return Writer(p_file).node(p_root);
}

} // namespace petrichor::tests
