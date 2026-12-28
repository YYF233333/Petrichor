#include "compiler/syntax/tree_wire.h"

#include <cstring>
#include <optional>
#include <string>
#include <string_view>
#include <utility>

namespace petrichor::compiler::syntax {

namespace {

// The path that a GetNode node writes, such as `A/B` or `%C`. None where the source breaks
// off in it.
std::optional<std::string> path_of(const SyntaxTree &p_tree, const TokenArray &p_tokens, NodeIndex p_node) {
	std::string path;
	bool complete = false; // Whether a name ends it.
	for (TokenIndex token = p_tree.begin_token(p_node); token < p_tree.end_token(p_node); token++) {
		const TokenKind kind = p_tokens.kind(token);
		if (is_trivia(kind)) {
			continue;
		}
		complete = kind == TokenKind::String || is_name_like(kind);
		if (kind == TokenKind::String) {
			path += string_value(p_tokens, token);
		} else if (kind != TokenKind::Dollar) {
			path += p_tokens.text(token);
		}
	}
	return complete ? std::optional<std::string>(std::move(path)) : std::nullopt;
}

constexpr uint8_t LIST_END = 255;
constexpr uint32_t NO_INDEX = 0xFFFFFFFFu;

class Encoder {
public:
	Encoder(const ParsedFile &p_file, const TokenNames &p_names, NodeIndex p_root, std::vector<uint8_t> &r_bytes) :
			tree_(p_file.tree), tokens_(p_file.tokens), names_(p_names), root_(p_root), first_(p_file.tree.begin_token(p_root)), bytes_(r_bytes) {}

	void run(NodeIndex p_node) {
		const NodeIndex end = p_node + tree_.subtree_size(p_node);
		for (NodeIndex node = p_node; node < end;) {
			while (!open_.empty() && node >= open_.back().end) {
				close();
			}
			const NodeKind kind = tree_.kind(node);
			const uint32_t size = tree_.subtree_size(node);
			if (!open_.empty() && !enter(node, kind)) {
				node += size;
				continue;
			}
			open_.push_back({ node, node + size, bytes_.size(), kind });
			head(node, kind);
			data(node, kind);
			// What the parser skipped is not read further.
			node += kind == NodeKind::Error ? size : 1;
		}
		while (!open_.empty()) {
			close();
		}
	}

private:
	struct Open {
		NodeIndex node;
		NodeIndex end;
		size_t head;
		NodeKind kind;
		NodeIndex last_part = NO_NODE;
	};

	// Whether a part of the innermost open node is written: what was skipped
	// among other parts than statements and members only marks their node.
	bool enter(NodeIndex p_node, NodeKind p_kind) {
		Open &parent = open_.back();
		if (p_kind == NodeKind::Error && parent.kind != NodeKind::Block && parent.kind != NodeKind::File) {
			bytes_[parent.head + 3] = 1;
			return false;
		}
		if (parent.kind == NodeKind::BinaryChain && parent.last_part != NO_NODE) {
			byte(uint8_t(binary_operator_after(tree_, tokens_, parent.node, parent.last_part)));
		}
		parent.last_part = p_node;
		return true;
	}

	void close() {
		if (layout_of(open_.back().kind) == Layout::List) {
			byte(LIST_END);
		}
		open_.pop_back();
	}

	void head(NodeIndex p_node, NodeKind p_kind) {
		byte(uint8_t(p_kind));
		byte(tree_.attrs(p_node));
		byte(tree_.slot_mask(p_node));
		byte(0);
		word(p_node - root_);
		word(tree_.begin_token(p_node) - first_);
		word(tree_.end_token(p_node) - first_);
	}

	// What the node's own tokens say.
	void data(NodeIndex p_node, NodeKind p_kind) {
		switch (p_kind) {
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
				const TokenIndex token = name_token(tree_, tokens_, p_node);
				word(token == NO_TOKEN ? NO_INDEX : names_.of(token).index());
				word(token == NO_TOKEN ? NO_INDEX : token - first_);
				break;
			}
			case NodeKind::NamedEntry: {
				const TokenIndex key = tree_.begin_token(p_node);
				text(tokens_.kind(key) == TokenKind::String ? string_value(tokens_, key) : std::string(tokens_.text(key)));
				break;
			}
			case NodeKind::TypeSegment:
				word(names_.of(tree_.begin_token(p_node)).index());
				break;
			case NodeKind::Name: {
				const TokenIndex token = tree_.begin_token(p_node);
				byte(uint8_t(tokens_.kind(token)));
				if (tokens_.kind(token) == TokenKind::Identifier) {
					word(names_.of(token).index());
				}
				break;
			}
			case NodeKind::Literal:
				literal(tree_.begin_token(p_node));
				break;
			case NodeKind::GetNode:
				node_path(p_node);
				break;
			case NodeKind::Unary:
				byte(uint8_t(unary_operator(tree_, tokens_, p_node)));
				break;
			case NodeKind::AssignStmt:
				byte(uint8_t(tokens_.kind(assign_operator_token(tree_, tokens_, p_node))));
				break;
			default:
				break;
		}
	}

	void literal(TokenIndex p_token) {
		const TokenKind kind = tokens_.kind(p_token);
		byte(uint8_t(kind));
		switch (kind) {
			case TokenKind::Int: {
				const IntLiteral literal = int_value(tokens_, p_token);
				byte(literal.is_two_to_63);
				if (!literal.is_two_to_63) {
					double_word(uint64_t(literal.value));
				}
				break;
			}
			case TokenKind::Float: {
				const double value = float_value(tokens_, p_token);
				uint64_t bits;
				static_assert(sizeof(bits) == sizeof(value));
				std::memcpy(&bits, &value, sizeof(bits));
				double_word(bits);
				break;
			}
			case TokenKind::String:
			case TokenKind::StringName:
			case TokenKind::NodePath:
				text(string_value(tokens_, p_token));
				break;
			default:
				break;
		}
	}

	// The names and strings of the path with its `/` and `%`, as the engine
	// joins them (modules/gdscript/gdscript_parser.cpp:3609-3685; ed1daf0).
	void node_path(NodeIndex p_node) {
		const std::optional<std::string> path = path_of(tree_, tokens_, p_node);
		byte(path.has_value());
		if (path) {
			text(*path);
		}
	}

	void text(std::string_view p_text) {
		const size_t length = bytes_.size();
		word(0);
		while (!p_text.empty()) {
			const size_t size = base::utf8_character(p_text);
			if (size == 0) {
				bytes_.insert(bytes_.end(), { 0xEF, 0xBF, 0xBD });
			} else {
				bytes_.insert(bytes_.end(), p_text.begin(), p_text.begin() + size);
			}
			p_text.remove_prefix(size == 0 ? 1 : size);
		}
		store(length, uint32_t(bytes_.size() - length - 4));
	}

	void byte(uint8_t p_value) { bytes_.push_back(p_value); }
	void word(uint32_t p_value) {
		bytes_.resize(bytes_.size() + 4);
		store(bytes_.size() - 4, p_value);
	}
	void double_word(uint64_t p_value) {
		word(uint32_t(p_value));
		word(uint32_t(p_value >> 32));
	}
	void store(size_t p_at, uint32_t p_value) {
		for (int i = 0; i < 4; i++) {
			bytes_[p_at + i] = uint8_t(p_value >> (8 * i));
		}
	}

	const SyntaxTree &tree_;
	const TokenArray &tokens_;
	const TokenNames &names_;
	const NodeIndex root_;
	const TokenIndex first_;
	std::vector<uint8_t> &bytes_;
	std::vector<Open> open_;
};

NodeIndex child_of_kind(const SyntaxTree &p_tree, NodeIndex p_node, NodeKind p_kind) {
	for (const NodeIndex child : p_tree.children(p_node)) {
		if (p_tree.kind(child) == p_kind) {
			return child;
		}
	}
	return NO_NODE;
}

// What an inner class writes in its line, or as a line of its body, as a file does.
NodeIndex clause_of(const SyntaxTree &p_tree, NodeIndex p_class, uint8_t p_slot, NodeKind p_kind) {
	const NodeIndex written = p_tree.slot(p_class, p_slot);
	const NodeIndex body = p_tree.slot(p_class, slot::Class::Body);
	return written != NO_NODE || body == NO_NODE ? written : child_of_kind(p_tree, body, p_kind);
}

} // namespace

TokenNames::TokenNames(const TokenArray &p_tokens, base::NameTable &p_table) :
		names_(p_tokens.size()) {
	// A keyword is a name only after a `.`.
	bool after_period = false;
	for (TokenIndex token = 0; token < p_tokens.size(); token++) {
		const TokenKind kind = p_tokens.kind(token);
		if (is_trivia(kind)) {
			continue;
		}
		if (kind == TokenKind::Identifier || (after_period && is_keyword(kind))) {
			names_[token] = p_table.intern(p_tokens.text(token));
		}
		after_period = kind == TokenKind::Period;
	}
}

void write_tree(const ParsedFile &p_file, const TokenNames &p_names, NodeIndex p_root, NodeIndex p_node, std::vector<uint8_t> &r_bytes) {
	Encoder(p_file, p_names, p_root, r_bytes).run(p_node);
}

void CallInput::list(const Piece &p_piece, NodeIndex p_list) {
	const size_t count = words_.size();
	word(0);
	if (p_list == NO_NODE) {
		return;
	}
	for (const NodeIndex item : p_piece.file.tree.children(p_list)) {
		if (p_piece.file.tree.kind(item) != NodeKind::Error) {
			words_[count]++;
			tree(p_piece, item);
		}
	}
}

void CallInput::option(const Piece &p_piece, NodeIndex p_node) {
	word(p_node != NO_NODE);
	if (p_node != NO_NODE) {
		tree(p_piece, p_node);
	}
}

void CallInput::place(const Piece &p_piece, NodeIndex p_node) {
	const SyntaxTree &tree = p_piece.file.tree;
	const TokenIndex first = tree.begin_token(p_piece.root);
	word(p_node - p_piece.root);
	word(tree.begin_token(p_node) - first);
	word(tree.end_token(p_node) - first);
	word(child_of_kind(tree, p_node, NodeKind::Error) != NO_NODE);
}

void CallInput::typing(const Piece &p_declaration, NodeIndex p_param) {
	const SyntaxTree &tree = p_declaration.file.tree;
	const NodeIndex node = p_param == NO_NODE ? p_declaration.root : p_param;
	NodeIndex type = NO_NODE;
	NodeIndex value = NO_NODE;
	switch (tree.kind(node)) {
		case NodeKind::VarDecl:
		case NodeKind::ConstDecl:
			type = tree.slot(node, slot::Var::Type);
			value = tree.slot(node, slot::Var::Initializer);
			break;
		case NodeKind::Param:
			type = tree.slot(node, slot::Param::Type);
			value = tree.slot(node, slot::Param::Default);
			break;
		case NodeKind::Field:
			type = tree.slot(node, slot::Field::Type);
			break;
		case NodeKind::FuncDecl:
			type = tree.slot(node, slot::Func::Return);
			break;
		default:
			break;
	}
	if (type != NO_NODE) {
		word(0);
		this->tree(p_declaration, type);
	} else if (value != NO_NODE) {
		word(1);
		this->tree({ p_declaration.file, p_declaration.names, value }, value);
	} else {
		word(2);
		word(p_param != NO_NODE);
		if (p_param != NO_NODE) {
			place(p_declaration, p_param);
		}
	}
}

void CallInput::type_params(const Piece &p_declaration) {
	const SyntaxTree &tree = p_declaration.file.tree;
	NodeIndex owner = p_declaration.root;
	uint8_t slot = 0;
	switch (tree.kind(owner)) {
		case NodeKind::File:
			owner = child_of_kind(tree, owner, NodeKind::ClassNameClause);
			slot = slot::ClassName::TypeParams;
			break;
		case NodeKind::ClassDecl:
			slot = slot::Class::TypeParams;
			break;
		case NodeKind::FuncDecl:
			slot = slot::Func::TypeParams;
			break;
		case NodeKind::EnumDecl:
			slot = slot::Enum::TypeParams;
			break;
		case NodeKind::StructDecl:
			slot = slot::Struct::TypeParams;
			break;
		case NodeKind::InterfaceDecl:
			slot = slot::Interface::TypeParams;
			break;
		default:
			owner = NO_NODE;
			break;
	}
	list(p_declaration, owner == NO_NODE ? NO_NODE : tree.slot(owner, slot));
}

void CallInput::extends(const Piece &p_declaration) {
	const SyntaxTree &tree = p_declaration.file.tree;
	const NodeIndex root = p_declaration.root;
	switch (tree.kind(root)) {
		case NodeKind::File:
			return option(p_declaration, child_of_kind(tree, root, NodeKind::ExtendsClause));
		case NodeKind::ClassDecl:
			return option(p_declaration, clause_of(tree, root, slot::Class::Extends, NodeKind::ExtendsClause));
		default:
			return option(p_declaration, NO_NODE);
	}
}

void CallInput::interfaces(const Piece &p_declaration) {
	const SyntaxTree &tree = p_declaration.file.tree;
	const NodeIndex root = p_declaration.root;
	switch (tree.kind(root)) {
		case NodeKind::File:
			return list(p_declaration, child_of_kind(tree, root, NodeKind::ImplementsClause));
		case NodeKind::ClassDecl:
			return list(p_declaration, clause_of(tree, root, slot::Class::Implements, NodeKind::ImplementsClause));
		case NodeKind::InterfaceDecl:
			return list(p_declaration, tree.slot(root, slot::Interface::Extends));
		default:
			return list(p_declaration, NO_NODE);
	}
}

void CallInput::type(const Piece &p_declaration) {
	const SyntaxTree &tree = p_declaration.file.tree;
	const NodeIndex root = p_declaration.root;
	switch (tree.kind(root)) {
		case NodeKind::VarDecl:
		case NodeKind::ConstDecl:
			return option(p_declaration, tree.slot(root, slot::Var::Type));
		case NodeKind::Field:
			return option(p_declaration, tree.slot(root, slot::Field::Type));
		case NodeKind::FuncDecl:
			return option(p_declaration, tree.slot(root, slot::Func::Return));
		default:
			return option(p_declaration, NO_NODE);
	}
}

void CallInput::params(const Piece &p_declaration) {
	const SyntaxTree &tree = p_declaration.file.tree;
	const NodeIndex root = p_declaration.root;
	const size_t count = words_.size();
	word(0);
	const NodeIndex list = tree.kind(root) == NodeKind::FuncDecl ? tree.slot(root, slot::Func::Params) : NO_NODE;
	if (list == NO_NODE) {
		return;
	}
	const TokenIndex first = tree.begin_token(root);
	for (const NodeIndex param : tree.children(list)) {
		if (tree.kind(param) != NodeKind::Param) {
			continue;
		}
		words_[count]++;
		place(p_declaration, param);
		const TokenIndex name = name_token(tree, p_declaration.file.tokens, param);
		word(name != NO_TOKEN);
		if (name != NO_TOKEN) {
			word(p_declaration.names.of(name).index());
			word(name - first);
		}
		word(tree.has(param, slot::Param::Default));
		word((tree.attrs(param) & attr::ELIDED) != 0);
		word((tree.attrs(param) & attr::REST) != 0);
		option(p_declaration, tree.slot(param, slot::Param::Type));
	}
}

void CallInput::fields(const Piece &p_declaration) {
	const SyntaxTree &tree = p_declaration.file.tree;
	const NodeIndex root = p_declaration.root;
	list(p_declaration, tree.kind(root) == NodeKind::SignalDecl ? tree.slot(root, slot::Signal::Params) : NO_NODE);
}

void CallInput::accessors(const Piece &p_declaration) {
	const SyntaxTree &tree = p_declaration.file.tree;
	const NodeIndex root = p_declaration.root;
	const size_t count = words_.size();
	word(0);
	const NodeIndex list = tree.kind(root) == NodeKind::VarDecl ? tree.slot(root, slot::Var::Accessors) : NO_NODE;
	if (list == NO_NODE) {
		return;
	}
	for (const NodeIndex accessor : tree.children(list)) {
		if (tree.kind(accessor) == NodeKind::NamedAccessor) {
			words_[count]++;
			this->tree(p_declaration, accessor);
		}
	}
}

void CallInput::init(const Piece &p_declaration) {
	const SyntaxTree &tree = p_declaration.file.tree;
	const NodeIndex root = p_declaration.root;
	const bool untyped = tree.kind(root) == NodeKind::ConstDecl && !tree.has(root, slot::Var::Type);
	const NodeIndex value = untyped ? tree.slot(root, slot::Var::Initializer) : NO_NODE;
	option({ p_declaration.file, p_declaration.names, value }, value);
}

std::vector<uint8_t> CallInput::bytes() const {
	std::vector<uint8_t> bytes;
	bytes.reserve(4 + 4 * words_.size() + trees_.size());
	const auto word = [&](uint32_t p_value) {
		for (int i = 0; i < 4; i++) {
			bytes.push_back(uint8_t(p_value >> (8 * i)));
		}
	};
	word(uint32_t(4 * words_.size()));
	for (const uint32_t value : words_) {
		word(value);
	}
	bytes.insert(bytes.end(), trees_.begin(), trees_.end());
	return bytes;
}

} // namespace petrichor::compiler::syntax
