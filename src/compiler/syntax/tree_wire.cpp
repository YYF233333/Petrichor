#include "compiler/syntax/tree_wire.h"

#include <cstring>
#include <string>
#include <string_view>

namespace petrichor::compiler::syntax {

namespace {

constexpr uint32_t MAGIC = 0x31545350u; // "PST1"
constexpr uint8_t LIST_END = 255;
constexpr uint32_t NO_INDEX = 0xFFFFFFFFu;

class Encoder {
public:
	Encoder(const ParsedFile &p_file, const TokenNames &p_names, NodeIndex p_root, std::vector<uint8_t> &r_bytes) :
			tree_(p_file.tree), tokens_(p_file.tokens), names_(p_names), root_(p_root), first_(p_file.tree.begin_token(p_root)), bytes_(r_bytes) {}

	void run(TreePart p_part, bool p_errors) {
		word(MAGIC);
		byte(uint8_t(p_part));
		byte(p_errors);
		const NodeIndex end = root_ + tree_.subtree_size(root_);
		for (NodeIndex node = root_; node < end;) {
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
		const TokenIndex start = tree_.begin_token(p_node);
		bool complete = false;
		const TokenIndex last = node_path_last(tokens_, start, complete);
		// The end of a lambda's line cuts a path that goes on in the next.
		complete = complete && last < tree_.end_token(p_node);
		byte(complete);
		if (!complete) {
			return;
		}
		std::string path;
		for (TokenIndex token = start; token <= last; token++) {
			const TokenKind kind = tokens_.kind(token);
			if (kind == TokenKind::String) {
				path += string_value(tokens_, token);
			} else if (kind != TokenKind::Dollar && !is_trivia(kind)) {
				path += tokens_.text(token);
			}
		}
		text(path);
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

void encode_tree(const ParsedFile &p_file, const TokenNames &p_names, NodeIndex p_root, TreePart p_part, std::vector<uint8_t> &r_bytes) {
	r_bytes.clear();
	Encoder(p_file, p_names, p_root, r_bytes).run(p_part, p_file.has_errors());
}

} // namespace petrichor::compiler::syntax
