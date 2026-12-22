#include "syntax/tree_text.h"

#include "compiler/syntax/cst.h"

#include <algorithm>
#include <cstring>
#include <iterator>

namespace petrichor::tests {

using syntax::NodeKind;
using syntax::TokenKind;

namespace {

const char *const BINARY[] = { "or", "and", "in", "not in", "==", "!=", "<", "<=", ">", ">=", "|", "^", "&", "<<", ">>", "+", "-", "*", "/", "%", "**" };
const char *const UNARY[] = { "-", "+", "~", "not" };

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

class Reader {
public:
	Reader(const std::vector<uint8_t> &p_bytes, const NamedParse &p_parse, WireText &r_text) :
			bytes_(p_bytes), parse_(p_parse), out_(r_text) {}

	void read(syntax::TreePart p_part) {
		if (word() != 0x31545350u || byte() != uint8_t(p_part) || byte() != uint8_t(parse_.file->has_errors())) {
			return;
		}
		out_.text = node();
		out_.whole = at_ == bytes_.size();
	}

private:
	uint8_t byte() { return at_ < bytes_.size() ? bytes_[at_++] : uint8_t(255); }
	uint32_t word() {
		uint32_t value = 0;
		for (int i = 0; i < 4; i++) {
			value |= uint32_t(byte()) << (8 * i);
		}
		return value;
	}
	uint64_t double_word() {
		const uint64_t low = word();
		return low | uint64_t(word()) << 32;
	}
	std::string string() {
		const uint32_t size = word();
		std::string value;
		while (value.size() < size && at_ < bytes_.size()) {
			value += char(byte());
		}
		return "\"" + value + "\"";
	}
	std::string name(uint32_t p_id) const {
		const auto found = parse_.texts.find(p_id);
		return found == parse_.texts.end() ? "?" : found->second;
	}

	std::string literal() {
		const TokenKind kind = TokenKind(byte());
		switch (kind) {
			case TokenKind::Int:
				return byte() ? "2^63" : std::to_string(int64_t(double_word()));
			case TokenKind::Float: {
				const uint64_t bits = double_word();
				double value;
				std::memcpy(&value, &bits, sizeof(value));
				return std::to_string(value);
			}
			case TokenKind::String:
				return string();
			case TokenKind::StringName:
				return "&" + string();
			case TokenKind::NodePath:
				return "^" + string();
			case TokenKind::Identifier:
				return "None";
			default:
				return syntax::token_spelling(kind) ? syntax::token_spelling(kind) : "?";
		}
	}

	std::string declared_name(WireRow &r_row) {
		const uint32_t id = word();
		r_row.name_token = word();
		return r_row.name_token == syntax::NO_TOKEN ? "-" : name(id);
	}

	// What the node's own tokens say; empty for most kinds.
	std::string data(WireRow &r_row) {
		switch (r_row.kind) {
			case NodeKind::NamedEntry:
				return string();
			case NodeKind::TypeSegment:
				return name(word());
			case NodeKind::Name:
				return TokenKind(byte()) == TokenKind::Super ? "super" : name(word());
			case NodeKind::Literal:
				return literal();
			case NodeKind::GetNode:
				return byte() ? string() : "cut";
			case NodeKind::Unary:
				return UNARY[byte() % std::size(UNARY)];
			case NodeKind::AssignStmt:
				return syntax::token_spelling(TokenKind(byte()));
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
			case NodeKind::FieldPattern:
				return declared_name(r_row);
			default:
				return std::string();
		}
	}

	static std::string attributes(NodeKind p_kind, uint8_t p_attrs) {
		const char *const names[] = { p_kind == NodeKind::NamedAccessor ? "SETTER" : "PUB", "STATIC", "ASYNC", "INFERRED", "REST", "ELIDED", "NEGATED", "PARENS" };
		std::string text;
		for (int bit = 0; bit < 8; bit++) {
			if (p_attrs >> bit & 1) {
				text += (text.empty() ? "{" : " ") + std::string(names[bit]);
			}
		}
		return text.empty() ? text : text + "}";
	}

	std::string node() {
		WireRow row;
		row.kind = NodeKind(std::min(byte(), uint8_t(NodeKind::TooDeep)));
		row.attrs = byte();
		row.slots = byte();
		row.damaged = byte();
		row.id = word();
		row.first = word();
		row.stop = word();
		const size_t index = out_.rows.size();
		out_.rows.push_back(row);
		const std::string said = data(row);
		out_.rows[index] = row;

		std::vector<std::string> parts;
		if (syntax::layout_of(row.kind) == syntax::Layout::List) {
			while (at_ < bytes_.size() && bytes_[at_] != 255) {
				const std::string op = row.kind == NodeKind::BinaryChain && !parts.empty() ? std::string(BINARY[byte() % std::size(BINARY)]) + " " : "";
				parts.push_back(op + node());
			}
			at_++;
		} else {
			const std::vector<const char *> slots = slot_names(row.kind);
			for (uint32_t slot = 0; slot < 8; slot++) {
				if (row.slots >> slot & 1) {
					parts.push_back((slot < slots.size() ? std::string(slots[slot]) + "=" : "") + node());
				}
			}
		}
		return written(row, said, parts);
	}

	static std::string joined(const std::vector<std::string> &p_parts, const char *p_between) {
		std::string text;
		for (const std::string &part : p_parts) {
			text += (text.empty() ? "" : p_between) + part;
		}
		return text;
	}

	static std::string written(const WireRow &p_row, const std::string &p_said, const std::vector<std::string> &p_parts) {
		const std::string damaged = p_row.damaged ? "!" : "";
		const std::string options(p_row.attrs, '?');
		switch (p_row.kind) {
			case NodeKind::Name:
			case NodeKind::Literal:
				return p_said + damaged;
			case NodeKind::SelfExpr:
				return "self";
			case NodeKind::GetNode:
				return "$" + p_said;
			case NodeKind::MemberLink:
				return "." + p_said + damaged;
			case NodeKind::TypeSegment:
				return p_said + damaged + (p_parts.empty() ? "" : "[" + joined(p_parts, ", ") + "]");
			case NodeKind::TypeName: {
				std::string path = joined(p_parts, ".");
				const std::string cut = "Missing";
				if (path.size() > cut.size() && path.compare(path.size() - cut.size(), cut.size(), cut) == 0) {
					path.replace(path.size() - cut.size(), cut.size(), "!");
				}
				return path + damaged + options;
			}
			case NodeKind::ParenType:
				return "(" + joined(p_parts, " ") + ")" + damaged + options;
			default:
				return std::string(syntax::node_kind_name(p_row.kind)) + damaged + (p_said.empty() ? "" : ":" + p_said) + attributes(p_row.kind, p_row.attrs) + (p_parts.empty() ? "" : "(" + joined(p_parts, " ") + ")");
		}
	}

	const std::vector<uint8_t> &bytes_;
	const NamedParse &parse_;
	WireText &out_;
	size_t at_ = 0;
};

} // namespace

NamedParse::NamedParse(const std::string &p_text) :
		file(parse_text(tables, p_text)), names(file->tokens, tables.tables.names) {
	for (syntax::TokenIndex token = 0; token < file->tokens.size(); token++) {
		if (names.of(token).is_valid()) {
			texts[names.of(token).index()] = file->tokens.text(token);
		}
	}
}

WireText read_wire(const std::vector<uint8_t> &p_bytes, const NamedParse &p_parse, syntax::TreePart p_part) {
	WireText text;
	Reader(p_bytes, p_parse, text).read(p_part);
	return text;
}

std::string tree_text(const NamedParse &p_parse, syntax::NodeIndex p_root, syntax::TreePart p_part) {
	std::vector<uint8_t> bytes;
	syntax::encode_tree(*p_parse.file, p_parse.names, p_root, p_part, bytes);
	const WireText read = read_wire(bytes, p_parse, p_part);
	return read.whole ? read.text : "?";
}

} // namespace petrichor::tests
