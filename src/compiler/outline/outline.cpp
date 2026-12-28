#include "compiler/outline/outline.h"

#include <string_view>

namespace petrichor::compiler::outline {

namespace {

using namespace syntax;

std::string_view name_of(const ParsedFile &p_file, NodeIndex p_node) {
	const auto token = name_token(p_file.tree, p_file.tokens, p_node);
	return token == NO_TOKEN ? std::string_view() : p_file.tokens.text(token);
}

std::string path_literal(const ParsedFile &p_file, NodeIndex p_node) {
	if (p_node != NO_NODE && p_file.tree.kind(p_node) == NodeKind::Literal) {
		const auto token = lead_token(p_file.tree, p_file.tokens, p_node);
		if (token != NO_TOKEN && p_file.tokens.kind(token) == TokenKind::String) {
			return string_value(p_file.tokens, token);
		}
	}
	return {};
}

Base base_of(const ParsedFile &p_file, NodeIndex p_node) {
	const auto target = p_file.tree.slot(p_node, slot::Extends::Target);
	if (target == NO_NODE) {
		return {};
	}
	if (p_file.tree.kind(target) == NodeKind::TypeName) {
		const auto names = dotted_name(p_file.tree, target);
		if (names.size() == 1 && p_file.tree.child_count(target) == 1) {
			return { Base::Kind::Name, std::string(p_file.tokens.text(names.front())) };
		}
		return { Base::Kind::Qualified, {} };
	}
	if (p_file.tree.kind(target) == NodeKind::Literal) {
		return { Base::Kind::Path, path_literal(p_file, target) };
	}
	return {};
}

bool reflected(const ParsedFile &p_file, NodeIndex p_node) {
	const auto notes = p_file.tree.slot(p_node, slot::Signal::Annotations);
	if (notes != NO_NODE) {
		for (const auto note : p_file.tree.children(notes)) {
			if (p_file.tree.kind(note) == NodeKind::Annotation && name_of(p_file, note) == "reflect") {
				return true;
			}
		}
	}
	return false;
}

NodeIndex body_of(const SyntaxTree &p_tree, NodeIndex p_node) {
	switch (p_tree.kind(p_node)) {
		case NodeKind::ClassDecl:
			return p_tree.slot(p_node, slot::Class::Body);
		case NodeKind::StructDecl:
			return p_tree.slot(p_node, slot::Struct::Body);
		case NodeKind::InterfaceDecl:
			return p_tree.slot(p_node, slot::Interface::Body);
		default:
			return NO_NODE;
	}
}

} // namespace

Header header(const syntax::ParsedFile &p_file) {
	Header result;
	const auto &tree = p_file.tree;
	bool named = false;
	bool extends = false;
	for (const auto item : tree.children(tree.root())) {
		switch (tree.kind(item)) {
			case NodeKind::ClassNameClause:
				if (!named) {
					result.class_name = name_of(p_file, item);
					named = true;
				}
				break;
			case NodeKind::ExtendsClause:
				if (!extends) {
					result.base = base_of(p_file, item);
					extends = true;
				}
				break;
			case NodeKind::Annotation: {
				const auto name = name_of(p_file, item);
				if (name == "abstract") {
					result.is_abstract = true;
				} else if (name == "tool") {
					result.is_tool = true;
				} else if (name == "icon" && result.icon_path.empty()) {
					result.icon_path = path_literal(p_file, tree.first_child(item));
				}
				break;
			}
			case NodeKind::SignalDecl: {
				const auto name = name_of(p_file, item);
				if (name.empty() || !reflected(p_file, item)) {
					break;
				}
				auto &signal = result.signals.emplace_back();
				signal.name = name;
				const auto params = tree.slot(item, slot::Signal::Params);
				if (params != NO_NODE) {
					for (const auto param : tree.children(params)) {
						const auto part = name_of(p_file, param);
						if (!part.empty()) {
							signal.params.emplace_back(part);
						}
					}
				}
				break;
			}
			default:
				break;
		}
	}
	return result;
}

std::vector<Function> functions(const syntax::ParsedFile &p_file, bool p_nested) {
	struct Scope {
		NodeIndex next;
		NodeIndex end;
		size_t prefix;
	};
	const auto &tree = p_file.tree;
	std::vector<Scope> stack{ { tree.root() + 1, tree.size(), 0 } };
	std::vector<Function> result;
	std::string prefix;
	while (!stack.empty()) {
		Scope &scope = stack.back();
		prefix.resize(scope.prefix);
		if (scope.next >= scope.end) {
			stack.pop_back();
			continue;
		}
		const auto item = scope.next;
		scope.next += tree.subtree_size(item);
		if (tree.kind(item) == NodeKind::FuncDecl) {
			const auto name = name_token(tree, p_file.tokens, item);
			if (name != NO_TOKEN) {
				result.push_back({ prefix + std::string(p_file.tokens.text(name)), p_file.lines.line_of(p_file.tokens.offset(name)) + 1 });
			}
		} else if (p_nested) {
			const auto body = body_of(tree, item);
			if (body != NO_NODE) {
				const auto name = name_of(p_file, item);
				if (!name.empty()) {
					prefix += name;
					prefix += '.';
				}
				stack.push_back({ body + 1, body + tree.subtree_size(body), prefix.size() });
			}
		}
	}
	return result;
}

} // namespace petrichor::compiler::outline
