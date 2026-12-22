#include "compiler/front/input.h"

#include <algorithm>

namespace petrichor::compiler::front {

using outline::NONE;
using syntax::CallInput;
using syntax::NO_NODE;
using syntax::NodeIndex;
using syntax::NodeKind;
using syntax::Piece;

namespace slot = syntax::slot;

namespace {

void write_id(CallInput &r_input, wire::DeclId p_decl) {
	r_input.word(p_decl.file);
	r_input.word(p_decl.path);
}

// The words of a value.
template <typename T>
void write_words(CallInput &r_input, const T &p_value) {
	wire::Bytes bytes;
	write(bytes, p_value);
	wire::Reader words(bytes);
	uint32_t word;
	while (words.word(word)) {
		r_input.word(word);
	}
}

// A body, and the node from which its ids count.
struct Code {
	wire::Role role;
	NodeIndex root;
};

NodeIndex accessor_of(const syntax::SyntaxTree &p_tree, NodeIndex p_variable, NodeKind p_kind) {
	const NodeIndex accessors = p_tree.slot(p_variable, slot::Var::Accessors);
	if (accessors != NO_NODE) {
		for (const NodeIndex accessor : p_tree.children(accessors)) {
			if (p_tree.kind(accessor) == p_kind) {
				return accessor;
			}
		}
	}
	return NO_NODE;
}

// The bodies of a declaration as Front.Decl.roles has them.
std::vector<Code> bodies_of(const outline::Script &p_script, uint32_t p_place) {
	const outline::Outline &outline = *p_script.outline;
	const syntax::SyntaxTree &tree = p_script.tree->tree;
	const outline::Decl &decl = outline.decls[p_place];
	std::vector<Code> found;
	for (uint32_t i = 0; i < decl.annotation_count; i++) {
		found.push_back({ { wire::Role::Annotation{ i } }, outline.annotations[decl.first_annotation + i].node });
	}
	bool setter = false;
	bool getter = false;
	for (uint32_t i = 0; i < decl.body_count; i++) {
		const outline::BodyRef &body = outline.bodies[decl.first_body + i];
		switch (body.id.role) {
			case base::BodyRole::FuncBody:
				found.push_back({ { wire::Role::Func{} }, body.root });
				break;
			case base::BodyRole::Initializer:
			case base::BodyRole::FieldDefault:
			case base::BodyRole::EnumValueExpr:
				found.push_back({ { wire::Role::Init{} }, body.root });
				break;
			case base::BodyRole::ParamDefault:
				found.push_back({ { wire::Role::Default{ body.id.index } }, body.root });
				break;
			// A second one is an error of the parser, and the first counts.
			case base::BodyRole::Setter:
				if (!setter) {
					found.push_back({ { wire::Role::Setter{} }, accessor_of(tree, decl.node, NodeKind::SetterDecl) });
				}
				setter = true;
				break;
			case base::BodyRole::Getter:
				if (!getter) {
					found.push_back({ { wire::Role::Getter{} }, body.root });
				}
				getter = true;
				break;
			case base::BodyRole::AnnotationArgs:
				break;
		}
	}
	return found;
}

void write_code(CallInput &r_input, const outline::Script &p_script, const Code &p_code) {
	const Piece piece{ *p_script.tree, *p_script.names, p_code.root };
	if (p_code.role.kind() == wire::Role::Kind::Setter) {
		const syntax::SyntaxTree &tree = p_script.tree->tree;
		r_input.tree(piece, tree.slot(p_code.root, slot::Setter::Params));
		r_input.tree(piece, tree.slot(p_code.root, slot::Setter::Body));
	} else {
		r_input.tree(piece, p_code.root);
	}
}

// Where the members of a declaration stand, and annotations that belong to none.
NodeIndex members_of(const syntax::SyntaxTree &p_tree, NodeIndex p_node) {
	switch (p_tree.kind(p_node)) {
		case NodeKind::File:
			return p_node;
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

ScriptInputs::ScriptInputs(const outline::DeclFacts &p_decls) :
		decls_(&p_decls) {}

wire::Bytes ScriptInputs::file(uint32_t p_file) const {
	const outline::Script &script = *decls_->script(p_file);
	const outline::Outline &outline = *script.outline;
	const syntax::SyntaxTree &tree = script.tree->tree;
	const auto declarations = decls_->declarations(p_file);
	const auto piece = [&](NodeIndex p_root) { return Piece{ *script.tree, *script.names, p_root }; };

	CallInput input(script.tree->has_errors());
	input.word(p_file);
	input.word(uint32_t(declarations.size()));
	for (const auto &[id, place] : declarations) {
		write_id(input, id);
		input.head(piece(outline.decls[place].node));
	}

	std::vector<std::pair<wire::DeclId, Code>> bodies;
	for (const auto &[id, place] : declarations) {
		for (Code &code : bodies_of(script, place)) {
			bodies.emplace_back(id, std::move(code));
		}
	}
	input.word(uint32_t(bodies.size()));
	for (const auto &[id, code] : bodies) {
		write_words(input, wire::BodyId{ id, code.role });
		write_code(input, script, code);
	}

	struct Directive {
		wire::DeclId owner;
		uint32_t before;
		NodeIndex root;
		NodeIndex node;
	};
	std::vector<Directive> directives;
	for (const auto &[id, place] : declarations) {
		const outline::Decl &decl = outline.decls[place];
		const NodeIndex list = members_of(tree, decl.node);
		if (list == NO_NODE) {
			continue;
		}
		std::vector<NodeIndex> members;
		for (const wire::DeclId member : decls_->members(id)) {
			members.push_back(outline.decls[outline.find(member.path)].node);
		}
		for (const NodeIndex item : tree.children(list)) {
			if (tree.kind(item) != NodeKind::Annotation) {
				continue;
			}
			const auto own = outline.annotations.begin() + decl.first_annotation;
			if (std::any_of(own, own + decl.annotation_count, [&](const outline::Annotation &p_own) { return p_own.node == item; })) {
				continue;
			}
			const uint32_t before = uint32_t(std::count_if(members.begin(), members.end(), [&](NodeIndex p_member) { return p_member < item; }));
			directives.push_back({ id, before, decl.node, item });
		}
	}
	input.word(uint32_t(directives.size()));
	for (const Directive &directive : directives) {
		write_id(input, directive.owner);
		input.word(directive.before);
		input.tree(piece(directive.root), directive.node);
	}
	return input.bytes();
}

} // namespace petrichor::compiler::front
