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

} // namespace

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

namespace {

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

// The file that an item is of, or its class.
wire::DeclId owner_of(const wire::Item &p_item) {
	using I = wire::Item;
	switch (p_item.kind()) {
		case I::Kind::Alias:
			return p_item.if_is<I::Alias>()->k;
		case I::Kind::Base:
			return p_item.if_is<I::Base>()->c;
		case I::Kind::Params:
			return p_item.if_is<I::Params>()->d;
		case I::Kind::Cls:
			return p_item.if_is<I::Cls>()->c;
		case I::Kind::Iface:
			return p_item.if_is<I::Iface>()->i;
		case I::Kind::Type:
			return p_item.if_is<I::Type>()->d;
		case I::Kind::Const:
			return p_item.if_is<I::Const>()->d;
		case I::Kind::Legal:
			return p_item.if_is<I::Legal>()->d;
		case I::Kind::Body:
			return p_item.if_is<I::Body>()->b.owner;
		case I::Kind::Required:
			return p_item.if_is<I::Required>()->c;
		case I::Kind::Loaded:
			return { p_item.if_is<I::Loaded>()->file, 0 };
	}
	return {};
}

// The node of a parameter of a function or signal.
NodeIndex param_of(const syntax::SyntaxTree &p_tree, NodeIndex p_node, uint32_t p_index) {
	const bool signal = p_tree.kind(p_node) == NodeKind::SignalDecl;
	if (!signal && p_tree.kind(p_node) != NodeKind::FuncDecl) {
		return NO_NODE;
	}
	const NodeIndex list = p_tree.slot(p_node, signal ? uint8_t(slot::Signal::Params) : uint8_t(slot::Func::Params));
	if (list != NO_NODE) {
		for (const NodeIndex param : p_tree.children(list)) {
			if (p_tree.kind(param) == (signal ? NodeKind::Field : NodeKind::Param) && p_index-- == 0) {
				return param;
			}
		}
	}
	return NO_NODE;
}

// The type in `@parent(T)` or `@owner(T)`, of which the first counts.
NodeIndex related_type(const outline::Script &p_script, uint32_t p_place, std::string_view p_name) {
	const syntax::ParsedFile &file = *p_script.tree;
	const outline::Decl &decl = p_script.outline->decls[p_place];
	for (uint32_t i = 0; i < decl.annotation_count; i++) {
		const NodeIndex node = p_script.outline->annotations[decl.first_annotation + i].node;
		const syntax::TokenIndex name = syntax::name_token(file.tree, file.tokens, node);
		if (name == syntax::NO_TOKEN || file.tokens.text(name) != p_name) {
			continue;
		}
		for (const NodeIndex argument : file.tree.children(node)) {
			if (file.tree.kind(argument) == NodeKind::TypeOperand) {
				return file.tree.first_child(argument);
			}
		}
		return NO_NODE;
	}
	return NO_NODE;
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

bool ScriptInputs::write(CallInput &r_input, const wire::Item &p_item) const {
	using I = wire::Item;
	using P = wire::Part;
	const wire::DeclId owner = owner_of(p_item);
	const outline::Script *script = decls_->script(owner.file);
	const uint32_t place = script ? script->outline->find(owner.path) : NONE;
	if (place == NONE) {
		return false;
	}
	const NodeIndex node = script->outline->decls[place].node;
	const Piece declaration{ *script->tree, *script->names, node };
	const auto code = [&](const wire::Role &p_role) {
		for (const Code &body : bodies_of(*script, place)) {
			if (body.role == p_role) {
				return body.root;
			}
		}
		return NO_NODE;
	};
	write_words(r_input, p_item);
	switch (p_item.kind()) {
		case I::Kind::Alias:
		case I::Kind::Const: {
			const NodeIndex value = code({ wire::Role::Init{} });
			if (p_item.kind() == I::Kind::Const) {
				r_input.word(value != NO_NODE);
			} else if (value == NO_NODE) {
				return false;
			}
			if (value != NO_NODE) {
				r_input.tree({ *script->tree, *script->names, value }, value);
			}
			return true;
		}
		case I::Kind::Base:
			r_input.extends(declaration);
			return true;
		case I::Kind::Params:
			r_input.type_params(declaration);
			return true;
		case I::Kind::Cls:
		case I::Kind::Iface:
			r_input.interfaces(declaration);
			return true;
		case I::Kind::Type: {
			const wire::Part &part = p_item.if_is<I::Type>()->p;
			if (part.if_is<P::Parent>() || part.if_is<P::Owner>()) {
				const NodeIndex type = related_type(*script, place, part.if_is<P::Parent>() ? "parent" : "owner");
				if (type == NO_NODE) {
					return false;
				}
				// Front.Typing.written
				r_input.word(0);
				r_input.tree(declaration, type);
				return true;
			}
			const P::Param *param = part.if_is<P::Param>();
			const NodeIndex at = param ? param_of(script->tree->tree, node, param->i) : NO_NODE;
			r_input.typing(declaration, at);
			return !param || at != NO_NODE;
		}
		case I::Kind::Legal:
			r_input.head(declaration);
			return true;
		case I::Kind::Body: {
			const wire::Role &role = p_item.if_is<I::Body>()->b.role;
			const NodeIndex root = code(role);
			if (root == NO_NODE) {
				return false;
			}
			write_code(r_input, *script, { role, root });
			return true;
		}
		case I::Kind::Required:
		case I::Kind::Loaded:
			return true;
	}
	return false;
}

std::optional<wire::Bytes> ScriptInputs::item(const wire::Item &p_item) const {
	const outline::Script *script = decls_->script(owner_of(p_item).file);
	if (!script) {
		return std::nullopt;
	}
	CallInput input(script->tree->has_errors());
	return write(input, p_item) ? std::optional<wire::Bytes>(input.bytes()) : std::nullopt;
}

wire::Bytes ScriptInputs::cycle(const std::vector<wire::Item> &p_items) const {
	const bool errors = std::any_of(p_items.begin(), p_items.end(), [&](const wire::Item &p_item) { return decls_->script(owner_of(p_item).file)->tree->has_errors(); });
	CallInput input(errors);
	input.word(uint32_t(p_items.size()));
	for (const wire::Item &item : p_items) {
		write(input, item);
	}
	return input.bytes();
}

std::vector<wire::Item> ScriptInputs::heads(uint32_t p_file) const {
	using I = wire::Item;
	using P = wire::Part;
	std::vector<I> found;
	for (const auto &[id, place] : decls_->declarations(p_file)) {
		const wire::Decl decl = *decls_->decl(id);
		switch (decl.kind) {
			case wire::DeclKind::Cls:
				found.push_back({ I::Base{ id } });
				found.push_back({ I::Cls{ id } });
				break;
			case wire::DeclKind::Iface:
				found.push_back({ I::Iface{ id } });
				break;
			case wire::DeclKind::Var:
			case wire::DeclKind::Field:
				found.push_back({ I::Type{ id, { P::Value{} } } });
				break;
			case wire::DeclKind::Const:
				if (decl.typed) {
					found.push_back({ I::Type{ id, { P::Value{} } } });
				} else {
					found.push_back({ I::Alias{ id, std::nullopt } });
				}
				break;
			case wire::DeclKind::Case:
				found.push_back({ I::Const{ id } });
				break;
			case wire::DeclKind::Func:
				found.push_back({ I::Type{ id, { P::Result{} } } });
				[[fallthrough]];
			case wire::DeclKind::Signal:
				for (uint32_t i = 0; i < decl.params.size(); i++) {
					found.push_back({ I::Type{ id, { P::Param{ i } } } });
				}
				break;
			default:
				break;
		}
		if (!decl.type_params.empty()) {
			found.push_back({ I::Params{ id } });
		}
	}
	// After what they ask for, so that few of them are begun twice.
	for (const auto &[id, place] : decls_->declarations(p_file)) {
		found.push_back({ I::Legal{ id } });
	}
	return found;
}

std::vector<wire::Item> ScriptInputs::body_items(uint32_t p_file) const {
	const outline::Script &script = *decls_->script(p_file);
	std::vector<wire::Item> found;
	for (const auto &[id, place] : decls_->declarations(p_file)) {
		for (const Code &code : bodies_of(script, place)) {
			found.push_back({ wire::Item::Body{ { id, code.role } } });
		}
	}
	return found;
}

wire::Bytes ScriptInputs::file(uint32_t p_file) const {
	return file(p_file, false);
}

wire::Bytes ScriptInputs::whole(uint32_t p_file) const {
	return file(p_file, true);
}

wire::Bytes ScriptInputs::file(uint32_t p_file, bool p_bodies) const {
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
		if (p_bodies) {
			for (Code &code : bodies_of(script, place)) {
				bodies.emplace_back(id, std::move(code));
			}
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
