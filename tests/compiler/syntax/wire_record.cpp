// fopen() without MSVC's warning in favour of its own.
#define _CRT_SECURE_NO_WARNINGS

#include "syntax/wire_record.h"

#include "compiler/syntax/cst.h"

namespace petrichor::tests {

using syntax::CallInput;
using syntax::NO_NODE;
using syntax::NodeIndex;
using syntax::NodeKind;
using syntax::Piece;

namespace slot = syntax::slot;

namespace {

constexpr uint8_t ITEM = uint8_t(TreePart::Type) + 1;
constexpr uint8_t FILE_INPUT = ITEM + 2;
constexpr uint8_t PROBE = FILE_INPUT + 1;

// CoreK.Role, by position.
enum Role : uint32_t { Func,
	Init,
	Default,
	Getter,
	Setter,
	Annotation };

struct Body {
	uint32_t owner;
	Role role;
	uint32_t index; // Of a default or an annotation.
	NodeIndex root;
};

struct Directive {
	uint32_t owner;
	uint32_t before;
	NodeIndex node;
};

// What a file declares, in the order of the nodes.
class Declarations {
public:
	std::vector<NodeIndex> all; // The first is the class of the file.
	std::vector<Body> bodies;
	std::vector<Directive> directives;

	explicit Declarations(const syntax::SyntaxTree &p_tree) :
			tree_(p_tree) {
		all.push_back(0);
		members(0, 0);
	}

private:
	void members(NodeIndex p_list, uint32_t p_owner) {
		uint32_t before = 0;
		for (const NodeIndex member : tree_.children(p_list)) {
			switch (tree_.kind(member)) {
				case NodeKind::Annotation:
					directives.push_back({ p_owner, before, member });
					break;
				case NodeKind::ClassDecl:
				case NodeKind::StructDecl:
				case NodeKind::InterfaceDecl:
				case NodeKind::EnumDecl:
				case NodeKind::VarDecl:
				case NodeKind::ConstDecl:
				case NodeKind::FuncDecl:
				case NodeKind::SignalDecl:
					before++;
					declaration(member);
					break;
				default:
					break;
			}
		}
	}

	void declaration(NodeIndex p_node) {
		const uint32_t self = uint32_t(all.size());
		all.push_back(p_node);
		const auto body = [&](Role p_role, NodeIndex p_root, uint32_t p_index = 0) {
			if (p_root != NO_NODE) {
				bodies.push_back({ self, p_role, p_index, p_root });
			}
		};
		const auto annotations = [&](uint8_t p_slot) {
			uint32_t index = 0;
			const NodeIndex list = tree_.slot(p_node, p_slot);
			if (list != NO_NODE) {
				for (const NodeIndex annotation : tree_.children(list)) {
					if (tree_.kind(annotation) == NodeKind::Annotation) {
						body(Role::Annotation, annotation, index++);
					}
				}
			}
		};
		switch (tree_.kind(p_node)) {
			case NodeKind::ClassDecl:
				annotations(slot::Class::Annotations);
				return members(tree_.slot(p_node, slot::Class::Body), self);
			case NodeKind::StructDecl:
				annotations(slot::Struct::Annotations);
				return members(tree_.slot(p_node, slot::Struct::Body), self);
			case NodeKind::InterfaceDecl:
				annotations(slot::Interface::Annotations);
				return members(tree_.slot(p_node, slot::Interface::Body), self);
			case NodeKind::EnumDecl:
				annotations(slot::Enum::Annotations);
				for (const NodeIndex value : tree_.children(tree_.slot(p_node, slot::Enum::Values))) {
					if (tree_.kind(value) == NodeKind::EnumValue) {
						declaration(value);
					}
				}
				return;
			case NodeKind::EnumValue: {
				body(Role::Init, tree_.slot(p_node, slot::EnumValue::Value));
				const NodeIndex payload = tree_.slot(p_node, slot::EnumValue::Payload);
				if (payload != NO_NODE) {
					for (const NodeIndex field : tree_.children(payload)) {
						if (tree_.kind(field) == NodeKind::Field) {
							declaration(field);
						}
					}
				}
				return;
			}
			case NodeKind::VarDecl:
			case NodeKind::ConstDecl: {
				annotations(slot::Var::Annotations);
				body(Role::Init, tree_.slot(p_node, slot::Var::Initializer));
				const NodeIndex accessors = tree_.slot(p_node, slot::Var::Accessors);
				if (accessors != NO_NODE) {
					for (const NodeIndex accessor : tree_.children(accessors)) {
						if (tree_.kind(accessor) == NodeKind::SetterDecl) {
							body(Role::Setter, accessor);
						} else if (tree_.kind(accessor) == NodeKind::GetterDecl) {
							body(Role::Getter, tree_.slot(accessor, slot::Getter::Body));
						}
					}
				}
				return;
			}
			case NodeKind::FuncDecl: {
				annotations(slot::Func::Annotations);
				uint32_t index = 0;
				for (const NodeIndex param : tree_.children(tree_.slot(p_node, slot::Func::Params))) {
					if (tree_.kind(param) == NodeKind::Param) {
						body(Role::Default, tree_.slot(param, slot::Param::Default), index);
						index++;
					}
				}
				return body(Role::Func, tree_.slot(p_node, slot::Func::Body));
			}
			case NodeKind::SignalDecl:
				return annotations(slot::Signal::Annotations);
			default:
				return;
		}
	}

	const syntax::SyntaxTree &tree_;
};

} // namespace

WireRecord::WireRecord(const char *p_path) :
		file_(p_path ? std::fopen(p_path, "wb") : nullptr) {}

WireRecord::~WireRecord() {
	if (file_) {
		std::fclose(file_);
	}
}

void WireRecord::add(uint8_t p_what, const std::vector<uint8_t> &p_bytes) {
	if (file_) {
		const uint32_t size = uint32_t(p_bytes.size()) + 1;
		const uint8_t head[5] = { uint8_t(size), uint8_t(size >> 8), uint8_t(size >> 16), uint8_t(size >> 24), p_what };
		std::fwrite(head, 1, sizeof(head), file_);
		std::fwrite(p_bytes.data(), 1, p_bytes.size(), file_);
	}
}

void WireRecord::tree(TreePart p_part, bool p_errors, const std::vector<uint8_t> &p_bytes) {
	buffer_.assign(1, p_errors);
	buffer_.insert(buffer_.end(), p_bytes.begin(), p_bytes.end());
	add(uint8_t(p_part), buffer_);
}

void WireRecord::inputs(const syntax::ParsedFile &p_file, const syntax::TokenNames &p_names, bool p_items) {
	const syntax::SyntaxTree &tree = p_file.tree;
	const Declarations found(tree);
	const auto piece = [&](NodeIndex p_root) { return Piece{ p_file, p_names, p_root }; };
	constexpr uint32_t FILE_ID = 1;
	const auto decl_id = [&](CallInput &r_input, uint32_t p_declaration) {
		r_input.word(FILE_ID);
		r_input.word(p_declaration);
	};
	const auto body_id = [&](CallInput &r_input, const Body &p_body) {
		decl_id(r_input, p_body.owner);
		r_input.word(p_body.role);
		if (p_body.role == Role::Default || p_body.role == Role::Annotation) {
			r_input.word(p_body.index);
		}
	};
	const auto body_trees = [&](CallInput &r_input, const Body &p_body) {
		if (p_body.role == Role::Setter) {
			r_input.tree(piece(p_body.root), tree.slot(p_body.root, slot::Setter::Params));
			r_input.tree(piece(p_body.root), tree.slot(p_body.root, slot::Setter::Body));
		} else {
			r_input.tree(piece(p_body.root), p_body.root);
		}
	};

	CallInput file(p_file.has_errors());
	file.word(FILE_ID);
	file.word(uint32_t(found.all.size()));
	for (uint32_t i = 0; i < found.all.size(); i++) {
		decl_id(file, i);
		file.head(piece(found.all[i]));
	}
	file.word(uint32_t(found.bodies.size()));
	for (const Body &body : found.bodies) {
		body_id(file, body);
		body_trees(file, body);
	}
	file.word(uint32_t(found.directives.size()));
	for (const Directive &directive : found.directives) {
		decl_id(file, directive.owner);
		file.word(directive.before);
		file.tree(piece(found.all[directive.owner]), directive.node);
	}
	add(FILE_INPUT, file.bytes());
	if (!p_items) {
		return;
	}

	// Front.Item, by position.
	enum Item : uint32_t { Base = 1,
		Params,
		Cls,
		Iface,
		Type,
		Const,
		Legal,
		BodyItem,
		Required };
	// One call each, and all of them in one for the form of a cycle.
	CallInput cycle(p_file.has_errors());
	uint32_t count = 0;
	const auto write_items = [&](auto p_begin) {
		for (uint32_t i = 0; i < found.all.size(); i++) {
			const Piece declaration = piece(found.all[i]);
			const auto item = [&](Item p_item, auto p_write) {
				p_begin([&](CallInput &r_input) {
					r_input.word(p_item);
					decl_id(r_input, i);
					p_write(r_input);
				});
			};
			item(Item::Base, [&](CallInput &r_input) { r_input.extends(declaration); });
			item(Item::Params, [&](CallInput &r_input) { r_input.type_params(declaration); });
			item(Item::Cls, [&](CallInput &r_input) { r_input.interfaces(declaration); });
			item(Item::Iface, [&](CallInput &r_input) { r_input.interfaces(declaration); });
			item(Item::Legal, [&](CallInput &r_input) { r_input.head(declaration); });
			item(Item::Required, [](CallInput &) {});
			const NodeKind kind = tree.kind(declaration.root);
			if (kind == NodeKind::ConstDecl || kind == NodeKind::EnumValue) {
				item(Item::Const, [&](CallInput &r_input) {
					const NodeIndex value = tree.slot(declaration.root, kind == NodeKind::ConstDecl ? slot::Var::Initializer : slot::EnumValue::Value);
					r_input.word(value != NO_NODE);
					if (value != NO_NODE) {
						r_input.tree(piece(value), value);
					}
				});
			}
			// Front.Part: the value of a variable, each parameter and the result of a
			// function.
			if (kind == NodeKind::VarDecl || kind == NodeKind::ConstDecl) {
				item(Item::Type, [&](CallInput &r_input) {
					r_input.word(0);
					r_input.typing(declaration);
				});
			} else if (kind == NodeKind::FuncDecl) {
				uint32_t index = 0;
				for (const NodeIndex param : tree.children(tree.slot(declaration.root, slot::Func::Params))) {
					if (tree.kind(param) == NodeKind::Param) {
						item(Item::Type, [&](CallInput &r_input) {
							r_input.word(1);
							r_input.word(index++);
							r_input.typing(declaration, param);
						});
					}
				}
				item(Item::Type, [&](CallInput &r_input) {
					r_input.word(2);
					r_input.typing(declaration);
				});
			}
		}
		for (const Body &body : found.bodies) {
			p_begin([&](CallInput &r_input) {
				r_input.word(Item::BodyItem);
				body_id(r_input, body);
				body_trees(r_input, body);
			});
		}
	};
	write_items([&](auto p_write) {
		CallInput input(p_file.has_errors());
		p_write(input);
		add(ITEM, input.bytes());
		count++;
	});
	cycle.word(count);
	write_items([&](auto p_write) { p_write(cycle); });
	add(ITEM + 1, cycle.bytes());

	// Front.ProbeInput, at the root and at the last node of each piece.
	const auto probe = [&](NodeIndex p_root, auto p_write) {
		for (const uint32_t node : { 0u, tree.subtree_size(p_root) - 1 }) {
			CallInput input(p_file.has_errors());
			p_write(input);
			input.word(node);
			add(PROBE, input.bytes());
		}
	};
	for (uint32_t i = 0; i < found.all.size(); i++) {
		probe(found.all[i], [&](CallInput &r_input) {
			r_input.word(0); // Out.Piece.decl
			decl_id(r_input, i);
			r_input.head(piece(found.all[i]));
		});
	}
	for (const Body &body : found.bodies) {
		probe(body.root, [&](CallInput &r_input) {
			r_input.word(1); // Out.Piece.body
			body_id(r_input, body);
			body_trees(r_input, body);
		});
	}
}

} // namespace petrichor::tests
