#include "compiler/outline/outline.h"

#include <algorithm>
#include <map>
#include <tuple>

namespace petrichor::compiler::outline {

namespace {

using base::BodyRole;
using base::DeclKind;
using base::FingerprintBuilder;
using base::NameId;
using syntax::NO_NODE;
using syntax::NO_TOKEN;
using syntax::NodeIndex;
using syntax::NodeKind;
using syntax::TokenIndex;
using syntax::TokenKind;
namespace attr = syntax::attr;
namespace slot = syntax::slot;

bool is_group_annotation(std::string_view p_name) {
	return p_name == "export_category" || p_name == "export_group" || p_name == "export_subgroup";
}

// These stand for a reach of code, which S11 finds in the tree; they belong to
// no declaration.
bool is_warning_annotation(std::string_view p_name) {
	return p_name == "warning_ignore" || p_name == "warning_ignore_start" || p_name == "warning_ignore_restore";
}

// The tokens whose text a fingerprint takes besides their kind. The kind of a
// keyword or a punctuation is its text (`&&` and `and` alike).
bool has_text(TokenKind p_kind) {
	return p_kind == TokenKind::Identifier || p_kind == TokenKind::Int || p_kind == TokenKind::Float || p_kind == TokenKind::String || p_kind == TokenKind::StringName || p_kind == TokenKind::NodePath;
}

size_t string_heap_bytes(const std::string &p_text) {
	const char *data = p_text.data();
	const char *self = reinterpret_cast<const char *>(&p_text);
	return data >= self && data < self + sizeof(std::string) ? 0 : p_text.capacity() + 1;
}

template <typename T>
size_t vector_heap_bytes(const std::vector<T> &p_vector) {
	return p_vector.capacity() * sizeof(T);
}

// The `##` comments of a file by line, and the rules of the old DocComments
// (navigation.cpp:333-401) that say which declaration each documents.
class DocLines {
public:
	explicit DocLines(const syntax::ParsedFile &p_file) :
			file_(p_file) {
		const syntax::TokenArray &tokens = p_file.tokens;
		const std::string_view text = p_file.text().text();
		for (TokenIndex token = 0; token < tokens.size(); token++) {
			if (tokens.kind(token) != TokenKind::DocComment) {
				continue;
			}
			const uint32_t offset = tokens.offset(token);
			const uint32_t line = p_file.lines.line_of(offset);
			bool alone = true;
			for (uint32_t at = p_file.lines.line_start(line); at < offset && alone; at++) {
				alone = text[at] == ' ' || text[at] == '\t';
			}
			lines_.push_back({ line, token, alone });
		}
	}

	// Of the declaration from token `p_first`, its annotations included, whose
	// name is token `p_name`: the comment after code on the name's line, which
	// documents nothing when `p_inline` is false, else the block of lines
	// directly above.
	DocComment of(TokenIndex p_first, TokenIndex p_name, bool p_inline) const {
		DocComment doc;
		if (p_name != NO_TOKEN) {
			if (const Line *on_line = on(line_of(p_name))) {
				if (p_inline) {
					doc.first = doc.last = on_line->token;
				}
				return doc;
			}
		}
		if (p_first == NO_TOKEN) {
			return doc;
		}
		const uint32_t first = line_of(p_first);
		uint32_t top = first;
		while (top > 0 && alone(top - 1)) {
			top--;
		}
		if (top < first) {
			doc.first = on(top)->token;
			doc.last = on(first - 1)->token;
		}
		return doc;
	}

	// Of the file's class, whose first member, its annotations included, is
	// token `p_member`: the first block above it, if not directly above it.
	DocComment of_file(TokenIndex p_member) const {
		const uint32_t member = p_member == NO_TOKEN ? UINT32_MAX : line_of(p_member);
		for (const Line &line : lines_) {
			if (line.line >= member) {
				break;
			}
			if (!line.alone) {
				continue;
			}
			uint32_t last = line.line;
			while (alone(last + 1)) {
				last++;
			}
			if (last + 1 == member) {
				return DocComment();
			}
			return { line.token, on(last)->token };
		}
		return DocComment();
	}

	uint32_t line_of(TokenIndex p_token) const { return file_.lines.line_of(file_.tokens.offset(p_token)); }

private:
	struct Line {
		uint32_t line;
		TokenIndex token;
		bool alone; // without code before it
	};

	const Line *on(uint32_t p_line) const {
		const auto found = std::lower_bound(lines_.begin(), lines_.end(), p_line, [](const Line &p_entry, uint32_t p_at) { return p_entry.line < p_at; });
		return found != lines_.end() && found->line == p_line ? &*found : nullptr;
	}

	bool alone(uint32_t p_line) const {
		const Line *line = on(p_line);
		return line && line->alone;
	}

	const syntax::ParsedFile &file_;
	std::vector<Line> lines_; // by line
};

NodeIndex type_params_of(const syntax::SyntaxTree &p_tree, NodeIndex p_node) {
	switch (p_tree.kind(p_node)) {
		case NodeKind::File: {
			for (const NodeIndex child : p_tree.children(p_node)) {
				if (p_tree.kind(child) == NodeKind::ClassNameClause) {
					return p_tree.slot(child, slot::ClassName::TypeParams);
				}
			}
			return NO_NODE;
		}
		case NodeKind::ClassDecl:
			return p_tree.slot(p_node, slot::Class::TypeParams);
		case NodeKind::FuncDecl:
			return p_tree.slot(p_node, slot::Func::TypeParams);
		case NodeKind::EnumDecl:
			return p_tree.slot(p_node, slot::Enum::TypeParams);
		case NodeKind::StructDecl:
			return p_tree.slot(p_node, slot::Struct::TypeParams);
		case NodeKind::InterfaceDecl:
			return p_tree.slot(p_node, slot::Interface::TypeParams);
		default:
			return NO_NODE;
	}
}

class Builder {
public:
	Builder(const syntax::ParsedFile &p_file, base::ProjectTables &p_tables, Outline &r_outline) :
			file_(p_file), tokens_(p_file.tokens), tree_(p_file.tree), tables_(p_tables), out_(r_outline), docs_(p_file) {}

	void build() {
		out_.file = file_.file;
		out_.text = file_.text().fingerprint();
		syntax_before_.resize(size_t(tokens_.size()) + 1);
		uint32_t count = 0;
		for (TokenIndex token = 0; token < tokens_.size(); token++) {
			syntax_before_[token] = count;
			count += syntax::is_trivia(tokens_.kind(token)) ? 0 : 1;
		}
		syntax_before_[tokens_.size()] = count;

		Decl file_class;
		file_class.id = { file_.file, tables_.decl_paths.root() };
		file_class.node = tree_.root();
		file_class.type_params = type_params_of(tree_, tree_.root());
		out_.decls.push_back(file_class);
		positions_.push_back(NONE);
		open(0, tree_.root(), tree_.root(), Context::Class);
		while (!stack_.empty()) {
			Frame &frame = stack_.back();
			if (frame.next >= frame.end) {
				out_.decls[frame.decl].end = uint32_t(out_.decls.size());
				stack_.pop_back();
				continue;
			}
			const NodeIndex item = frame.next;
			frame.next += tree_.subtree_size(item);
			member(item);
		}
		out_.decls[0].doc = add_doc(docs_.of_file(file_first_member_));
		collect_assigned();
		fingerprint_shapes();
	}

private:
	enum class Context : uint8_t {
		Class,
		Struct,
		Interface,
	};

	// A class, struct or interface whose items are being read.
	struct Frame {
		uint32_t decl = NONE;
		Context context = Context::Class;
		NodeIndex next = 0; // the next item
		NodeIndex end = 0; // past the last item
		uint32_t fields = 0; // a struct's fields so far
		uint32_t group = 0; // its export groups not yet placed, into Outline::groups
		uint32_t groups_end = 0;
		// Where a run of @warning_ignore right before the next item starts,
		// which the old parser took into the member's range (parser.cpp:1985-1988).
		TokenIndex warning_first = NO_TOKEN;
	};

	NameId name_at(TokenIndex p_token) {
		return p_token == NO_TOKEN ? NameId() : tables_.names.intern(tokens_.text(p_token));
	}

	std::string_view annotation_name(NodeIndex p_annotation) const {
		const TokenIndex name = syntax::name_token(tree_, tokens_, p_annotation);
		return name == NO_TOKEN ? std::string_view() : tokens_.text(name);
	}

	uint32_t add_doc(const DocComment &p_doc) {
		if (p_doc.first == NO_TOKEN) {
			return NONE;
		}
		out_.docs.push_back(p_doc);
		return uint32_t(out_.docs.size() - 1);
	}

	uint32_t add_decl(DeclKind p_kind, uint32_t p_parent, NodeIndex p_node, TokenIndex p_name) {
		const uint32_t index = uint32_t(out_.decls.size());
		Decl decl;
		decl.kind = p_kind;
		decl.name = name_at(p_name);
		decl.parent = p_parent;
		decl.end = index + 1;
		decl.node = p_node;
		decl.name_token = p_name;
		decl.type_params = type_params_of(tree_, p_node);
		decl.first_annotation = uint32_t(out_.annotations.size());
		decl.first_param = uint32_t(out_.params.size());
		decl.first_body = uint32_t(out_.bodies.size());
		decl.first_base = uint32_t(out_.interface_bases.size());
		uint32_t &ordinal = ordinals_[{ p_parent, decl.name.index(), uint8_t(p_kind) }];
		decl.id = { file_.file, tables_.decl_paths.intern({ out_.decls[p_parent].id.path, decl.name, p_kind, ordinal++ }) };
		out_.decls.push_back(decl);
		positions_.push_back(NONE);
		return index;
	}

	// Of the declaration's syntax tokens, the shape of the subtree over them
	// besides: each node's kind, slots, attributes, size and range counted in
	// syntax tokens from the root's first. No offsets and no trivia, so that
	// whitespace and comments change nothing, while equal fingerprints mean
	// equal subtrees node for node.
	void add_subtree(FingerprintBuilder &r_builder, NodeIndex p_root) const {
		const uint32_t size = tree_.subtree_size(p_root);
		const uint32_t base = syntax_before_[tree_.begin_token(p_root)];
		r_builder.add_u32(size);
		for (NodeIndex node = p_root; node < p_root + size; node++) {
			r_builder.add_u8(uint8_t(tree_.kind(node)));
			r_builder.add_u8(tree_.slot_mask(node));
			r_builder.add_u8(tree_.attrs(node));
			r_builder.add_u32(tree_.subtree_size(node));
			r_builder.add_u32(syntax_before_[tree_.begin_token(node)] - base);
			r_builder.add_u32(syntax_before_[tree_.end_token(node)] - base);
		}
		for (TokenIndex token = tree_.begin_token(p_root); token < tree_.end_token(p_root); token++) {
			const TokenKind kind = tokens_.kind(token);
			if (syntax::is_trivia(kind)) {
				continue;
			}
			r_builder.add_u8(uint8_t(kind));
			if (has_text(kind)) {
				r_builder.add_string(tokens_.text(token));
			}
		}
	}

	void add_type(FingerprintBuilder &r_builder, TypeSyntax p_type) const {
		r_builder.add_u8(p_type.node != NO_NODE);
		if (p_type.node != NO_NODE) {
			add_subtree(r_builder, p_type.node);
		}
	}

	void add_name(FingerprintBuilder &r_builder, NameId p_name) const {
		r_builder.add_u8(p_name.is_valid());
		if (p_name.is_valid()) {
			r_builder.add_string(tables_.names.text(p_name));
		}
	}

	uint32_t add_body(uint32_t p_decl, BodyRole p_role, uint32_t p_index, NodeIndex p_root) {
		BodyRef body;
		body.id = { out_.decls[p_decl].id, p_role, p_index };
		body.root = p_root;
		// The level of spec §2.7 a body starts at follows from its role and the
		// kinds of the declarations around it, which therefore go in.
		FingerprintBuilder builder;
		builder.add_u8(uint8_t(p_role));
		uint32_t depth = 0;
		for (uint32_t decl = p_decl; decl != NONE; decl = out_.decls[decl].parent) {
			depth++;
		}
		builder.add_u32(depth);
		for (uint32_t decl = p_decl; decl != NONE; decl = out_.decls[decl].parent) {
			builder.add_u8(uint8_t(out_.decls[decl].kind));
		}
		add_subtree(builder, p_root);
		body.fingerprint = builder.finish();
		out_.bodies.push_back(body);
		out_.decls[p_decl].body_count++;
		return uint32_t(out_.bodies.size() - 1);
	}

	void add_annotations(uint32_t p_decl, NodeIndex p_list) {
		if (p_list == NO_NODE) {
			return;
		}
		for (const NodeIndex node : tree_.children(p_list)) {
			if (tree_.kind(node) != NodeKind::Annotation) {
				continue;
			}
			Annotation annotation;
			annotation.name = name_at(syntax::name_token(tree_, tokens_, node));
			annotation.node = node;
			if (tree_.child_count(node) > 0) {
				annotation.args_body = add_body(p_decl, BodyRole::AnnotationArgs, out_.decls[p_decl].annotation_count, node);
			}
			out_.annotations.push_back(annotation);
			out_.decls[p_decl].annotation_count++;
		}
	}

	void add_params(uint32_t p_decl, NodeIndex p_list) {
		if (p_list == NO_NODE) {
			return;
		}
		// A setter's Params slot may hold its one Param rather than a List.
		if (tree_.kind(p_list) == NodeKind::Param) {
			add_param(p_decl, p_list);
			return;
		}
		for (const NodeIndex node : tree_.children(p_list)) {
			// A signal's are Field nodes.
			if (tree_.kind(node) == NodeKind::Param || tree_.kind(node) == NodeKind::Field) {
				add_param(p_decl, node);
			}
		}
	}

	void add_param(uint32_t p_decl, NodeIndex p_node) {
		Param param;
		param.name = name_at(syntax::name_token(tree_, tokens_, p_node));
		param.node = p_node;
		static_assert(uint8_t(slot::Param::Type) == uint8_t(slot::Field::Type));
		param.type.node = tree_.slot(p_node, slot::Param::Type);
		param.inferred = (tree_.attrs(p_node) & attr::INFERRED) != 0;
		param.rest = (tree_.attrs(p_node) & attr::REST) != 0;
		param.elided = (tree_.attrs(p_node) & attr::ELIDED) != 0;
		const NodeIndex value = tree_.slot(p_node, slot::Param::Default);
		if (value != NO_NODE && !param.elided) {
			param.default_body = add_body(p_decl, BodyRole::ParamDefault, out_.decls[p_decl].param_count, value);
		}
		out_.params.push_back(param);
		out_.decls[p_decl].param_count++;
	}

	uint16_t written_flags(NodeIndex p_node, uint8_t p_attrs) const {
		const uint8_t attrs = tree_.attrs(p_node) & p_attrs;
		return uint16_t(((attrs & attr::PUB) ? PUB : 0) | ((attrs & attr::STATIC) ? STATIC : 0) | ((attrs & attr::ASYNC) ? ASYNC : 0) | ((attrs & attr::INFERRED) ? INFERRED : 0));
	}

	// The literal of an initializer that is exactly `preload("literal")`.
	std::string preload_literal(NodeIndex p_value) const {
		if (tree_.kind(p_value) != NodeKind::PostfixChain || tree_.child_count(p_value) != 2) {
			return std::string();
		}
		const NodeIndex callee = p_value + 1;
		const NodeIndex call = callee + tree_.subtree_size(callee);
		if (tree_.kind(callee) != NodeKind::Name || !tokens_.is_word(syntax::lead_token(tree_, tokens_, callee), "preload") || tree_.kind(call) != NodeKind::CallLink || tree_.child_count(call) != 1) {
			return std::string();
		}
		const NodeIndex literal = call + 1;
		const TokenIndex token = syntax::lead_token(tree_, tokens_, literal);
		if (tree_.kind(literal) != NodeKind::Literal || token == NO_TOKEN || tokens_.kind(token) != TokenKind::String) {
			return std::string();
		}
		return syntax::string_value(tokens_, token);
	}

	// The list of a declaration's members, where what the parser skipped stands too.
	void mark_skipped(uint32_t p_decl, NodeIndex p_list) {
		bool skipped = tree_.kind(p_list) == NodeKind::Missing || tree_.kind(p_list) == NodeKind::TooDeep;
		for (const NodeIndex item : tree_.children(p_list)) {
			skipped = skipped || tree_.kind(item) == NodeKind::Error || tree_.kind(item) == NodeKind::TooDeep;
		}
		if (skipped) {
			out_.decls[p_decl].flags |= SKIPPED;
		}
	}

	void open(uint32_t p_decl, NodeIndex p_node, NodeIndex p_list, Context p_context) {
		Frame frame;
		frame.decl = p_decl;
		frame.context = p_context;
		if (p_list != NO_NODE) {
			frame.next = p_list + 1;
			frame.end = p_list + tree_.subtree_size(p_list);
			mark_skipped(p_decl, p_list);
		}
		if (p_context == Context::Class) {
			class_header(p_decl, p_node, p_list, frame);
		}
		stack_.push_back(frame);
	}

	// The header of a class: what its ClassDecl holds and the header items
	// among its members (all of them for the file's class). The class's own
	// annotations are those of its Annotations slot and those standing alone
	// among its items, besides export groups and @warning_ignore*; the export
	// groups' arguments are bodies of the class too, numbered after its own
	// annotations.
	void class_header(uint32_t p_decl, NodeIndex p_node, NodeIndex p_list, Frame &r_frame) {
		ClassHeader header;
		header.decl = p_decl;
		NodeIndex extends = NO_NODE;
		NodeIndex implements = NO_NODE;
		bool named = false;
		std::vector<NodeIndex> own;
		std::vector<NodeIndex> groups;
		if (tree_.kind(p_node) == NodeKind::ClassDecl) {
			if (const NodeIndex list = tree_.slot(p_node, slot::Class::Annotations); list != NO_NODE) {
				for (const NodeIndex node : tree_.children(list)) {
					if (tree_.kind(node) == NodeKind::Annotation) {
						own.push_back(node);
					}
				}
			}
			extends = tree_.slot(p_node, slot::Class::Extends);
			implements = tree_.slot(p_node, slot::Class::Implements);
		}
		if (p_list != NO_NODE) {
			for (const NodeIndex item : tree_.children(p_list)) {
				switch (tree_.kind(item)) {
					case NodeKind::ClassNameClause:
						if (p_decl == 0 && !named) {
							named = true;
							header.class_name_token = syntax::name_token(tree_, tokens_, item);
							header.class_name = name_at(header.class_name_token);
						}
						break;
					case NodeKind::ExtendsClause:
						extends = extends == NO_NODE ? item : extends;
						break;
					case NodeKind::ImplementsClause:
						implements = implements == NO_NODE ? item : implements;
						break;
					case NodeKind::Annotation: {
						const std::string_view name = annotation_name(item);
						if (is_group_annotation(name)) {
							groups.push_back(item);
							if (p_decl == 0) {
								file_first_member_ = std::min(file_first_member_, tree_.begin_token(item));
							}
						} else if (!is_warning_annotation(name)) {
							own.push_back(item);
						}
						break;
					}
					default:
						break;
				}
			}
		}

		const uint32_t first_annotation = uint32_t(out_.annotations.size());
		for (const NodeIndex node : own) {
			Annotation annotation;
			annotation.name = name_at(syntax::name_token(tree_, tokens_, node));
			annotation.node = node;
			out_.annotations.push_back(annotation);
		}
		out_.decls[p_decl].annotation_count = uint32_t(own.size());
		r_frame.group = uint32_t(out_.groups.size());
		for (const NodeIndex node : groups) {
			Annotation annotation;
			annotation.name = name_at(syntax::name_token(tree_, tokens_, node));
			annotation.node = node;
			out_.annotations.push_back(annotation);
			ExportGroup group;
			group.annotation = uint32_t(out_.annotations.size() - 1);
			out_.groups.push_back(group);
		}
		r_frame.groups_end = uint32_t(out_.groups.size());
		// The bodies in source order: annotations `own` then `groups` are
		// numbered in order, and annotation i is first_annotation + i.
		for (size_t taken_own = 0, taken_groups = 0; taken_own < own.size() || taken_groups < groups.size();) {
			const bool from_own = taken_groups == groups.size() || (taken_own < own.size() && own[taken_own] < groups[taken_groups]);
			const uint32_t index = uint32_t(from_own ? taken_own++ : own.size() + taken_groups++);
			const NodeIndex node = out_.annotations[first_annotation + index].node;
			if (tree_.child_count(node) > 0) {
				out_.annotations[first_annotation + index].args_body = add_body(p_decl, BodyRole::AnnotationArgs, index, node);
			}
		}

		for (const NodeIndex node : own) {
			const std::string_view name = annotation_name(node);
			header.is_tool = header.is_tool || name == "tool";
			header.is_abstract = header.is_abstract || name == "abstract";
			if (name == "icon" && header.icon_path.empty() && tree_.child_count(node) > 0) {
				const NodeIndex literal = node + 1;
				const TokenIndex token = syntax::lead_token(tree_, tokens_, literal);
				if (tree_.kind(literal) == NodeKind::Literal && token != NO_TOKEN && tokens_.kind(token) == TokenKind::String) {
					header.icon_path = syntax::string_value(tokens_, token);
				}
			}
		}
		if (extends != NO_NODE) {
			header.base.node = extends;
			const NodeIndex target = tree_.slot(extends, slot::Extends::Target);
			const TokenIndex lead = target == NO_NODE ? NO_TOKEN : syntax::lead_token(tree_, tokens_, target);
			if (target != NO_NODE && tree_.kind(target) == NodeKind::TypeName) {
				header.base.kind = BaseSyntax::Kind::Names;
				for (const TokenIndex part : syntax::dotted_name(tree_, target)) {
					header.base.names.push_back(name_at(part));
				}
			} else if (target != NO_NODE && tree_.kind(target) == NodeKind::Literal && lead != NO_TOKEN && tokens_.kind(lead) == TokenKind::String) {
				header.base.kind = BaseSyntax::Kind::Path;
				header.base.path = syntax::string_value(tokens_, lead);
			}
		}
		if (implements != NO_NODE) {
			for (const NodeIndex node : tree_.children(implements)) {
				if (tree_.kind(node) == NodeKind::TypeName) {
					header.implements.push_back({ node });
				}
			}
		}
		out_.decls[p_decl].class_header = uint32_t(out_.classes.size());
		out_.classes.push_back(std::move(header));
	}

	void place_groups(size_t p_frame, NodeIndex p_item, uint32_t p_decl) {
		Frame &frame = stack_[p_frame];
		while (frame.group < frame.groups_end && out_.annotations[out_.groups[frame.group].annotation].node < p_item) {
			out_.groups[frame.group++].before_decl = p_decl;
		}
	}

	void member(NodeIndex p_item) {
		const size_t frame_index = stack_.size() - 1;
		Frame &frame = stack_[frame_index];
		const NodeKind kind = tree_.kind(p_item);
		if (kind == NodeKind::Annotation && annotation_name(p_item) == "warning_ignore") {
			frame.warning_first = frame.warning_first == NO_TOKEN ? tree_.begin_token(p_item) : frame.warning_first;
			return;
		}
		const TokenIndex first = frame.warning_first != NO_TOKEN ? frame.warning_first : tree_.begin_token(p_item);
		frame.warning_first = NO_TOKEN;
		const uint32_t parent = frame.decl;
		const Context context = frame.context;
		switch (kind) {
			case NodeKind::ClassDecl:
			case NodeKind::VarDecl:
			case NodeKind::ConstDecl:
			case NodeKind::FuncDecl:
			case NodeKind::SignalDecl:
			case NodeKind::EnumDecl:
			case NodeKind::StructDecl:
			case NodeKind::InterfaceDecl:
				break;
			default:
				return;
		}
		if (parent == 0) {
			file_first_member_ = std::min(file_first_member_, first);
		}
		const TokenIndex name = kind == NodeKind::EnumDecl ? NO_TOKEN : syntax::name_token(tree_, tokens_, p_item);
		uint32_t decl = NONE;
		switch (kind) {
			case NodeKind::VarDecl: {
				const bool field = context == Context::Struct;
				decl = add_decl(field ? DeclKind::Field : DeclKind::Var, parent, p_item, name);
				if (field) {
					positions_[decl] = stack_[frame_index].fields++;
				}
				variable(decl, field);
				break;
			}
			case NodeKind::ConstDecl: {
				decl = add_decl(DeclKind::Const, parent, p_item, name);
				out_.decls[decl].flags = written_flags(p_item, attr::PUB | attr::STATIC | attr::INFERRED);
				add_annotations(decl, tree_.slot(p_item, slot::Var::Annotations));
				out_.decls[decl].type.node = tree_.slot(p_item, slot::Var::Type);
				if (const NodeIndex value = tree_.slot(p_item, slot::Var::Initializer); value != NO_NODE) {
					add_body(decl, BodyRole::Initializer, 0, value);
					out_.decls[decl].preload_path = preload_literal(value);
				}
				break;
			}
			case NodeKind::FuncDecl: {
				decl = add_decl(DeclKind::Func, parent, p_item, name);
				const NodeIndex body = tree_.slot(p_item, slot::Func::Body);
				out_.decls[decl].flags = uint16_t(written_flags(p_item, attr::PUB | attr::STATIC | attr::ASYNC) | (body == NO_NODE ? BODYLESS : 0));
				add_annotations(decl, tree_.slot(p_item, slot::Func::Annotations));
				add_params(decl, tree_.slot(p_item, slot::Func::Params));
				out_.decls[decl].type.node = tree_.slot(p_item, slot::Func::Return);
				if (body != NO_NODE) {
					add_body(decl, BodyRole::FuncBody, 0, body);
				}
				break;
			}
			case NodeKind::SignalDecl:
				decl = add_decl(DeclKind::Signal, parent, p_item, name);
				out_.decls[decl].flags = written_flags(p_item, attr::PUB);
				add_annotations(decl, tree_.slot(p_item, slot::Signal::Annotations));
				add_params(decl, tree_.slot(p_item, slot::Signal::Params));
				break;
			case NodeKind::EnumDecl:
				decl = enumeration(p_item, parent, first);
				break;
			case NodeKind::ClassDecl:
				decl = add_decl(DeclKind::InnerClass, parent, p_item, name);
				out_.decls[decl].flags = written_flags(p_item, attr::PUB);
				break;
			case NodeKind::StructDecl:
				decl = add_decl(DeclKind::Struct, parent, p_item, name);
				out_.decls[decl].flags = written_flags(p_item, attr::PUB);
				add_annotations(decl, tree_.slot(p_item, slot::Struct::Annotations));
				break;
			case NodeKind::InterfaceDecl:
				decl = add_decl(DeclKind::Interface, parent, p_item, name);
				out_.decls[decl].flags = written_flags(p_item, attr::PUB);
				add_annotations(decl, tree_.slot(p_item, slot::Interface::Annotations));
				if (const NodeIndex list = tree_.slot(p_item, slot::Interface::Extends); list != NO_NODE) {
					for (const NodeIndex node : tree_.children(list)) {
						if (tree_.kind(node) == NodeKind::TypeName) {
							out_.interface_bases.push_back({ node });
							out_.decls[decl].base_count++;
						}
					}
				}
				break;
			default:
				break;
		}
		if (decl == NONE) {
			return;
		}
		if (kind != NodeKind::EnumDecl && name == NO_TOKEN) {
			out_.decls[parent].flags |= SKIPPED;
		}
		place_groups(frame_index, p_item, decl);
		if (kind != NodeKind::EnumDecl) {
			out_.decls[decl].doc = add_doc(docs_.of(first, name, true));
		}
		// Last, as it makes the frame that reads the declaration's members.
		if (kind == NodeKind::ClassDecl) {
			open(decl, p_item, tree_.slot(p_item, slot::Class::Body), Context::Class);
		} else if (kind == NodeKind::StructDecl) {
			open(decl, p_item, tree_.slot(p_item, slot::Struct::Body), Context::Struct);
		} else if (kind == NodeKind::InterfaceDecl) {
			open(decl, p_item, tree_.slot(p_item, slot::Interface::Body), Context::Interface);
		}
	}

	void variable(uint32_t p_decl, bool p_field) {
		const NodeIndex node = out_.decls[p_decl].node;
		out_.decls[p_decl].flags = written_flags(node, attr::PUB | attr::STATIC | attr::INFERRED);
		add_annotations(p_decl, tree_.slot(node, slot::Var::Annotations));
		out_.decls[p_decl].type.node = tree_.slot(node, slot::Var::Type);
		if (const NodeIndex value = tree_.slot(node, slot::Var::Initializer); value != NO_NODE) {
			add_body(p_decl, p_field ? BodyRole::FieldDefault : BodyRole::Initializer, 0, value);
			if (!p_field) {
				out_.decls[p_decl].preload_path = preload_literal(value);
			}
		}
		const NodeIndex accessors = tree_.slot(node, slot::Var::Accessors);
		if (accessors == NO_NODE) {
			return;
		}
		uint32_t setters = 0;
		uint32_t getters = 0;
		for (const NodeIndex accessor : tree_.children(accessors)) {
			switch (tree_.kind(accessor)) {
				case NodeKind::SetterDecl:
					add_params(p_decl, tree_.slot(accessor, slot::Setter::Params));
					if (const NodeIndex body = tree_.slot(accessor, slot::Setter::Body); body != NO_NODE) {
						add_body(p_decl, BodyRole::Setter, setters++, body);
					}
					break;
				case NodeKind::GetterDecl:
					if (const NodeIndex body = tree_.slot(accessor, slot::Getter::Body); body != NO_NODE) {
						add_body(p_decl, BodyRole::Getter, getters++, body);
					}
					break;
				case NodeKind::NamedAccessor: {
					NameId &function = (tree_.attrs(accessor) & attr::SETTER) ? out_.decls[p_decl].setter_function : out_.decls[p_decl].getter_function;
					if (!function.is_valid()) {
						function = name_at(syntax::name_token(tree_, tokens_, accessor));
					}
					break;
				}
				default:
					break;
			}
		}
	}

	// An enum and its values.
	uint32_t enumeration(NodeIndex p_node, uint32_t p_parent, TokenIndex p_first) {
		const TokenIndex name = syntax::name_token(tree_, tokens_, p_node);
		const uint32_t owner = add_decl(DeclKind::Enum, p_parent, p_node, name);
		out_.decls[owner].flags = written_flags(p_node, attr::PUB);
		add_annotations(owner, tree_.slot(p_node, slot::Enum::Annotations));
		if (name != NO_TOKEN) {
			out_.decls[owner].doc = add_doc(docs_.of(p_first, name, true));
		}
		std::vector<NodeIndex> values;
		if (const NodeIndex list = tree_.slot(p_node, slot::Enum::Values); list != NO_NODE) {
			mark_skipped(owner, list);
			for (const NodeIndex value : tree_.children(list)) {
				if (tree_.kind(value) == NodeKind::EnumValue) {
					values.push_back(value);
				}
			}
		}
		bool payloads = false;
		for (size_t i = 0; i < values.size(); i++) {
			const NodeIndex node = values[i];
			const TokenIndex value_name = syntax::name_token(tree_, tokens_, node);
			const uint32_t value = add_decl(DeclKind::EnumValue, owner, node, value_name);
			positions_[value] = uint32_t(i);
			// A comment after a line's values is the last one's (navigation.cpp:1244-1247).
			if (value_name != NO_TOKEN) {
				const TokenIndex next = i + 1 < values.size() ? syntax::name_token(tree_, tokens_, values[i + 1]) : NO_TOKEN;
				const bool last = next == NO_TOKEN || docs_.line_of(next) > docs_.line_of(value_name);
				out_.decls[value].doc = add_doc(docs_.of(value_name, value_name, last));
			}
			if (const NodeIndex list = tree_.slot(node, slot::EnumValue::Payload); list != NO_NODE) {
				payloads = true;
				mark_skipped(value, list);
				uint32_t position = 0;
				for (const NodeIndex field : tree_.children(list)) {
					if (tree_.kind(field) != NodeKind::Field) {
						continue;
					}
					const uint32_t decl = add_decl(DeclKind::Field, value, field, syntax::name_token(tree_, tokens_, field));
					positions_[decl] = position++;
					out_.decls[decl].type.node = tree_.slot(field, slot::Field::Type);
				}
			}
			if (const NodeIndex expr = tree_.slot(node, slot::EnumValue::Value); expr != NO_NODE) {
				add_body(value, BodyRole::EnumValueExpr, 0, expr);
			}
			out_.decls[value].end = uint32_t(out_.decls.size());
		}
		out_.decls[owner].flags |= payloads ? PAYLOADS : 0;
		out_.decls[owner].end = uint32_t(out_.decls.size());
		return owner;
	}

	// Every assignment's target anywhere in the file (outline.h AssignedName).
	void collect_assigned() {
		std::map<NameId, uint8_t> forms;
		const auto record = [&](NameId p_name, uint8_t p_forms) {
			if (p_name.is_valid()) {
				forms[p_name] |= p_forms;
			}
		};
		const auto identifier = [&](NodeIndex p_node) {
			const TokenIndex token = syntax::lead_token(tree_, tokens_, p_node);
			return tree_.kind(p_node) == NodeKind::Name && token != NO_TOKEN && tokens_.kind(token) == TokenKind::Identifier ? name_at(token) : NameId();
		};
		const auto member_name = [&](NodeIndex p_link) { return name_at(syntax::name_token(tree_, tokens_, p_link)); };
		std::vector<NodeIndex> chain;
		for (NodeIndex node = 0; node < tree_.size(); node++) {
			if (tree_.kind(node) != NodeKind::AssignStmt) {
				continue;
			}
			const NodeIndex target = tree_.slot(node, slot::Assign::Target);
			const TokenIndex op = syntax::assign_operator_token(tree_, tokens_, node);
			const uint8_t compound = op != NO_TOKEN && tokens_.kind(op) != TokenKind::Equal ? AssignedName::COMPOUND : 0;
			if (target == NO_NODE) {
				continue;
			}
			if (tree_.kind(target) == NodeKind::Name) {
				record(identifier(target), uint8_t(AssignedName::BARE | compound));
				continue;
			}
			if (tree_.kind(target) != NodeKind::PostfixChain) {
				continue;
			}
			chain.clear();
			for (const NodeIndex child : tree_.children(target)) {
				if (tree_.kind(child) != NodeKind::Error) {
					chain.push_back(child);
				}
			}
			if (chain.size() < 2) {
				continue;
			}
			// The part the target names: its last member, or what the
			// subscripts at its end follow; none when it ends in a call.
			size_t at = chain.size() - 1;
			uint8_t form = 0;
			if (tree_.kind(chain[at]) == NodeKind::SubscriptLink) {
				form = AssignedName::SUBSCRIPT;
				while (at > 0 && tree_.kind(chain[at]) == NodeKind::SubscriptLink) {
					at--;
				}
			} else if (tree_.kind(chain[at]) == NodeKind::MemberLink) {
				form = AssignedName::MEMBER;
			}
			NameId name;
			if (form != 0 && at == 0) {
				name = identifier(chain[0]);
			} else if (form != 0 && tree_.kind(chain[at]) == NodeKind::MemberLink) {
				name = member_name(chain[at]);
			}
			record(name, uint8_t(form | compound));
			// What the assignment writes back (spec §3.6; outline.h WRITE_BACK):
			// the root, the base name or after `self` the first member, when only
			// members and subscripts lead from it to the target; and every member
			// after it and before the last link that is not called.
			size_t root = 0;
			NameId root_name;
			if (tree_.kind(chain[0]) == NodeKind::Name) {
				root_name = identifier(chain[0]);
			} else if (tree_.kind(chain[0]) == NodeKind::SelfExpr && tree_.kind(chain[1]) == NodeKind::MemberLink) {
				root = 1;
				root_name = member_name(chain[1]);
			}
			bool place = name.is_valid() && root < at;
			for (size_t i = root + 1; i < at; i++) {
				place = place && (tree_.kind(chain[i]) == NodeKind::MemberLink || tree_.kind(chain[i]) == NodeKind::SubscriptLink);
			}
			if (place) {
				record(root_name, AssignedName::WRITE_BACK);
			}
			for (size_t i = root + 1; i + 1 < chain.size(); i++) {
				if (tree_.kind(chain[i]) == NodeKind::MemberLink && tree_.kind(chain[i + 1]) != NodeKind::CallLink) {
					record(member_name(chain[i]), AssignedName::WRITE_BACK);
				}
			}
		}
		for (const auto &[name, written] : forms) {
			AssignedName assigned;
			assigned.name = name;
			assigned.forms = written;
			out_.assigned.push_back(assigned);
		}
		std::sort(out_.assigned.begin(), out_.assigned.end(), [&](const AssignedName &p_a, const AssignedName &p_b) { return tables_.names.text(p_a.name) < tables_.names.text(p_b.name); });
		FingerprintBuilder builder;
		builder.add_u32(uint32_t(out_.assigned.size()));
		for (const AssignedName &assigned : out_.assigned) {
			builder.add_string(tables_.names.text(assigned.name));
			builder.add_u8(assigned.forms);
		}
		out_.assigned_fingerprint = builder.finish();
	}

	void fingerprint_shapes() {
		for (size_t index = 0; index < out_.decls.size(); index++) {
			Decl &decl = out_.decls[index];
			FingerprintBuilder builder;
			builder.add_u8(uint8_t(decl.kind));
			add_name(builder, decl.name);
			builder.add_u32(tables_.decl_paths.step(decl.id.path).ordinal);
			builder.add_u32(decl.flags);
			add_type(builder, decl.type);
			add_type(builder, { decl.type_params });
			builder.add_u32(decl.annotation_count);
			for (uint32_t i = 0; i < decl.annotation_count; i++) {
				add_subtree(builder, out_.annotations[decl.first_annotation + i].node);
			}
			builder.add_u32(decl.param_count);
			for (uint32_t i = 0; i < decl.param_count; i++) {
				const Param &param = out_.params[decl.first_param + i];
				add_name(builder, param.name);
				add_type(builder, param.type);
				builder.add_u8(uint8_t((param.inferred ? 1 : 0) | (param.rest ? 2 : 0) | (param.elided ? 4 : 0) | (param.default_body != NONE ? 8 : 0)));
			}
			// Which bodies it has, not what they hold.
			builder.add_u32(decl.body_count);
			for (uint32_t i = 0; i < decl.body_count; i++) {
				const base::BodyId &body = out_.bodies[decl.first_body + i].id;
				builder.add_u8(uint8_t(body.role));
				builder.add_u32(body.index);
			}
			// A property's accessors: which there are, and the functions named
			// by `set = f` and `get = g`.
			if ((decl.kind == DeclKind::Var || decl.kind == DeclKind::Field) && tree_.has(decl.node, slot::Var::Accessors)) {
				for (const NodeIndex accessor : tree_.children(tree_.slot(decl.node, slot::Var::Accessors))) {
					builder.add_u8(uint8_t(tree_.kind(accessor)));
					builder.add_u8(tree_.attrs(accessor));
					if (tree_.kind(accessor) == NodeKind::NamedAccessor) {
						add_name(builder, name_at(syntax::name_token(tree_, tokens_, accessor)));
					}
				}
			}
			builder.add_u8(0xFF);
			builder.add_string(decl.preload_path);
			builder.add_u32(positions_[index]);
			builder.add_u32(decl.base_count);
			for (uint32_t i = 0; i < decl.base_count; i++) {
				add_type(builder, out_.interface_bases[decl.first_base + i]);
			}
			builder.add_u8(decl.class_header != NONE);
			if (decl.class_header != NONE) {
				const ClassHeader &header = out_.classes[decl.class_header];
				add_name(builder, header.class_name);
				builder.add_u8(uint8_t(header.base.kind));
				builder.add_u32(uint32_t(header.base.names.size()));
				for (const NameId part : header.base.names) {
					add_name(builder, part);
				}
				builder.add_string(header.base.path);
				builder.add_u32(uint32_t(header.implements.size()));
				for (const TypeSyntax &type : header.implements) {
					add_type(builder, type);
				}
				builder.add_u8(header.is_tool);
				builder.add_u8(header.is_abstract);
				builder.add_string(header.icon_path);
			}
			decl.shape = builder.finish();
		}
		// The declarations' shapes with where each sits, so that moving one into
		// another class changes it, and the export groups.
		FingerprintBuilder builder;
		builder.add_u32(uint32_t(out_.decls.size()));
		for (const Decl &decl : out_.decls) {
			builder.add(decl.shape);
			builder.add_u32(decl.parent);
		}
		builder.add_u32(uint32_t(out_.groups.size()));
		for (const ExportGroup &group : out_.groups) {
			add_subtree(builder, out_.annotations[group.annotation].node);
			builder.add_u32(group.before_decl);
		}
		out_.shape = builder.finish();
	}

	const syntax::ParsedFile &file_;
	const syntax::TokenArray &tokens_;
	const syntax::SyntaxTree &tree_;
	base::ProjectTables &tables_;
	Outline &out_;
	DocLines docs_;
	// For each token, how many syntax tokens come before it; one more entry
	// for the end.
	std::vector<uint32_t> syntax_before_;
	// Of an EnumValue or a Field, its place among its siblings; NONE for others.
	std::vector<uint32_t> positions_;
	// The next ordinal by parent, name and kind (base/decl_id.h DeclStep).
	std::map<std::tuple<uint32_t, uint32_t, uint8_t>, uint32_t> ordinals_;
	std::vector<Frame> stack_;
	TokenIndex file_first_member_ = NO_TOKEN;
};

} // namespace

std::string doc_text(const syntax::TokenArray &p_tokens, const DocComment &p_doc) {
	std::string text;
	if (p_doc.first == NO_TOKEN) {
		return text;
	}
	bool first = true;
	for (TokenIndex token = p_doc.first; token <= p_doc.last; token++) {
		if (p_tokens.kind(token) != TokenKind::DocComment) {
			continue;
		}
		if (!first) {
			text += '\n';
		}
		first = false;
		text += p_tokens.text(token).substr(2);
	}
	return text;
}

uint32_t Outline::find(base::DeclId p_id) const {
	return p_id.file == file ? find(p_id.path.index()) : NONE;
}

uint32_t Outline::find(uint32_t p_path) const {
	const auto found = std::lower_bound(index_.begin(), index_.end(), p_path, [](const std::pair<base::DeclPathId, uint32_t> &p_entry, uint32_t p_wanted) { return p_entry.first.index() < p_wanted; });
	return found != index_.end() && found->first.index() == p_path ? found->second : NONE;
}

std::vector<uint32_t> Outline::children(uint32_t p_decl) const {
	std::vector<uint32_t> result;
	for (uint32_t child = p_decl + 1; child < decls[p_decl].end; child = decls[child].end) {
		result.push_back(child);
	}
	return result;
}

size_t Outline::heap_bytes() const {
	size_t bytes = vector_heap_bytes(decls) + vector_heap_bytes(classes) + vector_heap_bytes(annotations) + vector_heap_bytes(params) + vector_heap_bytes(bodies) + vector_heap_bytes(docs) + vector_heap_bytes(groups) + vector_heap_bytes(interface_bases) + vector_heap_bytes(assigned) + vector_heap_bytes(index_);
	for (const Decl &decl : decls) {
		bytes += string_heap_bytes(decl.preload_path);
	}
	for (const ClassHeader &header : classes) {
		bytes += vector_heap_bytes(header.base.names) + string_heap_bytes(header.base.path) + vector_heap_bytes(header.implements) + string_heap_bytes(header.icon_path);
	}
	return bytes;
}

std::shared_ptr<const Outline> build_outline(const syntax::ParsedFile &p_file, base::ProjectTables &p_tables) {
	auto outline = std::make_shared<Outline>();
	Builder(p_file, p_tables, *outline).build();
	outline->index_.reserve(outline->decls.size());
	for (uint32_t index = 0; index < outline->decls.size(); index++) {
		outline->index_.emplace_back(outline->decls[index].id.path, index);
	}
	std::sort(outline->index_.begin(), outline->index_.end());
	return outline;
}

} // namespace petrichor::compiler::outline
