#include "compiler/outline/decl_facts.h"

#include <algorithm>

namespace petrichor::compiler::outline {

using front::wire::NameId;
using syntax::NO_NODE;
using syntax::NodeIndex;
using syntax::NodeKind;

namespace slot = syntax::slot;
namespace wire = front::wire;

const std::string_view PRELUDE = R"(struct ConversionError:
	var message: String

enum CancelReason { REQUESTED, OWNER_FREED, AWAITED_FREED }
)";

namespace {

std::optional<NameId> number(base::NameId p_name) {
	return p_name.is_valid() ? std::optional<NameId>(p_name.index()) : std::nullopt;
}

wire::DeclKind kind_of(base::DeclKind p_kind) {
	switch (p_kind) {
		case base::DeclKind::FileClass:
		case base::DeclKind::InnerClass:
			return wire::DeclKind::Cls;
		case base::DeclKind::Var:
			return wire::DeclKind::Var;
		case base::DeclKind::Const:
			return wire::DeclKind::Const;
		case base::DeclKind::Func:
			return wire::DeclKind::Func;
		case base::DeclKind::Signal:
			return wire::DeclKind::Signal;
		case base::DeclKind::Enum:
			return wire::DeclKind::Enum;
		case base::DeclKind::EnumValue:
			return wire::DeclKind::Case;
		case base::DeclKind::Struct:
			return wire::DeclKind::Struct;
		case base::DeclKind::Interface:
			return wire::DeclKind::Iface;
		case base::DeclKind::Field:
			return wire::DeclKind::Field;
	}
	return wire::DeclKind::Cls;
}

NodeIndex child_of_kind(const syntax::SyntaxTree &p_tree, NodeIndex p_node, NodeKind p_kind) {
	for (const NodeIndex child : p_tree.children(p_node)) {
		if (p_tree.kind(child) == p_kind) {
			return child;
		}
	}
	return NO_NODE;
}

NodeIndex type_params_of(const syntax::SyntaxTree &p_tree, NodeIndex p_node) {
	switch (p_tree.kind(p_node)) {
		case NodeKind::File: {
			const NodeIndex clause = child_of_kind(p_tree, p_node, NodeKind::ClassNameClause);
			return clause == NO_NODE ? NO_NODE : p_tree.slot(clause, slot::ClassName::TypeParams);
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

uint64_t key(uint32_t p_decl, NameId p_name) {
	return uint64_t(p_decl) << 32 | p_name;
}

// The least power of two above the number.
uint32_t above(uint32_t p_count) {
	uint32_t power = 1;
	while (power <= p_count) {
		power *= 2;
	}
	return power;
}

} // namespace

struct DeclFacts::File {
	struct Entry {
		wire::DeclId id;
		uint32_t place = 0; // In Outline::decls.
		wire::Decl decl;
		std::vector<wire::DeclId> members;
	};
	std::vector<Entry> entries;
	std::unordered_map<uint32_t, uint32_t> by_path; // Into `entries`.
	std::unordered_map<uint64_t, std::vector<wire::DeclId>> named; // By key() of the path.
	uint32_t classes = 0;
	uint32_t datas = 0;
	bool headless = false;

	explicit File(const Script &p_script) {
		const Outline &outline = *p_script.outline;
		const syntax::SyntaxTree &tree = p_script.tree->tree;
		const NodeIndex header = child_of_kind(tree, tree.root(), NodeKind::ClassNameClause);
		headless = header != NO_NODE && !outline.file_class().class_name.is_valid();
		std::vector<uint32_t> entry_of(outline.decls.size(), NONE);
		for (uint32_t place = 0; place < outline.decls.size(); place++) {
			const Decl &decl = outline.decls[place];
			const uint32_t parent = decl.parent == NONE ? NONE : entry_of[decl.parent];
			const bool nameless = decl.kind != base::DeclKind::FileClass && decl.kind != base::DeclKind::Enum && !decl.name.is_valid();
			if (nameless || (decl.parent != NONE && parent == NONE)) {
				continue;
			}
			entry_of[place] = uint32_t(entries.size());
			by_path.emplace(decl.id.path.index(), entry_of[place]);
			Entry entry;
			entry.id = { decl.id.file.index(), decl.id.path.index() };
			entry.place = place;
			entry.decl = read(p_script, decl);
			if (parent != NONE) {
				entry.decl.parent = entries[parent].id;
				entries[parent].members.push_back(entry.id);
				if (entry.decl.name) {
					named[key(entries[parent].id.path, *entry.decl.name)].push_back(entry.id);
					const Entry &around = entries[parent];
					if (around.decl.kind == wire::DeclKind::Enum && !around.decl.name && around.decl.parent) {
						named[key(around.decl.parent->path, *entry.decl.name)].push_back(entry.id);
					}
				}
			}
			classes += entry.decl.kind == wire::DeclKind::Cls;
			datas += entry.decl.kind == wire::DeclKind::Struct || entry.decl.kind == wire::DeclKind::Enum;
			entries.push_back(std::move(entry));
		}
	}

	static wire::Decl read(const Script &p_script, const Decl &p_decl) {
		const Outline &outline = *p_script.outline;
		const syntax::SyntaxTree &tree = p_script.tree->tree;
		wire::Decl decl;
		decl.kind = kind_of(p_decl.kind);
		decl.name = number(p_decl.kind == base::DeclKind::FileClass ? outline.file_class().class_name : p_decl.name);
		decl.pub = p_decl.flags & PUB;
		decl.static_ = p_decl.flags & STATIC;
		decl.async = p_decl.flags & ASYNC;
		decl.typed = p_decl.type.node != NO_NODE;
		decl.payload = p_decl.flags & PAYLOADS;
		decl.skipped = p_decl.flags & SKIPPED;
		if (const NodeIndex list = type_params_of(tree, p_decl.node); list != NO_NODE) {
			for (const NodeIndex param : tree.children(list)) {
				if (tree.kind(param) == NodeKind::TypeParam) {
					decl.type_params.push_back(p_script.names->of(syntax::name_token(tree, p_script.tree->tokens, param)).index());
				}
			}
		}
		// Of a variable they are those of its setter.
		if (p_decl.kind == base::DeclKind::Func || p_decl.kind == base::DeclKind::Signal) {
			for (uint32_t i = 0; i < p_decl.param_count; i++) {
				const Param &param = outline.params[p_decl.first_param + i];
				decl.params.push_back({ number(param.name), param.type.node != NO_NODE, param.default_body != NONE, param.elided, param.rest });
			}
		}
		for (uint32_t i = 0; i < p_decl.body_count; i++) {
			switch (outline.bodies[p_decl.first_body + i].id.role) {
				case base::BodyRole::FuncBody:
					decl.body = true;
					break;
				case base::BodyRole::Initializer:
				case base::BodyRole::FieldDefault:
				case base::BodyRole::EnumValueExpr:
					decl.init = true;
					break;
				case base::BodyRole::Setter:
					decl.setter = wire::Accessor{ wire::Accessor::Inline{} };
					break;
				case base::BodyRole::Getter:
					decl.getter = wire::Accessor{ wire::Accessor::Inline{} };
					break;
				default:
					break;
			}
		}
		if (!decl.setter && p_decl.setter_function.is_valid()) {
			decl.setter = wire::Accessor{ wire::Accessor::Named{ p_decl.setter_function.index() } };
		}
		if (!decl.getter && p_decl.getter_function.is_valid()) {
			decl.getter = wire::Accessor{ wire::Accessor::Named{ p_decl.getter_function.index() } };
		}
		for (uint32_t i = 0; i < p_decl.annotation_count; i++) {
			decl.annotations.push_back(outline.annotations[p_decl.first_annotation + i].name.index());
		}
		return decl;
	}

	const Entry *find(uint32_t p_path) const {
		const auto found = by_path.find(p_path);
		return found == by_path.end() ? nullptr : &entries[found->second];
	}
};

DeclFacts::DeclFacts(const base::ProjectTables &p_tables, std::vector<Script> p_scripts, const DeclFacts *p_before, uint64_t p_revision) :
		scripts_(std::move(p_scripts)) {
	uint32_t classes = 0;
	uint32_t datas = 0;
	std::string_view first;
	for (uint32_t i = 0; i < scripts_.size(); i++) {
		const Script &script = scripts_[i];
		const uint32_t id = script.outline->file.index();
		places_.emplace(id, i);
		const Script *before = p_before ? p_before->script(id) : nullptr;
		files_.push_back(before && before->outline == script.outline ? p_before->files_[p_before->places_.at(id)] : std::make_shared<const File>(script));
		classes += files_[i]->classes;
		datas += files_[i]->datas;
		const std::string_view path = p_tables.paths.text(script.outline->file);
		if (files_[i]->headless && (!headless_ || path < first)) {
			headless_ = id;
			first = path;
		}
	}
	bool same_files = p_before && p_before->scripts_.size() == scripts_.size();
	for (const Script &script : scripts_) {
		same_files = same_files && p_before->script(script.outline->file.index());
	}
	since_files_ = same_files ? p_before->since_files_ : p_revision;
	counts_ = { above(classes), above(datas) };
	since_counts_ = p_before && p_before->counts_ == counts_ ? p_before->since_counts_ : p_revision;
	since_headless_ = p_before && p_before->headless_ == headless_ ? p_before->since_headless_ : p_revision;
}

const DeclFacts::File *DeclFacts::file(uint32_t p_file) const {
	const auto found = places_.find(p_file);
	return found == places_.end() ? nullptr : files_[found->second].get();
}

const Script *DeclFacts::script(uint32_t p_file) const {
	const auto found = places_.find(p_file);
	return found == places_.end() ? nullptr : &scripts_[found->second];
}

std::optional<wire::Decl> DeclFacts::decl(wire::DeclId p_decl) const {
	const File *in = file(p_decl.file);
	const File::Entry *entry = in ? in->find(p_decl.path) : nullptr;
	return entry ? std::optional<wire::Decl>(entry->decl) : std::nullopt;
}

std::vector<wire::DeclId> DeclFacts::members(wire::DeclId p_decl) const {
	const File *in = file(p_decl.file);
	const File::Entry *entry = in ? in->find(p_decl.path) : nullptr;
	return entry ? entry->members : std::vector<wire::DeclId>();
}

std::vector<wire::DeclId> DeclFacts::named(wire::DeclId p_decl, NameId p_name) const {
	const File *in = file(p_decl.file);
	if (!in) {
		return {};
	}
	const auto found = in->named.find(key(p_decl.path, p_name));
	return found == in->named.end() ? std::vector<wire::DeclId>() : found->second;
}

wire::Counts DeclFacts::counts() const {
	return counts_;
}

std::optional<uint32_t> DeclFacts::headless() const {
	return headless_;
}

uint64_t DeclFacts::since(uint32_t p_file) const {
	const Script *found = script(p_file);
	return found ? found->since : since_files_;
}

uint64_t DeclFacts::since_counts() const {
	return since_counts_;
}

uint64_t DeclFacts::since_headless() const {
	return since_headless_;
}

std::vector<std::pair<wire::DeclId, uint32_t>> DeclFacts::declarations(uint32_t p_file) const {
	std::vector<std::pair<wire::DeclId, uint32_t>> found;
	if (const File *in = file(p_file)) {
		for (const File::Entry &entry : in->entries) {
			found.emplace_back(entry.id, entry.place);
		}
	}
	return found;
}

void DeclFacts::questions(std::vector<wire::Fact> &r_questions) const {
	using F = wire::Fact;
	r_questions.push_back({ F::Counts{} });
	r_questions.push_back({ F::Headless{} });
	for (const std::shared_ptr<const File> &in : files_) {
		for (const File::Entry &entry : in->entries) {
			r_questions.push_back({ F::Decl{ entry.id } });
			if (!entry.members.empty()) {
				r_questions.push_back({ F::Members{ entry.id } });
			}
		}
		std::vector<uint64_t> keys;
		for (const auto &[at, found] : in->named) {
			keys.push_back(at);
		}
		std::sort(keys.begin(), keys.end());
		for (const uint64_t at : keys) {
			r_questions.push_back({ F::Named{ { in->entries[0].id.file, uint32_t(at >> 32) }, uint32_t(at) } });
		}
	}
}

} // namespace petrichor::compiler::outline
