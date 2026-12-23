#include "compiler/project/state.h"

#include "compiler/syntax/parser.h"

namespace petrichor::compiler::project {

namespace {

// The script with this text. What it shares with `p_before` stays the same object.
outline::Script script_of(base::ProjectTables &p_tables, base::FileId p_file, const std::shared_ptr<const base::SourceText> &p_text, const outline::Script *p_before, uint64_t p_revision) {
	if (p_before && p_before->tree->text().fingerprint() == p_text->fingerprint()) {
		return *p_before;
	}
	outline::Script script;
	script.tree = syntax::parse(p_file, p_text);
	script.names = std::make_shared<const syntax::TokenNames>(script.tree->tokens, p_tables.names);
	script.outline = outline::build_outline(*script.tree, p_tables);
	script.since = p_before && p_before->outline->shape == script.outline->shape ? p_before->since : p_revision;
	return script;
}

// The classes that a type in another language can name: those with a class_name, but for
// generic ones, which the engine does not know by it (docs/spec 02 §2.1.1).
engine::ForeignScripts::Named named_classes(const outline::DeclFacts &p_decls, const snapshot::Snapshot &p_snapshot) {
	engine::ForeignScripts::Named named;
	const auto add = [&](base::NameId p_name, base::FileId p_file) {
		named.emplace(p_name.index(), front::wire::ClassRef{ front::wire::ClassRef::Script{ { p_file.index(), 0 } } });
	};
	for (const outline::Script &script : p_decls.scripts()) {
		const outline::ClassHeader &cls = script.outline->file_class();
		if (cls.class_name.is_valid() && script.outline->decls[cls.decl].type_params == syntax::NO_NODE) {
			add(cls.class_name, script.outline->file);
		}
	}
	for (const snapshot::GlobalClass &cls : p_snapshot.global_classes()) {
		const snapshot::FileEntry *file = p_snapshot.file(cls.path);
		if (file && engine::is_foreign_script(file->kind)) {
			add(cls.name, cls.path);
		}
	}
	return named;
}

} // namespace

front::ProjectFacts::Parts State::parts(const Shared &p_shared, const std::shared_ptr<const snapshot::Snapshot> &p_snapshot, const State *p_before, uint64_t p_revision) {
	base::ProjectTables &tables = *p_shared.tables;
	const front::ProjectFacts::Parts *before = p_before ? &p_before->facts_.parts() : nullptr;
	std::vector<outline::Script> scripts;
	const auto add = [&](base::FileId p_file, const std::shared_ptr<const base::SourceText> &p_text) {
		scripts.push_back(script_of(tables, p_file, p_text, before ? before->decls->script(p_file.index()) : nullptr, p_revision));
	};
	static const std::shared_ptr<const base::SourceText> prelude = base::SourceText::make(std::string(outline::PRELUDE));
	add(tables.paths.intern(""), prelude);
	for (const base::FileId path : p_snapshot->files()) {
		const snapshot::FileEntry &file = *p_snapshot->file(path);
		if (file.kind == snapshot::FileKind::Script && file.state == snapshot::FileState::Present) {
			add(path, file.text);
		}
	}
	front::ProjectFacts::Parts parts;
	parts.tables = &tables;
	parts.decls = std::make_shared<const outline::DeclFacts>(tables, std::move(scripts), before ? before->decls.get() : nullptr, p_revision);
	parts.host = std::make_shared<const engine::HostFacts>(tables, p_snapshot, *p_shared.inputs, named_classes(*parts.decls, *p_snapshot), before ? before->host.get() : nullptr, p_revision);
	parts.scenes = std::make_shared<const scene::SceneFacts>(tables, p_snapshot, *p_shared.inputs, before ? before->scenes.get() : nullptr, p_revision);
	parts.names = std::make_shared<const names::NameFacts>(tables, p_snapshot, *parts.decls, *parts.host, *parts.scenes, before ? before->names.get() : nullptr, p_revision);
	return parts;
}

State::State(const Shared &p_shared, std::shared_ptr<const snapshot::Snapshot> p_snapshot, const State *p_before) :
		snapshot_(std::move(p_snapshot)),
		facts_(parts(p_shared, snapshot_, p_before, p_before ? p_before->revision() + 1 : 1), p_before ? p_before->revision() + 1 : 1),
		inputs_(*facts_.parts().decls) {}

} // namespace petrichor::compiler::project
