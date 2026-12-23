#include "compiler/engine/foreign_scripts.h"

#include <algorithm>
#include <utility>

namespace petrichor::compiler::engine {

namespace wire = front::wire;
using snapshot::FileKind;

bool is_foreign_script(FileKind p_kind) {
	return p_kind == FileKind::GDScript || p_kind == FileKind::CSharp || p_kind == FileKind::OtherScript;
}

ForeignScripts::ForeignScripts(base::ProjectTables &p_tables, const snapshot::Snapshot &p_snapshot, const EngineDepth &p_depth, Named p_named, const ForeignScripts *p_before, uint64_t p_revision) :
		named_(std::move(p_named)) {
	const auto script_above = [&](uint32_t p_file) -> std::optional<uint32_t> {
		const snapshot::ScriptClassInfo *info = p_snapshot.script_class(p_tables.paths.at(p_file));
		const snapshot::FileEntry *above = info && info->base_script.is_valid() ? p_snapshot.file(info->base_script) : nullptr;
		return above && is_foreign_script(above->kind) ? std::optional<uint32_t>(above->path.index()) : std::nullopt;
	};
	const auto below_engine = [&](uint32_t p_file) {
		const snapshot::ScriptClassInfo *info = p_snapshot.script_class(p_tables.paths.at(p_file));
		for (const std::string &name : { info ? info->native_base : std::string(), std::string("Object") }) {
			const wire::NameId id = p_tables.names.intern(name).index();
			if (const std::optional<uint32_t> depth = p_depth(id)) {
				return Script{ wire::ClassRef{ wire::ClassRef::Engine{ id } }, *depth + 1, 0 };
			}
		}
		return Script{ wire::ClassRef{ wire::ClassRef::Engine{ p_tables.names.intern("Object").index() } }, 1, 0 };
	};
	const auto add = [&](uint32_t p_file, Script p_script, uint64_t p_above) {
		const auto old = p_before ? p_before->scripts_.find(p_file) : scripts_.end();
		if (const snapshot::ScriptClassInfo *info = p_snapshot.script_class(p_tables.paths.at(p_file)); info && info->global_name.is_valid()) {
			p_script.global = info->global_name.index();
		}
		const bool same = p_before && old != p_before->scripts_.end() && old->second.base == p_script.base && old->second.depth == p_script.depth && old->second.global == p_script.global;
		p_script.since = std::max(same ? old->second.since : p_revision, p_above);
		scripts_.emplace(p_file, std::move(p_script));
	};

	base::FingerprintBuilder version;
	for (const base::FileId id : p_snapshot.files()) {
		const snapshot::FileEntry &file = *p_snapshot.file(id);
		if (!is_foreign_script(file.kind)) {
			continue;
		}
		files_.push_back(id.index());
		version.add_string(p_tables.paths.text(id));
		version.add(file.fingerprint());
		// The members of a C# class change with the assembly, which is not its text.
		version.add(file.content);
		std::vector<uint32_t> open; // From this one up to the first that is done.
		for (std::optional<uint32_t> at = id.index(); at && !scripts_.count(*at); at = script_above(*at)) {
			const auto again = std::find(open.begin(), open.end(), *at);
			if (again != open.end()) {
				for (auto member = again; member != open.end(); ++member) {
					add(*member, below_engine(*member), 0);
				}
				open.erase(again, open.end());
				break;
			}
			open.push_back(*at);
		}
		for (; !open.empty(); open.pop_back()) {
			if (const std::optional<uint32_t> above = script_above(open.back())) {
				const Script &base = scripts_.at(*above);
				add(open.back(), { wire::ClassRef{ wire::ClassRef::Script{ { *above, 0 } } }, base.depth + 1, 0 }, base.since);
			} else {
				add(open.back(), below_engine(open.back()), 0);
			}
		}
	}
	version_ = version.finish();
	since_members_ = p_before && p_before->version_ == version_ && p_before->named_ == named_ ? p_before->since_members_ : p_revision;
	if (p_before) {
		gone_ = p_before->gone_;
		for (const auto &[file, script] : p_before->scripts_) {
			gone_[file] = p_revision;
		}
		for (const auto &[file, script] : scripts_) {
			gone_.erase(file);
		}
	}
}

const ForeignScripts::Script *ForeignScripts::find(const wire::ClassRef &p_class) const {
	const wire::ClassRef::Script *script = p_class.if_is<wire::ClassRef::Script>();
	const auto found = script && script->decl.path == 0 ? scripts_.find(script->decl.file) : scripts_.end();
	return found == scripts_.end() ? nullptr : &found->second;
}

uint64_t ForeignScripts::since(const wire::ClassRef &p_class) const {
	if (const Script *script = find(p_class)) {
		return script->since;
	}
	const wire::ClassRef::Script *script = p_class.if_is<wire::ClassRef::Script>();
	const auto gone = script ? gone_.find(script->decl.file) : gone_.end();
	return gone == gone_.end() ? 0 : gone->second;
}

} // namespace petrichor::compiler::engine
