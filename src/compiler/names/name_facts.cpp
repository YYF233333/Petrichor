#include "compiler/names/name_facts.h"

#include <algorithm>
#include <string>
#include <unordered_map>

namespace petrichor::compiler::names {

namespace wire = front::wire;
using front::Answer;
using front::Missing;
using front::wire::NameId;
using snapshot::FileKind;
using snapshot::FileState;

namespace {

constexpr std::string_view PROJECT = "res://";

wire::ClassRef script_class(uint32_t p_file) {
	return wire::ClassRef{ wire::ClassRef::Script{ { p_file, 0 } } };
}

// `p_path` from the folder `p_folder`, which ends with a slash, without `.` and `..`.
// Empty where it leads out of the project.
std::string joined(std::string_view p_folder, std::string_view p_path) {
	const bool whole = p_path.substr(0, PROJECT.size()) == PROJECT;
	std::string folder(whole ? PROJECT : p_folder);
	std::string_view rest = whole ? p_path.substr(PROJECT.size()) : p_path;
	while (!rest.empty()) {
		const size_t slash = rest.find('/');
		const std::string_view part = rest.substr(0, slash);
		const bool last = slash == std::string_view::npos;
		rest = last ? std::string_view() : rest.substr(slash + 1);
		if (part == "..") {
			if (folder.size() == PROJECT.size()) {
				return std::string();
			}
			folder.erase(folder.rfind('/', folder.size() - 2) + 1);
		} else if (!part.empty() && part != ".") {
			folder += part;
			if (!last) {
				folder += '/';
			}
		}
	}
	return folder;
}

} // namespace

bool is_script(FileKind p_kind) {
	return p_kind == FileKind::Script || p_kind == FileKind::GDScript || p_kind == FileKind::CSharp || p_kind == FileKind::OtherScript;
}

std::vector<OutsideName> outside_names(const snapshot::Snapshot &p_snapshot) {
	std::vector<OutsideName> names;
	const std::vector<snapshot::Autoload> &autoloads = p_snapshot.settings().autoloads;
	for (uint32_t i = 0; i < autoloads.size(); i++) {
		if (autoloads[i].singleton) {
			names.push_back({ autoloads[i].name.index(), i, autoloads[i].path.index() });
		}
	}
	for (const base::FileId path : p_snapshot.files()) {
		const snapshot::ScriptClassInfo *info = p_snapshot.script_class(path);
		if (info && info->global_name.is_valid() && engine::is_foreign_script(p_snapshot.file(path)->kind)) {
			names.push_back({ info->global_name.index(), std::nullopt, path.index() });
		}
	}
	return names;
}

std::optional<uint32_t> find_file(const base::ProjectTables &p_tables, const snapshot::Snapshot &p_snapshot, std::optional<uint32_t> p_within, std::string_view p_path) {
	if (p_path.substr(0, 6) == "uid://") {
		const base::FileId file = p_snapshot.uid_path(p_path);
		return file.is_valid() ? std::optional<uint32_t>(file.index()) : std::nullopt;
	}
	std::string_view folder = PROJECT;
	if (p_within) {
		const std::string_view from = p_tables.paths.text(p_tables.paths.at(*p_within));
		folder = from.substr(0, from.rfind('/') + 1);
	}
	const base::FileId file = p_tables.paths.find(joined(folder, p_path));
	return file.is_valid() ? std::optional<uint32_t>(file.index()) : std::nullopt;
}

struct NameFacts::Data {
	// What the project gives a name, in the order of the answer. The class of an
	// autoload is looked up when somebody asks, since a scene's needs its root.
	struct Meaning {
		std::optional<wire::Global> global;
		uint32_t autoload = 0;
	};
	struct Entry {
		std::vector<Meaning> meanings;
		uint64_t since = 1;
	};

	base::ProjectTables *tables = nullptr;
	std::shared_ptr<const snapshot::Snapshot> snapshot;
	const engine::HostFacts *host = nullptr;
	const SceneRoots *scenes = nullptr;
	uint64_t revision = 1;
	// Also names that have lost their last meaning, with none.
	std::unordered_map<NameId, Entry> names;
	// Every file that a state has had: the first state in which it was what it is now.
	struct File {
		FileKind kind = FileKind::Other;
		FileState state = FileState::Missing;
		std::string type;
		uint64_t since = 1;
		bool same(const File &p_other) const { return kind == p_other.kind && state == p_other.state && type == p_other.type; }
	};
	std::unordered_map<uint32_t, File> files;
	uint64_t since_autoloads = 1;

	// The file that a path leads to, or null where it leads to none.
	std::optional<uint32_t> find(std::optional<uint32_t> p_within, std::string_view p_path) const {
		return find_file(*tables, *snapshot, p_within, p_path);
	}

	Answer<wire::Resource> resource_of(uint32_t p_file) const {
		const base::FileId id = tables->paths.at(p_file);
		const snapshot::FileEntry *file = snapshot->file(id);
		if (!file || file->state == FileState::Missing) {
			return wire::Resource{ wire::Resource::Missing{} };
		}
		if (is_script(file->kind)) {
			return wire::Resource{ wire::Resource::Script{ script_class(p_file) } };
		}
		const auto scene = [&]() -> Answer<wire::Resource> {
			const Answer<std::optional<wire::ClassRef>> root = scenes->root(p_file);
			if (const Missing *missing = std::get_if<Missing>(&root)) {
				return *missing;
			}
			return wire::Resource{ wire::Resource::Scene{ std::get<0>(root) } };
		};
		if (file->kind == FileKind::TextScene || file->kind == FileKind::BinaryScene) {
			return scene();
		}
		const snapshot::ResourceInfo *info = snapshot->resource(id);
		if (!info) {
			return Missing(snapshot::ResourceTypeRequest{ id, file->fingerprint() });
		}
		if (info->type == "PackedScene") {
			return scene();
		}
		if (info->type.empty()) {
			return wire::Resource{ wire::Resource::Unknown{} };
		}
		std::optional<wire::ClassRef> script;
		if (file->kind == FileKind::TextResource || file->kind == FileKind::BinaryResource) {
			const Answer<std::optional<wire::ClassRef>> cls = scenes->root(p_file);
			if (const Missing *missing = std::get_if<Missing>(&cls)) {
				return *missing;
			}
			if (const std::optional<wire::ClassRef> &found = std::get<0>(cls); found && found->if_is<wire::ClassRef::Script>()) {
				script = found;
			}
		}
		return wire::Resource{ wire::Resource::Other{ tables->names.intern(info->type).index(), script } };
	}

	uint64_t since_file(uint32_t p_file) const {
		const auto found = files.find(p_file);
		if (found == files.end()) {
			return 1; // It has never been there.
		}
		return is_script(found->second.kind) ? found->second.since : std::max(found->second.since, scenes->since_root(p_file));
	}
};

NameFacts::NameFacts(base::ProjectTables &p_tables, std::shared_ptr<const snapshot::Snapshot> p_snapshot, const outline::DeclFacts &p_decls, const engine::HostFacts &p_host, const SceneRoots &p_scenes, const NameFacts *p_before, uint64_t p_revision) {
	const auto data = std::make_shared<Data>();
	data_ = data;
	data->tables = &p_tables;
	data->snapshot = std::move(p_snapshot);
	data->host = &p_host;
	data->scenes = &p_scenes;
	data->revision = p_revision;
	const Data *before = p_before ? p_before->data_.get() : nullptr;

	// The scripts' own names first, in the order of their paths.
	const auto by_path = [&](uint32_t p_a, uint32_t p_b) { return p_tables.paths.text(p_tables.paths.at(p_a)) < p_tables.paths.text(p_tables.paths.at(p_b)); };
	std::vector<std::pair<uint32_t, NameId>> own;
	for (const outline::Script &script : p_decls.scripts()) {
		const uint32_t file = script.outline->file.index();
		if (const base::NameId name = script.outline->file_class().class_name; name.is_valid()) {
			own.emplace_back(file, name.index());
		}
		// The prelude is not a class with a name: what stands in it has names everywhere.
		if (p_tables.paths.text(script.outline->file).empty()) {
			for (const wire::DeclId member : p_decls.members({ file, 0 })) {
				const std::optional<wire::Decl> decl = p_decls.decl(member);
				data->names[*decl->name].meanings.push_back({ wire::Global{ wire::Global::Decl{ member } } });
			}
		}
	}
	std::sort(own.begin(), own.end(), [&](const auto &p_a, const auto &p_b) { return by_path(p_a.first, p_b.first); });
	for (const auto &[file, name] : own) {
		data->names[name].meanings.push_back({ wire::Global{ wire::Global::Decl{ { file, 0 } } } });
	}
	for (const OutsideName &outside : outside_names(*data->snapshot)) {
		std::vector<Data::Meaning> &meanings = data->names[outside.name].meanings;
		if (outside.autoload) {
			meanings.push_back({ std::nullopt, *outside.autoload });
		} else {
			meanings.push_back({ wire::Global{ wire::Global::Host{ script_class(outside.file) } } });
		}
	}

	const std::vector<snapshot::Autoload> &autoloads = data->snapshot->settings().autoloads;
	const std::vector<snapshot::Autoload> *old = before ? &before->snapshot->settings().autoloads : nullptr;
	const bool same_autoloads = old && std::equal(old->begin(), old->end(), autoloads.begin(), autoloads.end(), [](const snapshot::Autoload &p_a, const snapshot::Autoload &p_b) { return p_a.name == p_b.name && p_a.path == p_b.path && p_a.singleton == p_b.singleton; });
	data->since_autoloads = same_autoloads ? before->since_autoloads : p_revision;
	const auto same = [&](const std::vector<Data::Meaning> &p_now, const std::vector<Data::Meaning> &p_then) {
		return std::equal(p_now.begin(), p_now.end(), p_then.begin(), p_then.end(), [&](const Data::Meaning &p_a, const Data::Meaning &p_b) {
			return p_a.global == p_b.global && (p_a.global || (autoloads[p_a.autoload].path == (*old)[p_b.autoload].path));
		});
	};
	for (auto &[name, entry] : data->names) {
		const auto then = before ? before->names.find(name) : data->names.end();
		const bool kept = before && then != before->names.end() && same(entry.meanings, then->second.meanings);
		entry.since = kept ? then->second.since : p_revision;
	}
	if (before) {
		for (const auto &[name, entry] : before->names) {
			if (!data->names.count(name)) {
				data->names[name].since = entry.meanings.empty() ? entry.since : p_revision;
			}
		}
	}

	for (const base::FileId path : data->snapshot->files()) {
		const snapshot::FileEntry &file = *data->snapshot->file(path);
		const snapshot::ResourceInfo *info = data->snapshot->resource(path);
		data->files[path.index()] = { file.kind, file.state, info ? info->type : std::string(), p_revision };
	}
	if (before) {
		for (const auto &[path, file] : before->files) {
			// A file that is gone stays here as Missing.
			Data::File &now = data->files.emplace(path, Data::File{ FileKind::Other, FileState::Missing, std::string(), p_revision }).first->second;
			if (now.same(file)) {
				now.since = file.since;
			}
		}
	}
}

NameFacts::~NameFacts() = default;

Answer<std::vector<wire::Global>> NameFacts::global(NameId p_name) const {
	std::vector<wire::Global> meanings;
	if (const auto found = data_->names.find(p_name); found != data_->names.end()) {
		for (const Data::Meaning &meaning : found->second.meanings) {
			if (meaning.global) {
				meanings.push_back(*meaning.global);
				continue;
			}
			const Answer<wire::Resource> resource = data_->resource_of(data_->snapshot->settings().autoloads[meaning.autoload].path.index());
			if (const Missing *missing = std::get_if<Missing>(&resource)) {
				return *missing;
			}
			const wire::Resource &target = std::get<wire::Resource>(resource);
			std::optional<wire::ClassRef> cls;
			if (const wire::Resource::Script *script = target.if_is<wire::Resource::Script>()) {
				cls = script->c;
			} else if (const wire::Resource::Scene *scene = target.if_is<wire::Resource::Scene>()) {
				cls = scene->root;
			}
			meanings.push_back(wire::Global{ wire::Global::Autoload{ cls } });
		}
	}
	if (const std::optional<wire::Global> engine = data_->host->global(p_name)) {
		meanings.push_back(*engine);
	}
	return meanings;
}

Answer<wire::Resource> NameFacts::resource(std::optional<uint32_t> p_within, std::string_view p_path) const {
	// Of what a game writes itself nothing is known.
	const size_t scheme = p_path.find("://");
	if (scheme != std::string_view::npos && p_path.substr(0, scheme) != "res" && p_path.substr(0, scheme) != "uid") {
		return wire::Resource{ wire::Resource::Unknown{} };
	}
	const std::optional<uint32_t> file = data_->find(p_within, p_path);
	return file ? data_->resource_of(*file) : Answer<wire::Resource>(wire::Resource{ wire::Resource::Missing{} });
}

Answer<std::vector<wire::Autoload>> NameFacts::autoloads() const {
	std::vector<wire::Autoload> found;
	for (const snapshot::Autoload &autoload : data_->snapshot->settings().autoloads) {
		const Answer<wire::Resource> resource = data_->resource_of(autoload.path.index());
		if (const Missing *missing = std::get_if<Missing>(&resource)) {
			return *missing;
		}
		found.push_back({ std::string(data_->tables->names.text(autoload.name)), std::get<wire::Resource>(resource), autoload.singleton });
	}
	return found;
}

std::optional<wire::ClassRef> NameFacts::class_of(uint32_t p_file) const {
	const snapshot::FileEntry *file = data_->snapshot->file(data_->tables->paths.at(p_file));
	return file && file->state != FileState::Missing && is_script(file->kind) ? std::optional<wire::ClassRef>(script_class(p_file)) : std::nullopt;
}

void NameFacts::questions(std::vector<wire::Fact> &r_questions) const {
	using F = wire::Fact;
	std::vector<NameId> names;
	for (const auto &[name, entry] : data_->names) {
		// The engine's names are among its own questions.
		if (!entry.meanings.empty() && !data_->host->global(name)) {
			names.push_back(name);
		}
	}
	std::sort(names.begin(), names.end());
	for (const NameId name : names) {
		r_questions.push_back({ F::Global{ name } });
	}
	for (const base::FileId file : data_->snapshot->files()) {
		r_questions.push_back({ F::Resource{ std::nullopt, std::string(data_->tables->paths.text(file)) } });
	}
	r_questions.push_back({ F::Autoloads{} });
}

uint64_t NameFacts::since_global(NameId p_name) const {
	uint64_t since = data_->host->since_engine();
	if (const auto found = data_->names.find(p_name); found != data_->names.end()) {
		since = std::max(since, found->second.since);
		for (const Data::Meaning &meaning : found->second.meanings) {
			if (!meaning.global) {
				since = std::max(since, data_->since_file(data_->snapshot->settings().autoloads[meaning.autoload].path.index()));
			}
		}
	}
	return since;
}

uint64_t NameFacts::since_resource(std::optional<uint32_t> p_within, std::string_view p_path) const {
	// Which file a uid is of can change without the file.
	if (p_path.substr(0, 6) == "uid://") {
		return data_->revision;
	}
	const std::optional<uint32_t> file = data_->find(p_within, p_path);
	return file ? data_->since_file(*file) : 1;
}

uint64_t NameFacts::since_autoloads() const {
	uint64_t since = data_->since_autoloads;
	for (const snapshot::Autoload &autoload : data_->snapshot->settings().autoloads) {
		since = std::max(since, data_->since_file(autoload.path.index()));
	}
	return since;
}

} // namespace petrichor::compiler::names
