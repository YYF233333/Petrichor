#include "compiler/project/input.h"

#include "compiler/names/name_facts.h"
#include "compiler/scene/scene_facts.h"

#include <optional>
#include <set>
#include <string_view>
#include <utility>

namespace petrichor::compiler::project {

using front::World;
using snapshot::FileEntry;
using snapshot::FileKind;
using snapshot::FileState;

namespace {

using Held = decltype(World::File::held);

World::Foreign foreign_script(const base::ProjectTables &p_tables, const snapshot::ScriptClassInfo *p_info, const base::SourceText *p_text) {
	World::Foreign script;
	if (p_info) {
		if (p_info->global_name.is_valid()) {
			script.global_name = p_tables.names.text(p_info->global_name);
		}
		if (p_info->base_script.is_valid()) {
			script.base_script = p_tables.paths.text(p_info->base_script);
		}
		script.native_base = p_info->native_base;
	}
	if (p_text) {
		script.mentions = scene::paths_in(p_text->text());
	}
	return script;
}

} // namespace

Input InputReader::read(const snapshot::Snapshot &p_snapshot, std::vector<std::string> p_skipped, const snapshot::InputStore *p_models) {
	const auto path_of = [&](base::FileId p_file) { return std::string(tables_.paths.text(p_file)); };
	Input input;
	World &world = input.world;
	world.skipped = std::move(p_skipped);
	const auto need = [&](const FileEntry &p_entry) { input.needs.push_back(snapshot::SceneModelRequest{ p_entry.path, "", p_entry.fingerprint() }); };
	std::set<uint32_t> resources; // The binary ones without a model.
	decltype(read_) read;

	const auto held = [&](const FileEntry &p_entry) -> Held {
		// First that of a scene as it stands in the editor.
		std::shared_ptr<const scene::SceneModel> model = p_snapshot.scene_model({ p_entry.path, "" });
		if (!model && p_entry.text) {
			const auto before = read_.find(p_entry.path.index());
			const bool same = before != read_.end() && before->second->content == p_entry.text->fingerprint();
			model = same ? before->second : scene::read_text({ p_entry.path, "" }, *p_entry.text);
			read.emplace(p_entry.path.index(), model);
			return World::Layer{ std::move(model), p_entry.text };
		}
		const bool binary = p_entry.kind == FileKind::BinaryScene || p_entry.kind == FileKind::BinaryResource;
		if (!model && binary) {
			model = p_models ? p_models->scene_model(p_entry.path, "", p_entry.fingerprint()) : nullptr;
			if (!model) {
				if (p_models && p_entry.kind == FileKind::BinaryScene) {
					need(p_entry); // Any of its nodes can have a script of the project.
				} else if (p_models) {
					resources.insert(p_entry.path.index());
				}
				return World::Unread::NotAsked;
			}
		}
		if (!model) {
			return World::Unread::Unreadable;
		}
		// Of a file that the engine does not load, the model has only that.
		if (!model->diagnostics.empty()) {
			return World::Unread::Refused;
		}
		return World::Layer{ std::move(model), nullptr };
	};

	for (const base::FileId id : p_snapshot.files()) {
		const FileEntry &entry = *p_snapshot.file(id);
		if (entry.state == FileState::Missing) {
			continue;
		}
		if (entry.kind == FileKind::Script) {
			if (entry.text) {
				std::string bytes(entry.text->has_mark() ? base::BYTE_ORDER_MARK : std::string_view());
				input.sources.push_back({ path_of(id), bytes.append(entry.text->text()) });
			} else {
				world.skipped.push_back(path_of(id));
			}
			continue;
		}
		World::File file{ path_of(id), "", World::Other{} };
		if (const snapshot::ResourceInfo *info = p_snapshot.resource(id)) {
			file.type = info->type;
		}
		if (names::is_script(entry.kind)) {
			file.held = foreign_script(tables_, p_snapshot.script_class(id), entry.text.get());
		} else if (entry.kind != FileKind::Other) {
			file.held = held(entry);
		}
		world.files.push_back(std::move(file));
	}
	read_ = std::move(read);

	// What is in a resource only matters to a script that names it. `preload` starts from the
	// folder of the script, `load` from the project.
	for (const base::FileId id : p_snapshot.files()) {
		const FileEntry &entry = *p_snapshot.file(id);
		if (resources.empty() || entry.kind != FileKind::Script || !entry.text) {
			continue;
		}
		for (const std::string &path : scene::paths_in(entry.text->text())) {
			for (const std::optional<uint32_t> within : { std::optional<uint32_t>(id.index()), std::optional<uint32_t>() }) {
				const std::optional<uint32_t> found = names::find_file(tables_, p_snapshot, within, path);
				if (found && resources.erase(*found) > 0) {
					need(*p_snapshot.file(tables_.paths.at(*found)));
				}
			}
		}
	}

	for (const auto &[uid, path] : p_snapshot.uids()) {
		world.uids.emplace_back(uid, path_of(path));
	}
	const snapshot::ProjectSettings &settings = p_snapshot.settings();
	if (settings.main_scene.is_valid()) {
		world.main = path_of(settings.main_scene);
	}
	for (const snapshot::Autoload &autoload : settings.autoloads) {
		world.autoloads.push_back({ std::string(tables_.names.text(autoload.name)), path_of(autoload.path), autoload.singleton });
	}
	return input;
}

} // namespace petrichor::compiler::project
