#include "compiler/snapshot/snapshot.h"

#include <algorithm>
#include <functional>
#include <map>
#include <unordered_map>

namespace petrichor::compiler::snapshot {

namespace {

using FileHash = base::InternedHash<base::FileTag>;

struct SceneKeyHash {
	size_t operator()(const scene::SceneKey &p_key) const {
		return size_t(uint64_t(p_key.path.index()) * 0x9E3779B97F4A7C15ull) ^ std::hash<std::string>()(p_key.embedded);
	}
};

size_t heap_of(const std::string &p_text) {
	return p_text.capacity() > std::string().capacity() ? p_text.capacity() + 1 : 0;
}

// Buckets and nodes (the next pointer and the cached hash beside each entry).
template <typename Map>
size_t hash_map_heap(const Map &p_map) {
	return p_map.bucket_count() * sizeof(void *) + p_map.size() * (sizeof(typename Map::value_type) + 2 * sizeof(void *));
}

// The part a builder changes: copied from the shared one at its first change.
template <typename T>
T &own(std::shared_ptr<T> &r_owned, const std::shared_ptr<const T> &p_shared) {
	if (!r_owned) {
		r_owned = std::make_shared<T>(*p_shared);
	}
	return *r_owned;
}

} // namespace

struct Snapshot::Files {
	std::vector<base::FileId> order; // by path text
	// By FileId::index(); null for a path the snapshot does not know.
	std::vector<std::shared_ptr<const FileEntry>> entries;
};

struct Snapshot::GlobalClassIndex {
	std::unordered_map<base::NameId, uint32_t, base::InternedHash<base::NameTag>> by_name;
};

struct Snapshot::ScriptClasses {
	std::unordered_map<base::FileId, ScriptClassInfo, FileHash> by_path;
};

struct Snapshot::Resources {
	std::unordered_map<base::FileId, ResourceInfo, FileHash> by_path;
};

struct Snapshot::Uids {
	std::map<std::string, base::FileId, std::less<>> paths;
};

struct Snapshot::SceneModels {
	std::unordered_map<scene::SceneKey, std::shared_ptr<const scene::SceneModel>, SceneKeyHash> by_key;
};

const std::vector<base::FileId> &Snapshot::files() const {
	return files_->order;
}

const FileEntry *Snapshot::file(base::FileId p_path) const {
	const uint32_t index = p_path.index();
	return index < files_->entries.size() ? files_->entries[index].get() : nullptr;
}

const GlobalClass *Snapshot::global_class(base::NameId p_name) const {
	const auto found = global_class_index_->by_name.find(p_name);
	return found == global_class_index_->by_name.end() ? nullptr : &(*global_classes_)[found->second];
}

const ScriptClassInfo *Snapshot::script_class(base::FileId p_path) const {
	const auto found = script_classes_->by_path.find(p_path);
	return found == script_classes_->by_path.end() ? nullptr : &found->second;
}

const ResourceInfo *Snapshot::resource(base::FileId p_path) const {
	const auto found = resources_->by_path.find(p_path);
	return found == resources_->by_path.end() ? nullptr : &found->second;
}

base::FileId Snapshot::uid_path(std::string_view p_uid) const {
	const auto found = uids_->paths.find(p_uid);
	return found == uids_->paths.end() ? base::FileId() : found->second;
}

const std::map<std::string, base::FileId, std::less<>> &Snapshot::uids() const {
	return uids_->paths;
}

std::shared_ptr<const scene::SceneModel> Snapshot::scene_model(const scene::SceneKey &p_key) const {
	const auto found = scene_models_->by_key.find(p_key);
	return found == scene_models_->by_key.end() ? nullptr : found->second;
}

std::shared_ptr<const Snapshot> Snapshot::with_files(const base::PathTable &p_paths, uint64_t p_revision, View p_view, std::vector<FileEntry> p_files) const {
	SnapshotBuilder builder(p_paths, *this, p_revision, p_view);
	for (FileEntry &entry : p_files) {
		builder.set_file(std::move(entry));
	}
	return builder.build();
}

// Everything the snapshot reaches, its texts and the engine's table included,
// though other snapshots may share any of it.
size_t Snapshot::heap_bytes() const {
	size_t bytes = sizeof(Files) + files_->order.capacity() * sizeof(base::FileId) + files_->entries.capacity() * sizeof(files_->entries[0]);
	for (const std::shared_ptr<const FileEntry> &entry : files_->entries) {
		if (entry) {
			bytes += sizeof(FileEntry) + (entry->text ? sizeof(base::SourceText) + entry->text->heap_bytes() : 0);
		}
	}
	bytes += sizeof(ProjectSettings) + settings_->input_actions.capacity() * sizeof(std::string) + settings_->autoloads.capacity() * sizeof(Autoload);
	for (const std::string &action : settings_->input_actions) {
		bytes += heap_of(action);
	}
	bytes += sizeof(*global_classes_) + global_classes_->capacity() * sizeof(GlobalClass);
	for (const GlobalClass &global : *global_classes_) {
		bytes += heap_of(global.language) + heap_of(global.base) + heap_of(global.icon);
	}
	bytes += sizeof(GlobalClassIndex) + hash_map_heap(global_class_index_->by_name);
	bytes += sizeof(ScriptClasses) + hash_map_heap(script_classes_->by_path);
	for (const auto &info : script_classes_->by_path) {
		bytes += heap_of(info.second.native_base);
	}
	bytes += sizeof(Resources) + hash_map_heap(resources_->by_path);
	for (const auto &info : resources_->by_path) {
		bytes += heap_of(info.second.type) + heap_of(info.second.script_class);
	}
	// A tree node: three pointers and a color beside each entry.
	bytes += sizeof(Uids) + uids_->paths.size() * (sizeof(std::pair<const std::string, base::FileId>) + 4 * sizeof(void *));
	for (const auto &uid : uids_->paths) {
		bytes += heap_of(uid.first);
	}
	bytes += sizeof(SceneModels) + hash_map_heap(scene_models_->by_key);
	for (const auto &model : scene_models_->by_key) {
		bytes += heap_of(model.first.embedded) + sizeof(scene::SceneModel) + model.second->heap_bytes();
	}
	return bytes + sizeof(EngineApiTable) + engine_->heap_bytes();
}

struct SnapshotBuilder::Pending {
	std::shared_ptr<Snapshot::Files> files;
	// Whether files came or went, so that the order is made again.
	bool reorder = false;
	std::shared_ptr<Snapshot::ScriptClasses> script_classes;
	std::shared_ptr<Snapshot::Resources> resources;
	std::shared_ptr<Snapshot::Uids> uids;
	std::shared_ptr<Snapshot::SceneModels> scene_models;
};

SnapshotBuilder::SnapshotBuilder(const base::PathTable &p_paths, uint64_t p_revision, Snapshot::View p_view, std::shared_ptr<const EngineApiTable> p_engine) :
		paths_(&p_paths), snapshot_(new Snapshot()), pending_(std::make_unique<Pending>()) {
	snapshot_->revision_ = p_revision;
	snapshot_->view_ = p_view;
	snapshot_->files_ = std::make_shared<const Snapshot::Files>();
	snapshot_->settings_ = std::make_shared<const ProjectSettings>();
	snapshot_->global_classes_ = std::make_shared<const std::vector<GlobalClass>>();
	snapshot_->global_class_index_ = std::make_shared<const Snapshot::GlobalClassIndex>();
	snapshot_->script_classes_ = std::make_shared<const Snapshot::ScriptClasses>();
	snapshot_->resources_ = std::make_shared<const Snapshot::Resources>();
	snapshot_->uids_ = std::make_shared<const Snapshot::Uids>();
	snapshot_->scene_models_ = std::make_shared<const Snapshot::SceneModels>();
	snapshot_->engine_ = std::move(p_engine);
}

SnapshotBuilder::SnapshotBuilder(const base::PathTable &p_paths, const Snapshot &p_from, uint64_t p_revision, Snapshot::View p_view) :
		paths_(&p_paths), snapshot_(new Snapshot(p_from)), pending_(std::make_unique<Pending>()) {
	snapshot_->revision_ = p_revision;
	snapshot_->view_ = p_view;
}

SnapshotBuilder::~SnapshotBuilder() = default;

void SnapshotBuilder::set_file(FileEntry p_entry) {
	Snapshot::Files &files = own(pending_->files, snapshot_->files_);
	const uint32_t index = p_entry.path.index();
	if (index >= files.entries.size()) {
		files.entries.resize(index + 1);
	}
	if (!files.entries[index]) {
		pending_->reorder = true;
	}
	files.entries[index] = std::make_shared<const FileEntry>(std::move(p_entry));
}

void SnapshotBuilder::remove_file(base::FileId p_path) {
	const Snapshot::Files &current = pending_->files ? *pending_->files : *snapshot_->files_;
	const uint32_t index = p_path.index();
	if (index < current.entries.size() && current.entries[index]) {
		own(pending_->files, snapshot_->files_).entries[index] = nullptr;
		pending_->reorder = true;
	}
}

void SnapshotBuilder::set_settings(ProjectSettings p_settings) {
	snapshot_->settings_ = std::make_shared<const ProjectSettings>(std::move(p_settings));
}

void SnapshotBuilder::set_global_classes(std::vector<GlobalClass> p_classes) {
	std::stable_sort(p_classes.begin(), p_classes.end(), [this](const GlobalClass &p_a, const GlobalClass &p_b) {
		return paths_->text(p_a.path) < paths_->text(p_b.path);
	});
	auto index = std::make_shared<Snapshot::GlobalClassIndex>();
	for (uint32_t i = 0; i < p_classes.size(); i++) {
		index->by_name.emplace(p_classes[i].name, i);
	}
	snapshot_->global_classes_ = std::make_shared<const std::vector<GlobalClass>>(std::move(p_classes));
	snapshot_->global_class_index_ = std::move(index);
}

void SnapshotBuilder::set_script_class(ScriptClassInfo p_info) {
	own(pending_->script_classes, snapshot_->script_classes_).by_path[p_info.path] = std::move(p_info);
}

void SnapshotBuilder::set_resource(base::FileId p_path, ResourceInfo p_info) {
	own(pending_->resources, snapshot_->resources_).by_path[p_path] = std::move(p_info);
}

void SnapshotBuilder::set_uid(std::string p_uid, base::FileId p_path) {
	own(pending_->uids, snapshot_->uids_).paths[std::move(p_uid)] = p_path;
}

void SnapshotBuilder::set_scene_model(std::shared_ptr<const scene::SceneModel> p_model) {
	scene::SceneKey key = p_model->key;
	own(pending_->scene_models, snapshot_->scene_models_).by_key[std::move(key)] = std::move(p_model);
}

// Publishes what was set; the builder is spent.
std::shared_ptr<const Snapshot> SnapshotBuilder::build() {
	Pending &pending = *pending_;
	Snapshot &snapshot = *snapshot_;
	if (pending.files) {
		if (pending.reorder) {
			std::vector<base::FileId> &order = pending.files->order;
			order.clear();
			for (const std::shared_ptr<const FileEntry> &entry : pending.files->entries) {
				if (entry) {
					order.push_back(entry->path);
				}
			}
			std::sort(order.begin(), order.end(), [this](base::FileId p_a, base::FileId p_b) {
				return paths_->text(p_a) < paths_->text(p_b);
			});
		}
		snapshot.files_ = std::move(pending.files);
	}
	if (pending.script_classes) {
		snapshot.script_classes_ = std::move(pending.script_classes);
	}
	if (pending.resources) {
		snapshot.resources_ = std::move(pending.resources);
	}
	if (pending.uids) {
		snapshot.uids_ = std::move(pending.uids);
	}
	// A carried model is of its file's version in this snapshot: a model whose
	// file was replaced or removed is dropped, and the scene service reads or
	// requests the file's model for the new version.
	const auto current = [&snapshot](const scene::SceneModel &p_model) {
		const FileEntry *entry = snapshot.file(p_model.key.path);
		return entry && entry->fingerprint() == p_model.content;
	};
	const auto &carried = pending.scene_models ? pending.scene_models->by_key : snapshot.scene_models_->by_key;
	if (!std::all_of(carried.begin(), carried.end(), [&current](const auto &p_model) { return current(*p_model.second); })) {
		Snapshot::SceneModels &models = own(pending.scene_models, snapshot.scene_models_);
		for (auto it = models.by_key.begin(); it != models.by_key.end();) {
			if (current(*it->second)) {
				++it;
			} else {
				it = models.by_key.erase(it);
			}
		}
	}
	if (pending.scene_models) {
		snapshot.scene_models_ = std::move(pending.scene_models);
	}
	return std::move(snapshot_);
}

} // namespace petrichor::compiler::snapshot
