#include "adapter/editor/editor_compat.h"

#include "adapter/editor/project_files.h"
#include "compiler/builtin_api.h"
#include "runtime/text.h"

#include <godot_cpp/classes/class_db_singleton.hpp>
#include <godot_cpp/classes/display_server.hpp>
#include <godot_cpp/classes/editor_interface.hpp>
#include <godot_cpp/classes/editor_settings.hpp>
#include <godot_cpp/classes/editor_undo_redo_manager.hpp>
#include <godot_cpp/classes/file_access.hpp>
#include <godot_cpp/classes/resource_loader.hpp>
#include <godot_cpp/classes/script_editor.hpp>
#include <godot_cpp/classes/shortcut.hpp>
#include <godot_cpp/classes/time.hpp>
#include <godot_cpp/classes/tree.hpp>
#include <godot_cpp/classes/undo_redo.hpp>
#include <godot_cpp/variant/utility_functions.hpp>

using namespace godot;

namespace petrichor::editor_compat {

using compiler::builtin::ENGINE_CAPS;

namespace {

Ref<Resource> loaded_resource(const String &p_path) {
	const Ref<Resource> loaded = ResourceLoader::get_singleton()->get_cached_ref(p_path);
	return loaded.is_valid() && !loaded->is_class("Script") && !loaded->is_class("PackedScene") ? loaded : Ref<Resource>();
}

Dictionary stored(const Ref<Resource> &p_resource) {
	Dictionary values;
	for (const Variant &each : p_resource->get_property_list()) {
		const Dictionary property = each;
		if (int64_t(property["usage"]) & PROPERTY_USAGE_STORAGE) {
			values[property["name"]] = p_resource->get(property["name"]);
		}
	}
	return values;
}

#if GODOT_VERSION_MINOR >= 6
bool saves(const Variant &p_value, const String &p_file, std::set<const Object *> &r_seen) {
	switch (p_value.get_type()) {
		case Variant::ARRAY:
			for (const Variant &each : Array(p_value)) {
				if (saves(each, p_file, r_seen)) {
					return true;
				}
			}
			return false;
		case Variant::DICTIONARY:
			return saves(Dictionary(p_value).keys(), p_file, r_seen) || saves(Dictionary(p_value).values(), p_file, r_seen);
		case Variant::OBJECT: {
			const Ref<Resource> resource = p_value;
			const String path = resource.is_valid() ? resource->get_path() : String();
			if ((path != p_file && !path.begins_with(p_file + String("::"))) || !r_seen.insert(resource.ptr()).second) {
				return false;
			}
			return EditorInterface::get_singleton()->is_object_edited(resource.ptr()) || saves(stored(resource), p_file, r_seen);
		}
		default:
			return false;
	}
}
#endif

// By the stored properties as var_to_str() writes them: the edited flag says
// only that saving writes the file, and set(), reading the file back and
// unfolding a group in the inspector raise it too (core/object/object.cpp:201,
// 1872, core/io/resource.cpp:255, 275, editor/editor_node.cpp:2449-2464;
// 6b1d992).
bool differs_from_file(const std::string &p_path) {
	const String path = to_godot(p_path);
	const Ref<Resource> loaded = loaded_resource(path);
	if (loaded.is_null()) {
		return false;
	}
	const std::optional<FileStat> stat = file_stat(p_path);
	const Ref<Resource> file = stat && stat->size > 0 ? ResourceLoader::get_singleton()->load(path, loaded->get_class(), ResourceLoader::CACHE_MODE_IGNORE) : Ref<Resource>();
	return file.is_null() || UtilityFunctions::var_to_str(stored(file)) != UtilityFunctions::var_to_str(stored(loaded));
}

} // namespace

PackedStringArray unsaved_scenes() {
#if GODOT_VERSION_MINOR >= 7
	return EditorInterface::get_singleton()->get_unsaved_scenes();
#else
	return {};
#endif
}

std::set<std::string> unsaved_files() {
	std::set<std::string> files;
#if GODOT_VERSION_MINOR >= 7
	EditorInterface *editor = EditorInterface::get_singleton();
	for (const PackedStringArray &paths : { editor->get_script_editor()->get_unsaved_files(), unsaved_scenes() }) {
		for (const String &path : paths) {
			if (path.begins_with("res://") && !path.contains("::")) {
				files.insert(to_utf8(path));
			}
		}
	}
#endif
	return files;
}

bool unsaved_files_unknown() {
	return !ENGINE_CAPS.lists_unsaved_files && DisplayServer::get_singleton()->get_name() != "headless";
}

bool edited_resource(const std::string &p_file) {
#if GODOT_VERSION_MINOR >= 6
	const String path = to_godot(p_file);
	const Ref<Resource> loaded = loaded_resource(path);
	std::set<const Object *> seen;
	return loaded.is_valid() && saves(loaded, path, seen) && differs_from_file(p_file);
#else
	return false;
#endif
}

// Before 4.6 the editor does not tell which resources it edited
// (editor/editor_interface.cpp:909; 4.6.3-stable), so a loaded one that
// differs from its file is saved first.
bool resource_needs_save(const std::string &p_file) {
	return ENGINE_CAPS.tracks_resource_edits ? edited_resource(p_file) : differs_from_file(p_file);
}

UnsavedFiles::UnsavedFiles() :
		unknown(unsaved_files_unknown()), scenes(unknown ? EditorInterface::get_singleton()->get_open_scenes() : unsaved_scenes()) {}

std::optional<bool> UnsavedFiles::has(const std::string &p_file) const {
	const String path = to_godot(p_file);
	if (unknown && (scenes.has(path) || (!ENGINE_CAPS.tracks_resource_edits && loaded_resource(path).is_valid()))) {
		return std::nullopt;
	}
	return scenes.has(path) || edited_resource(p_file);
}

std::optional<bool> SceneSaves::unsaved(const std::string &p_scene) {
	if (!ENGINE_CAPS.lists_unsaved_files) {
		return std::nullopt;
	}
	return unsaved_scenes().has(to_godot(p_scene));
}

SceneSaves::Action SceneSaves::prepare(const std::string &p_scene) {
	const std::optional<bool> dirty = unsaved(p_scene);
	if (dirty == false) {
		return Action::Skip;
	}
	if (!saving.insert(p_scene).second) {
		return dirty ? Action::Failed : Action::Skip;
	}
	if (!dirty && FileAccess::open(to_godot(p_scene), FileAccess::READ_WRITE).is_null()) {
		return Action::Failed;
	}
	return Action::Save;
}

// Before 4.7 the editor tells neither which scenes are unsaved nor whether a
// save failed (editor/editor_node.cpp:1996-2021; 4.4.1-stable): a scene that
// may have edits is saved, failing if its file did not change, and the version
// of its history then tells whether reloading it would lose edits
// (keep_open(), editor/editor_undo_redo_manager.cpp:371-384; 4.4.1-stable).
bool SceneSaves::save(const std::string &p_scene, EditorUndoRedoManager *p_undo) {
	EditorInterface *editor = EditorInterface::get_singleton();
	const String path = to_godot(p_scene);
	const uint64_t since = ENGINE_CAPS.lists_unsaved_files ? 0 : uint64_t(Time::get_singleton()->get_unix_time_from_system());
	editor->save_scene_as(path, false);
	if (!ENGINE_CAPS.lists_unsaved_files) {
		if (FileAccess::get_modified_time(path) < since) {
			return false;
		}
		const int32_t id = p_undo->get_object_history_id(editor->get_edited_scene_root());
		history[p_scene] = { id, p_undo->get_history_undo_redo(id)->get_version() };
	}
	return true;
}

bool SceneSaves::keep_open(const std::string &p_scene, const PackedStringArray &p_unsaved, EditorUndoRedoManager *p_undo) {
	if (ENGINE_CAPS.lists_unsaved_files) {
		return p_unsaved.has(to_godot(p_scene));
	}
	const std::map<std::string, std::pair<int32_t, uint64_t>>::iterator saved = history.find(p_scene);
	const bool keep = unsaved_files_unknown() && (saved == history.end() || p_undo->get_history_undo_redo(saved->second.first)->get_version() != saved->second.second);
	if (saved != history.end()) {
		history.erase(saved);
	}
	if (keep) {
		stale.insert(p_scene);
		ERR_PRINT(vformat("%s shows what changed on disk, and Godot before 4.7 does not tell whether reloading it would lose unsaved changes.", to_godot(p_scene)));
	}
	return keep;
}

void SceneSaves::reloading(const std::string &p_scene) {
	if (!ENGINE_CAPS.lists_unsaved_files) {
		stale.insert(p_scene);
	}
}

bool read_cached_resource(const std::string &p_file) {
	if (file_empty(p_file)) {
		return false;
	}
	const String path = to_godot(p_file);
	ResourceLoader *loader = ResourceLoader::get_singleton();
	const Ref<Resource> cached = loader->get_cached_ref(path);
	if (cached.is_null()) {
		return true;
	}
	const Ref<Resource> fresh = loader->load(path, cached->get_class(), ResourceLoader::CACHE_MODE_IGNORE);
	if (fresh.is_null()) {
		return false;
	}
#if GODOT_VERSION_MINOR >= 7
	cached->copy_from_resource(fresh);
#else
	loader->load(path, cached->get_class(), ResourceLoader::CACHE_MODE_REPLACE);
#endif
	return true;
}

void add_shortcut(const char *p_setting, const Ref<Shortcut> &p_shortcut) {
	if (ClassDBSingleton::get_singleton()->class_has_method("EditorSettings", "add_shortcut")) {
		EditorInterface::get_singleton()->get_editor_settings()->call("add_shortcut", p_setting, p_shortcut);
	}
}

RID drawing_canvas(const Tree *p_tree) {
#if GODOT_VERSION_MINOR >= 7
	return p_tree->get_custom_drawing_canvas_item();
#else
	return p_tree->get_canvas_item();
#endif
}

ScriptLanguageExtension::CodeCompletionKind keyword_kind() {
#if GODOT_VERSION_MINOR >= 7
	return ScriptLanguageExtension::CODE_COMPLETION_KIND_KEYWORD;
#else
	return ScriptLanguageExtension::CODE_COMPLETION_KIND_PLAIN_TEXT;
#endif
}

} // namespace petrichor::editor_compat
