#pragma once

#include <godot_cpp/classes/script_language_extension.hpp>
#include <godot_cpp/variant/packed_string_array.hpp>

#include <map>
#include <optional>
#include <set>
#include <string>
#include <utility>

namespace godot {
class EditorUndoRedoManager;
class Shortcut;
class Tree;
} // namespace godot

namespace petrichor::editor_compat {

godot::PackedStringArray unsaved_scenes();
std::set<std::string> unsaved_files();
bool unsaved_files_unknown();
bool edited_resource(const std::string &p_file);
bool resource_needs_save(const std::string &p_file);
bool read_cached_resource(const std::string &p_file);

class UnsavedFiles {
	bool unknown;
	godot::PackedStringArray scenes;

public:
	UnsavedFiles();
	std::optional<bool> has(const std::string &p_file) const;
};

class SceneSaves {
	std::map<std::string, std::pair<int32_t, uint64_t>> history;
	std::set<std::string> saving;
	std::set<std::string> stale;

public:
	enum class Action {
		Skip,
		Save,
		Failed,
	};

	static std::optional<bool> unsaved(const std::string &p_scene);
	bool is_stale(const std::string &p_scene) const { return stale.count(p_scene) != 0; }
	void seen(const std::string &p_scene) { stale.erase(p_scene); }
	void clear() { saving.clear(); }
	Action prepare(const std::string &p_scene);
	bool save(const std::string &p_scene, godot::EditorUndoRedoManager *p_undo);
	bool keep_open(const std::string &p_scene, const godot::PackedStringArray &p_unsaved, godot::EditorUndoRedoManager *p_undo);
	void reloading(const std::string &p_scene);
};

void add_shortcut(const char *p_setting, const godot::Ref<godot::Shortcut> &p_shortcut);
godot::RID drawing_canvas(const godot::Tree *p_tree);
godot::ScriptLanguageExtension::CodeCompletionKind keyword_kind();

} // namespace petrichor::editor_compat
