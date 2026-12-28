#pragma once

#ifdef TOOLS_ENABLED
#include "adapter/editor/export_plugin.h"
#include "adapter/editor/pet_highlighter.h"

#include <godot_cpp/classes/editor_context_menu_plugin.hpp>
#include <godot_cpp/classes/editor_plugin.hpp>
#include <godot_cpp/classes/script.hpp>
#include <godot_cpp/variant/typed_dictionary.hpp>

namespace petrichor {

// What a .pet script has in the menu of its code beside the editor's own commands.
class PetCodeMenu : public godot::EditorContextMenuPlugin {
	GDCLASS(PetCodeMenu, godot::EditorContextMenuPlugin);

	static void format(const godot::Dictionary &p_data);

protected:
	static void _bind_methods() {}

public:
	void _get_menu_options(const godot::TypedDictionary<godot::StringName, godot::Variant> &p_data) override;
};

// What the editor tells of the project, for EditorProject, and what it asks before it runs
// it.
class PetEditorPlugin : public godot::EditorPlugin {
	GDCLASS(PetEditorPlugin, godot::EditorPlugin);

	godot::Ref<PetCodeMenu> code_menu;
	godot::Ref<PetHighlighter> highlighter;
	godot::Ref<PetExportPlugin> exporter;

	void files_changed();
	void scenes_changed();
	void extensions_changed();
	void script_closed(const godot::Ref<godot::Script> &p_script);

protected:
	static void _bind_methods() {}

public:
	void _enter_tree() override;
	void _exit_tree() override;
	// Before the editor runs the project (and with --build-solutions), writes every script's
	// artifact to artifact_path(), and reports each error. The run does not start with one, unless
	// it is a value that a scene still lacks, and the command does not succeed (write_artifacts).
	bool _build() override;
};

} // namespace petrichor
#endif
