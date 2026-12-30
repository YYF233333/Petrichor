#include "adapter/editor/editor_plugin.h"

#ifdef TOOLS_ENABLED
#include "adapter/build.h"
#include "adapter/editor/editor_project.h"
#include "adapter/editor/engine_classes.h"
#include "adapter/editor/inspector.h"
#include "adapter/text.h"
#include "compiler/syntax/formatter.h"

#include <godot_cpp/classes/code_edit.hpp>
#include <godot_cpp/classes/editor_file_system.hpp>
#include <godot_cpp/classes/editor_interface.hpp>
#include <godot_cpp/classes/editor_toaster.hpp>
#include <godot_cpp/classes/editor_undo_redo_manager.hpp>
#include <godot_cpp/classes/gd_extension_manager.hpp>
#include <godot_cpp/classes/os.hpp>
#include <godot_cpp/classes/project_settings.hpp>
#include <godot_cpp/classes/scene_tree.hpp>
#include <godot_cpp/classes/script_editor.hpp>

using namespace godot;

namespace petrichor {

namespace base = compiler::base;
namespace syntax = compiler::syntax;

void PetCodeMenu::_get_menu_options(const TypedDictionary<StringName, Variant> &) {
	const Ref<Script> script = EditorInterface::get_singleton()->get_script_editor()->get_current_script();
	if (script.is_valid() && script->is_class("PetScript")) {
		add_context_menu_item("Format Script", callable_mp_static(&PetCodeMenu::format));
	}
}

// Edits only what differs, as one step to undo, so that carets, breakpoints and folds stay
// with their text.
void PetCodeMenu::format(const Dictionary &p_data) {
	CodeEdit *code = Object::cast_to<CodeEdit>(p_data.get("code_edit", Variant()));
	ERR_FAIL_NULL(code);
	const auto text = base::SourceText::make(utf8_of(code->get_text()));
	const syntax::FormatResult result = text ? syntax::format(*syntax::parse(base::FileId(), text)) : syntax::FormatResult{ false, "", "The script is too long." };
	if (!result.ok) {
		EditorInterface::get_singleton()->get_editor_toaster()->push_toast(godot_string(result.error), EditorToaster::SEVERITY_WARNING);
		return;
	}
	const std::string source(text->text());
	const std::vector<base::CheckedEdit> edits = syntax::format_edits(source, result.text);
	if (edits.empty()) {
		return; // An empty step would join the last one to those before it.
	}
	const base::LineTable lines(source);
	code->begin_complex_operation();
	for (auto edit = edits.rbegin(); edit != edits.rend(); ++edit) {
		const base::SourcePosition begin = lines.position(source, edit->begin);
		if (edit->end > edit->begin) {
			const base::SourcePosition end = lines.position(source, edit->end);
			code->remove_text(int32_t(begin.line) - 1, int32_t(begin.column) - 1, int32_t(end.line) - 1, int32_t(end.column) - 1);
		}
		if (!edit->new_text.empty()) {
			code->insert_text(godot_string(edit->new_text), int32_t(begin.line) - 1, int32_t(begin.column) - 1);
		}
	}
	code->merge_overlapping_carets();
	code->end_complex_operation();
}

void PetEditorPlugin::_enter_tree() {
	prepare_engine_classes();
	code_menu.instantiate();
	add_context_menu_plugin(EditorContextMenuPlugin::CONTEXT_SLOT_SCRIPT_EDITOR_CODE, code_menu);
	exporter.instantiate();
	add_export_plugin(exporter);
	add_undo_redo_inspector_hook_callback(callable_mp_static(&ScriptExports::container_edit));
	highlighter.instantiate();
	EditorInterface::get_singleton()->get_script_editor()->register_syntax_highlighter(highlighter);
	// editor/plugins/editor_plugin.cpp:284-289 (ed1daf0).
	connect("resource_saved", callable_mp(this, &PetEditorPlugin::files_changed).unbind(1));
	connect("scene_saved", callable_mp(this, &PetEditorPlugin::files_changed).unbind(1));
	// The editor scans the project when its window comes to the front again.
	EditorFileSystem *files = EditorInterface::get_singleton()->get_resource_filesystem();
	files->connect("filesystem_changed", callable_mp(this, &PetEditorPlugin::files_changed));
	files->connect("resources_reload", callable_mp(this, &PetEditorPlugin::files_changed).unbind(1));
	files->connect("script_classes_updated", callable_mp(this, &PetEditorPlugin::files_changed));
	// Such as the main scene and the autoloads.
	ProjectSettings::get_singleton()->connect("settings_changed", callable_mp(this, &PetEditorPlugin::files_changed));
	// Each action in a scene, its undo and its redo (editor/editor_undo_redo_manager.cpp:298,
	// 327, 380; ed1daf0). Saving is among them, and so is what comes to another tab.
	for (const char *signal : { "history_changed", "version_changed" }) {
		get_undo_redo()->connect(signal, callable_mp(this, &PetEditorPlugin::scenes_changed));
	}
	connect("scene_changed", callable_mp(this, &PetEditorPlugin::scenes_changed).unbind(1));
	connect("scene_closed", callable_mp(this, &PetEditorPlugin::scenes_changed).unbind(1));
	for (const char *signal : { "extension_loaded", "extension_unloading" }) {
		GDExtensionManager::get_singleton()->connect(signal, callable_mp(this, &PetEditorPlugin::extensions_changed).unbind(1));
	}
	EditorInterface::get_singleton()->get_script_editor()->connect("script_close", callable_mp(this, &PetEditorPlugin::script_closed));
}

void PetEditorPlugin::_exit_tree() {
	remove_undo_redo_inspector_hook_callback(callable_mp_static(&ScriptExports::container_edit));
	EditorInterface::get_singleton()->get_script_editor()->unregister_syntax_highlighter(highlighter);
	highlighter.unref();
	remove_context_menu_plugin(code_menu);
	code_menu.unref();
	remove_export_plugin(exporter);
	// An export from the command line ends with 0 whatever its messages say
	// (editor/editor_node.cpp:1478-1496; 6b1d992). A game with an error does not pass
	// for a good one there, although the spec promises no exit code (§7.1.2).
	if (exporter->has_failed()) {
		for (const String &arg : OS::get_singleton()->get_cmdline_args()) {
			if (arg.begins_with("--export-")) {
				get_tree()->quit(1);
				break;
			}
		}
	}
	exporter.unref();
}

void PetEditorPlugin::files_changed() {
	EditorProject::files_changed();
}

void PetEditorPlugin::scenes_changed() {
	EditorProject::scenes_changed();
}

void PetEditorPlugin::extensions_changed() {
	EditorProject::extensions_changed();
}

void PetEditorPlugin::script_closed(const Ref<Script> &p_script) {
	if (p_script.is_valid()) {
		EditorProject::closed(p_script->get_path());
	}
}

bool PetEditorPlugin::_build() {
	return write_artifacts();
}

} // namespace petrichor
#endif
