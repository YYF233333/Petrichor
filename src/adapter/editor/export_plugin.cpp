#include "adapter/editor/export_plugin.h"

#ifdef TOOLS_ENABLED
#include "adapter/editor/editor_project.h"
#include "adapter/text.h"

using namespace godot;

namespace petrichor {

void PetExportPlugin::tell(EditorExportPlatform::ExportMessageType p_type, const std::vector<std::string> &p_texts) {
	for (const std::string &text : p_texts) {
		if (said.insert(text).second) {
			get_export_platform()->add_message(p_type, "Petrichor", godot_string(text));
		}
	}
}

// What was found in a scene or resource file. The file goes out all the same (spec §7.1.2).
void PetExportPlugin::tell_of(const std::string &p_path) {
	const auto found = checked.find(p_path);
	if (found == checked.end()) {
		return;
	}
	const CheckedFile &file = found->second;
	failed = failed || !file.reports.errors.empty();
	tell(EditorExportPlatform::EXPORT_MESSAGE_ERROR, file.reports.errors);
	tell(EditorExportPlatform::EXPORT_MESSAGE_WARNING, file.reports.warnings);
	tell(EditorExportPlatform::EXPORT_MESSAGE_INFO, file.reports.hints);
	list_gaps(file);
}

void PetExportPlugin::forget() {
	scripts.clear();
	checked.clear();
	said.clear();
}

void PetExportPlugin::_export_begin(const PackedStringArray &, bool p_is_debug, const String &, uint32_t) {
	debug = p_is_debug;
	forget();
	BuiltProject built = EditorProject::build_all(p_is_debug);
	for (Built &script : built.scripts) {
		const std::string path = utf8_of(script.path);
		scripts.emplace(path, std::move(script));
	}
	for (CheckedFile &file : built.files) {
		const std::string path = utf8_of(file.path);
		checked.emplace(path, std::move(file));
	}
	// Every game has the settings, and they come as no file of their own.
	tell_of(SETTINGS);
}

// A script without a program is an error of the export, and the rest of the game goes out
// (spec §7.1.2). The editor's window shows the error; the command line prints it and ends with 0
// (docs/engine-facts.md), unless PetEditorPlugin::_exit_tree says otherwise.
void PetExportPlugin::_export_file(const String &p_path, const String &, const PackedStringArray &) {
	const std::string path = utf8_of(p_path);
	if (p_path.get_extension().to_lower() != "pet") {
		tell_of(path);
		return;
	}
	const auto found = scripts.find(path);
	if (found == scripts.end()) {
		failed = true;
		// Do not export the source (editor/export/editor_export_platform.cpp:1534-1544; 6b1d992).
		skip();
		get_export_platform()->add_message(EditorExportPlatform::EXPORT_MESSAGE_ERROR, "Petrichor", vformat("Cannot export %s. The script was not built.", p_path));
		return;
	}
	const Built &script = found->second;
	tell(EditorExportPlatform::EXPORT_MESSAGE_WARNING, script.reports.warnings);
	tell(EditorExportPlatform::EXPORT_MESSAGE_INFO, script.reports.hints);
	const std::vector<uint8_t> made = for_game(script);
	// As GDScript puts its .gdc there: whoever loads the script gets this file.
	add_file(p_path + String("k"), packed(made), true);
	if (debug && !script.lines.empty()) {
		add_file(p_path + String("k.lines"), packed(script.lines), false);
	}
	if (script.artifact.empty()) {
		failed = true;
		const std::string why(made.begin() + (sizeof(NO_PROGRAM) - 1), made.end());
		get_export_platform()->add_message(EditorExportPlatform::EXPORT_MESSAGE_ERROR, "Petrichor", vformat("The exported game runs without the script %s, as it has no program: %s", p_path, godot_string(why)));
	}
}

} // namespace petrichor
#endif
