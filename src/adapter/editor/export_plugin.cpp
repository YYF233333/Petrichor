#include "adapter/editor/export_plugin.h"

#ifdef TOOLS_ENABLED
#include "adapter/text.h"

#include <godot_cpp/classes/editor_export_platform.hpp>

using namespace godot;

namespace petrichor {

void PetExportPlugin::_export_begin(const PackedStringArray &, bool p_is_debug, const String &, uint32_t) {
	debug = p_is_debug;
	scripts.clear();
	for (Built &script : build_project()) {
		const std::string path = utf8_of(script.path);
		scripts.emplace(path, std::move(script));
	}
}

// A script without a program is an error of the export, and the rest of the game goes out
// (spec §7.1.2). The editor's window shows the error; the command line prints it and ends with 0
// (docs/engine-facts.md), unless PetEditorPlugin::_exit_tree says otherwise.
void PetExportPlugin::_export_file(const String &p_path, const String &, const PackedStringArray &) {
	if (p_path.get_extension().to_lower() != "pet") {
		return;
	}
	Built &script = scripts[utf8_of(p_path)];
	if (script.artifact.empty() && script.errors.empty() && script.without.empty()) {
		script.without = "The build has not seen the script.";
	}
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
