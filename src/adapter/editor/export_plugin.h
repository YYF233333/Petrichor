#pragma once

#ifdef TOOLS_ENABLED
#include "adapter/build.h"

#include <godot_cpp/classes/editor_export_platform.hpp>
#include <godot_cpp/classes/editor_export_plugin.hpp>

#include <map>
#include <set>
#include <string>
#include <vector>

namespace petrichor {

// Puts the program of each script into an exported game in place of its source: the artifact
// that Lean admitted, and in a debug export its table of lines. Of each file that goes into
// the game it says what is wrong.
class PetExportPlugin : public godot::EditorExportPlugin {
	GDCLASS(PetExportPlugin, godot::EditorExportPlugin);

	// By their paths, during an export.
	std::map<std::string, Built> scripts;
	std::map<std::string, CheckedFile> checked;
	std::set<std::string> said; // Two scenes can use one animation.
	bool debug = false;
	bool failed = false;

	void tell(godot::EditorExportPlatform::ExportMessageType p_type, const std::vector<std::string> &p_texts);
	void tell_of(const std::string &p_path);
	void forget();

protected:
	static void _bind_methods() {}

public:
	godot::String _get_name() const override { return "Petrichor"; }
	void _export_begin(const godot::PackedStringArray &p_features, bool p_is_debug, const godot::String &p_path, uint32_t p_flags) override;
	void _export_file(const godot::String &p_path, const godot::String &p_type, const godot::PackedStringArray &p_features) override;
	void _export_end() override { forget(); }

	// Whether an export since the start lacked the program of a script, or had an error in another file.
	bool has_failed() const { return failed; }
};

} // namespace petrichor
#endif
