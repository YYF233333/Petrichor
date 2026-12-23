#pragma once

#ifdef TOOLS_ENABLED
#include "adapter/build.h"

#include <godot_cpp/classes/editor_export_plugin.hpp>

#include <map>
#include <string>

namespace petrichor {

// Puts the program of each script into an exported game in place of its source: the artifact
// that Lean admitted, and in a debug export its table of lines.
class PetExportPlugin : public godot::EditorExportPlugin {
	GDCLASS(PetExportPlugin, godot::EditorExportPlugin);

	std::map<std::string, Built> scripts; // By their paths, during an export.
	bool debug = false;
	bool failed = false;

protected:
	static void _bind_methods() {}

public:
	godot::String _get_name() const override { return "Petrichor"; }
	void _export_begin(const godot::PackedStringArray &p_features, bool p_is_debug, const godot::String &p_path, uint32_t p_flags) override;
	void _export_file(const godot::String &p_path, const godot::String &p_type, const godot::PackedStringArray &p_features) override;
	void _export_end() override { scripts.clear(); }

	// Whether an export since the start lacked the program of a script.
	bool has_failed() const { return failed; }
};

} // namespace petrichor
#endif
