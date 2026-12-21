#pragma once

#include <godot_cpp/variant/string.hpp>

#ifdef TOOLS_ENABLED
#include <godot_cpp/classes/editor_plugin.hpp>

#include <cstdint>
#include <string>
#include <vector>
#endif

// A .pet script reaches the engine as the artifact that Lean makes of the
// front end's Core-E for it. The editor makes it in its own process; a game,
// run from the editor or exported, only loads what the editor made, so the
// Lean library and the front end ship with the editor alone.

namespace petrichor {

// Where the editor keeps the artifact of the script at `p_script`: in the
// project's cache, as a game run from the editor reads it.
godot::String artifact_path(const godot::String &p_script);

#ifdef TOOLS_ENABLED

struct Built {
	godot::String path;
	std::vector<uint8_t> artifact;
	std::vector<std::string> errors; // "path:line:column: message", or Lean's reason
};

// The project's .pet scripts through the front end and Lean, each reading the
// names of all; `p_only` keeps the one at that path.
std::vector<Built> build_scripts(const godot::String &p_only = godot::String());

// Before the editor runs the project (and with --build-solutions), writes
// every script's artifact to artifact_path(); with any error, it reports each
// and the run does not start.
class PetBuild : public godot::EditorPlugin {
	GDCLASS(PetBuild, godot::EditorPlugin);

protected:
	static void _bind_methods() {}

public:
	bool _build() override;
};

#endif

} // namespace petrichor
