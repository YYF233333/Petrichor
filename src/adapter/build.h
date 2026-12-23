#pragma once

#include <godot_cpp/variant/string.hpp>

#ifdef TOOLS_ENABLED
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
	std::vector<uint8_t> lines; // The artifact's table of lines (exec/lines.h).
	std::vector<std::string> errors; // "path:line:column: message", or Lean's reason
	// Why a script without an error has no artifact: something that the checker, or Lean's
	// admission, does not do yet.
	std::string without;
};

// Whether the checker in Lean makes the programs: with PETRICHOR_FRONT=lean in the
// environment. This goes with the front end in C++ (compiler/first_step.h).
bool lean_builds();

// The project's .pet scripts through the front end and Lean, each reading the
// names of all; `p_only` keeps the one at that path.
std::vector<Built> build_scripts(const godot::String &p_only = godot::String());

// Writes every script's artifact to artifact_path(). False with any error, after it has
// reported each.
bool write_artifacts();

#endif

} // namespace petrichor
