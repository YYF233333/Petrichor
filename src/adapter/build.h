#pragma once

#include <godot_cpp/variant/packed_byte_array.hpp>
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

// What a game loads for the script: its artifact, or NO_PROGRAM and then why there is none,
// which the game says when it loads the script.
constexpr char NO_PROGRAM[] = "none\n";
std::vector<uint8_t> for_game(const Built &p_script);

// Whether the checker in Lean makes the programs: with PETRICHOR_FRONT=lean in the
// environment. This goes with the front end in C++ (compiler/first_step.h).
bool lean_builds();

// The project's .pet scripts through the front end and Lean, each reading the
// names of all; `p_only` keeps the one at that path.
std::vector<Built> build_scripts(const godot::String &p_only = godot::String());

// What becomes of every script, by the front end that is chosen. Of the engine's main thread.
std::vector<Built> build_project();

// The bytes as the engine takes them.
godot::PackedByteArray packed(const std::vector<uint8_t> &p_bytes);

// Writes what a game loads for every script to artifact_path(). False with any error, after
// it has reported each.
bool write_artifacts();

#endif

} // namespace petrichor
