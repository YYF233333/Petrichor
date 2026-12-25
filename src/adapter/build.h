#pragma once

#include <godot_cpp/variant/packed_byte_array.hpp>
#include <godot_cpp/variant/string.hpp>

#ifdef TOOLS_ENABLED
#include <cstdint>
#include <string>
#include <vector>
#endif

namespace petrichor {

// Where the editor keeps the artifact of the script at `p_script`: in the
// project's cache, as a game run from the editor reads it. It keeps the whole
// name of the file, as an export does: x.pet and x.PET can be two scripts.
godot::String artifact_path(const godot::String &p_script);

// An artifact without a program carries the diagnostics for the game to show.
constexpr char NO_PROGRAM[] = "none\n";

#ifdef TOOLS_ENABLED

struct Built {
	godot::String path;
	std::vector<uint8_t> artifact;
	std::vector<uint8_t> lines; // The artifact's table of lines (exec/lines.h).
	std::vector<std::string> errors; // "path:line:column: message", or Lean's reason
	// The same form with the name for @warning_ignore behind it. A script with an artifact can
	// have them, and one without.
	std::vector<std::string> warnings;
	std::vector<std::string> hints;
};

std::vector<uint8_t> for_game(const Built &p_script);

// The bytes as the engine takes them.
godot::PackedByteArray packed(const std::vector<uint8_t> &p_bytes);

// Writes what a game loads for every script to artifact_path(). False with any error, after
// it has reported each. Warnings and hints are shown too, and are no failure (spec §7.1.2).
bool write_artifacts();

#endif

} // namespace petrichor
