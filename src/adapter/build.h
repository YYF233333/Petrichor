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

// What is to be said of a file: "path:line:column: message", or Lean's reason.
struct Reports {
	std::vector<std::string> errors;
	// With the name of the warning behind it, which in a script is that for @warning_ignore.
	std::vector<std::string> warnings;
	std::vector<std::string> hints;
};

struct Built {
	godot::String path;
	std::vector<uint8_t> artifact;
	std::vector<uint8_t> lines; // The artifact's table of lines (exec/lines.h).
	Reports reports; // A script with an artifact can have warnings and hints, and one without.
};

constexpr char SETTINGS[] = "res://project.godot";

// A scene or a resource file, or the project's settings as res://project.godot. An error in
// one takes no artifact away.
struct CheckedFile {
	godot::String path;
	Reports reports;
	std::vector<std::string> gaps; // What was not checked in it, and why. None of it is an error.
	bool can_try = true; // Each error is a value that is still to be filled in (spec §7.1.2).
};

struct BuiltProject {
	std::vector<Built> scripts;
	std::vector<CheckedFile> files; // Those that were checked. Two can have the same report.
};

std::vector<uint8_t> for_game(const Built &p_script);

// Lists what was not checked in the file, for whoever runs the editor with --verbose.
void list_gaps(const CheckedFile &p_file);

// The bytes as the engine takes them.
godot::PackedByteArray packed(const std::vector<uint8_t> &p_bytes);

// Writes what a game loads for every script to artifact_path(), and reports what is wrong in
// scripts and scenes. Warnings and hints are shown too, and are no failure (spec §7.1.2). False
// for any error, but for one that an editor with a window lets the user try (CheckedFile::can_try).
bool write_artifacts();

#endif

} // namespace petrichor
