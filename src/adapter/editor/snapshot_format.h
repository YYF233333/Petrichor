#pragma once

// The parts of a project snapshot that both sides read and write as
// structures (tests/compare/format.md §1, §2): the manifest and the result of
// `pet check` in the editor that exported it. The editor library writes them
// (snapshot_export.cpp) and the comparison tool reads them, through this one
// file, which uses nothing of the engine. The raw inputs of the new pipeline
// (inputs/) have no structures here: the editor writes them field by field
// and only the tool reads them (tests/compare/format.md §5).
//
// A snapshot is a test and comparison input, not a stored format: nothing
// the user writes or reads, no compatibility between format numbers (a
// reader refuses another number; export again). Deleted with the old
// compiler (B9).

#include "adapter/editor/snapshot_json.h"

#include <cstdint>
#include <string>
#include <vector>

namespace petrichor::snapshot_io {

inline constexpr int64_t SNAPSHOT_FORMAT = 1;

// File names inside a snapshot's directory.
inline constexpr const char *MANIFEST_FILE = "manifest.json";
inline constexpr const char *CHECK_FILE = "check.json";
inline constexpr const char *FILES_DIR = "files"; // copied bytes, by path below res://
inline constexpr const char *PROJECT_API_DIR = "project_api";
inline constexpr const char *ENGINE_API_DIR = "engine_api";
inline constexpr const char *INPUTS_DIR = "inputs";

// One file of the editor's file system (EditorFileSystem, as
// SceneIndex::resource_files() walks it).
struct SnapshotFile {
	std::string path; // "res://…"
	std::string type; // EditorFileSystem::get_file_type(); "" when it has none
	// Where its bytes are, relative to the snapshot's directory
	// ("files/a/b.pet"); "" when they were not copied (tests/compare/format.md §1
	// says which kinds are).
	std::string copy;
	std::string sha256; // of its bytes, lower-case hex
	std::string import_sha256; // of "<path>.import" when there is one; ""
};

struct Manifest {
	int64_t format = SNAPSHOT_FORMAT;
	std::string build; // PETRICHOR_BUILD_ID of the library that exported it
	uint64_t compiler_id = 0; // compiler::compiler_id() of that library
	std::string godot; // Engine::get_version_info()["string"]
	std::string project; // the project's directory when exported, as written by the OS
	std::string exported_at; // UTC, "YYYY-MM-DDTHH:MM:SSZ"
	std::vector<SnapshotFile> files; // sorted by path
	// project_files({"pet"}), in the order build_project() compiles them
	// (src/adapter/editor/script_compiler.cpp:203-205).
	std::vector<std::string> pet_order;
	// Each kind of input the exporter left out or could only partly read
	// ("engine scene models: nodes only"), so that a reader knows the gap.
	std::vector<std::string> limits;
};

// One diagnostic as `pet check` collects it (build_project(false, true),
// script_compiler.cpp:201-246): the compiler's Diagnostic with `file` set,
// or a message the adapter made when a script compiled without errors but
// did not load (line 0).
struct CheckDiagnostic {
	std::string file;
	uint32_t begin = 0;
	uint32_t end = 0;
	int32_t line = 0;
	int32_t column = 0;
	std::string severity; // "error", "warning", "hint"
	std::string warning;
	std::string message;
	std::string scene;
	std::string node;
	bool runs = false;
};

// What `pet check` reported in the editor that exported the snapshot, run
// there before anything else was asked. Not its printed text: that comes from
// diagnostic_line(), private to pet_editor_plugin.cpp, and these fields hold
// all it prints.
struct GodotCheck {
	int64_t scripts = 0;
	int64_t scenes = 0;
	int64_t resources = 0;
	int64_t failed = 0;
	std::vector<CheckDiagnostic> diagnostics; // in build_project()'s order
};

std::string write_manifest(const Manifest &p_manifest);
bool read_manifest(const JsonValue &p_value, Manifest &r_manifest, JsonErrors &r_errors);
std::string write_check(const GodotCheck &p_check);
bool read_check(const JsonValue &p_value, GodotCheck &r_check, JsonErrors &r_errors);

// "res://a/b.pet" to "files/a/b.pet". Paths are kept as they are below
// res://, so that PETRICHOR_CORPUS_DIR may name a directory of snapshots
// (tests/compiler/base/support.h corpus_sources()).
std::string copy_path(const std::string &p_res_path);

} // namespace petrichor::snapshot_io
