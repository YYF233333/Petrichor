#include "adapter/build.h"

#ifdef TOOLS_ENABLED
#include "adapter/admit.h"
#include "adapter/editor/editor_project.h"
#include "adapter/editor/engine_classes.h"
#include "adapter/editor/project_files.h"
#include "adapter/text.h"
#include "compiler/first_step.h"

#include <godot_cpp/classes/dir_access.hpp>
#include <godot_cpp/classes/file_access.hpp>
#include <godot_cpp/classes/os.hpp>
#include <godot_cpp/variant/utility_functions.hpp>

#include <cstring>
#include <map>
#include <memory>
#include <mutex>
#endif

using namespace godot;

namespace petrichor {

String artifact_path(const String &p_script) {
	return "res://.godot/petrichor/" + p_script.trim_prefix("res://").get_basename() + ".petk";
}

#ifdef TOOLS_ENABLED

namespace {

// What the front end and Lean make of the project's scripts, as they are on the disk.
std::vector<Built> build_all(const std::map<std::string, FileStat> &p_files) {
	std::vector<compiler::ScriptSource> sources;
	for (const auto &[path, stat] : p_files) {
		const PackedByteArray bytes = FileAccess::get_file_as_bytes(godot_string(path));
		sources.push_back({ path, std::string(reinterpret_cast<const char *>(bytes.ptr()), size_t(bytes.size())) });
	}
	std::vector<Built> built;
	for (const compiler::ScriptCoreE &checked : compiler::core_e_of(engine_classes(), sources)) {
		Built script;
		script.path = godot_string(checked.path);
		script.errors = checked.errors;
		std::string why;
		if (script.errors.empty() && !admit_core_e(reinterpret_cast<const uint8_t *>(checked.core_e.data()), checked.core_e.size(), script.artifact, why)) {
			script.errors.push_back(checked.path + ": " + why);
		}
		built.push_back(std::move(script));
	}
	return built;
}

} // namespace

std::vector<Built> build_scripts(const String &p_only) {
	std::map<std::string, FileStat> scripts;
	for (const auto &[path, stat] : walk_project(project_directory())) {
		if (godot_string(path).get_extension() == "pet") {
			scripts.emplace(path, stat);
		}
	}
	// The editor loads one script after the other, and each needs the names of all.
	static std::mutex mutex;
	static std::map<std::string, FileStat> last_scripts;
	static std::vector<Built> last;
	std::lock_guard<std::mutex> lock(mutex);
	if (scripts != last_scripts) {
		last = build_all(scripts);
		last_scripts = std::move(scripts);
	}
	std::vector<Built> built;
	for (const Built &script : last) {
		if (p_only.is_empty() || script.path == p_only) {
			built.push_back(script);
		}
	}
	return built;
}

bool lean_builds() {
	static const bool chosen = OS::get_singleton()->get_environment("PETRICHOR_FRONT") == "lean";
	return chosen;
}

namespace {

// Writes it, or removes the file where there is nothing to write: a game must not find what
// an earlier build made of the script.
bool store(const String &p_path, const std::vector<uint8_t> &p_bytes) {
	if (p_bytes.empty()) {
		return !FileAccess::file_exists(p_path) || DirAccess::remove_absolute(p_path) == OK;
	}
	PackedByteArray bytes;
	bytes.resize(int64_t(p_bytes.size()));
	std::memcpy(bytes.ptrw(), p_bytes.data(), p_bytes.size());
	const Ref<FileAccess> file = FileAccess::open(p_path, FileAccess::WRITE);
	return file.is_valid() && file->store_buffer(bytes);
}

} // namespace

bool write_artifacts() {
	bool ok = true;
	EditorProject *project = lean_builds() ? EditorProject::get() : nullptr;
	if (lean_builds() && !project) {
		return false; // It has said why.
	}
	for (const Built &script : project ? project->build_all() : build_scripts()) {
		for (const std::string &error : script.errors) {
			UtilityFunctions::push_error(godot_string(error));
		}
		ok = ok && script.errors.empty();
		if (!script.without.empty()) {
			UtilityFunctions::push_error(vformat("%s does not run yet: %s", script.path, godot_string(script.without)));
		}
		const String path = artifact_path(script.path);
		DirAccess::make_dir_recursive_absolute(path.get_base_dir());
		if (!store(path, script.artifact) || !store(path + String(".lines"), script.lines)) {
			UtilityFunctions::push_error(vformat("%s: cannot write %s", script.path, path));
			ok = false;
		}
	}
	return ok;
}

#endif

} // namespace petrichor
