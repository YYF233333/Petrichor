#include "adapter/build.h"

#ifdef TOOLS_ENABLED
#include "adapter/editor/editor_project.h"
#include "adapter/text.h"

#include <godot_cpp/classes/dir_access.hpp>
#include <godot_cpp/classes/file_access.hpp>
#include <godot_cpp/variant/utility_functions.hpp>

#include <cstring>
#endif

using namespace godot;

namespace petrichor {

String artifact_path(const String &p_script) {
	return "res://.godot/petrichor/" + p_script.trim_prefix("res://") + "k";
}

#ifdef TOOLS_ENABLED

namespace {

// Writes it, or removes the file where there is nothing to write: a game must not find what
// an earlier build wrote.
bool store(const String &p_path, const std::vector<uint8_t> &p_bytes) {
	if (p_bytes.empty()) {
		return !FileAccess::file_exists(p_path) || DirAccess::remove_absolute(p_path) == OK;
	}
	const Ref<FileAccess> file = FileAccess::open(p_path, FileAccess::WRITE);
	return file.is_valid() && file->store_buffer(packed(p_bytes));
}

} // namespace

std::vector<uint8_t> for_game(const Built &p_script) {
	if (!p_script.artifact.empty()) {
		return p_script.artifact;
	}
	std::string why = NO_PROGRAM;
	for (const std::string &error : p_script.errors) {
		why += (why.size() + 1 == sizeof(NO_PROGRAM) ? "" : "\n") + error;
	}
	return { why.begin(), why.end() };
}

PackedByteArray packed(const std::vector<uint8_t> &p_bytes) {
	PackedByteArray bytes;
	bytes.resize(int64_t(p_bytes.size()));
	if (!p_bytes.empty()) {
		std::memcpy(bytes.ptrw(), p_bytes.data(), p_bytes.size());
	}
	return bytes;
}

bool write_artifacts() {
	bool ok = true;
	for (const Built &script : EditorProject::build_all(true)) {
		for (const std::string &error : script.errors) {
			UtilityFunctions::push_error(godot_string(error));
		}
		// Hints too, for which the engine has no other place.
		for (const std::vector<std::string> *notices : { &script.warnings, &script.hints }) {
			for (const std::string &notice : *notices) {
				UtilityFunctions::push_warning(godot_string(notice));
			}
		}
		ok = ok && script.errors.empty();
		const String path = artifact_path(script.path);
		DirAccess::make_dir_recursive_absolute(path.get_base_dir());
		if (!store(path, for_game(script)) || !store(path + String(".lines"), script.lines)) {
			UtilityFunctions::push_error(vformat("%s: cannot write %s", script.path, path));
			ok = false;
		}
	}
	return ok;
}

#endif

} // namespace petrichor
