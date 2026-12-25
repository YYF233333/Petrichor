#include "adapter/build.h"

#ifdef TOOLS_ENABLED
#include "adapter/editor/editor_project.h"
#include "adapter/text.h"

#include <godot_cpp/classes/dir_access.hpp>
#include <godot_cpp/classes/file_access.hpp>
#include <godot_cpp/variant/utility_functions.hpp>

#include <cstring>
#include <set>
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
	for (const std::string &error : p_script.reports.errors) {
		why += (why.size() + 1 == sizeof(NO_PROGRAM) ? "" : "\n") + error;
	}
	return { why.begin(), why.end() };
}

void list_gaps(const CheckedFile &p_file) {
	if (p_file.gaps.empty()) {
		return;
	}
	UtilityFunctions::print_verbose(vformat("%s was not checked in full:", p_file.path));
	for (const std::string &gap : p_file.gaps) {
		UtilityFunctions::print_verbose(String("  ") + godot_string(gap));
	}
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
	const BuiltProject built = EditorProject::build_all(true);
	std::set<std::string> said; // Two scenes can use one animation.
	const auto show = [&](const Reports &p_reports) {
		for (const std::string &error : p_reports.errors) {
			if (said.insert(error).second) {
				UtilityFunctions::push_error(godot_string(error));
			}
		}
		// Hints too, for which the engine has no other place.
		for (const std::vector<std::string> *notices : { &p_reports.warnings, &p_reports.hints }) {
			for (const std::string &notice : *notices) {
				if (said.insert(notice).second) {
					UtilityFunctions::push_warning(godot_string(notice));
				}
			}
		}
	};
	bool ok = true;
	for (const Built &script : built.scripts) {
		show(script.reports);
		ok = ok && script.reports.errors.empty();
		const String path = artifact_path(script.path);
		DirAccess::make_dir_recursive_absolute(path.get_base_dir());
		if (!store(path, for_game(script)) || !store(path + String(".lines"), script.lines)) {
			UtilityFunctions::push_error(vformat("%s: cannot write %s", script.path, path));
			ok = false;
		}
	}
	bool sound = true;
	int64_t partly = 0;
	for (const CheckedFile &file : built.files) {
		show(file.reports);
		sound = sound && file.reports.errors.empty();
		partly += !file.gaps.empty();
		list_gaps(file);
	}
	if (!is_headless()) {
		return ok;
	}
	if (partly > 0) {
		UtilityFunctions::print(vformat("Scenes and resource files that Petrichor did not check in full: %d. Run with --verbose to see what and why.", partly));
	}
	return ok && sound;
}

#endif

} // namespace petrichor
