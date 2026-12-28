#include "compiler/names/name_facts.h"

#include <string>

namespace petrichor::compiler::names {

using snapshot::FileKind;

namespace {

constexpr std::string_view PROJECT = "res://";

bool is_foreign_script(FileKind p_kind) {
	return p_kind == FileKind::GDScript || p_kind == FileKind::CSharp || p_kind == FileKind::OtherScript;
}

// `p_path` from the folder `p_folder`, which ends with a slash, without `.` and `..`.
// Empty where it leads out of the project.
std::string joined(std::string_view p_folder, std::string_view p_path) {
	const bool whole = p_path.substr(0, PROJECT.size()) == PROJECT;
	std::string folder(whole ? PROJECT : p_folder);
	std::string_view rest = whole ? p_path.substr(PROJECT.size()) : p_path;
	while (!rest.empty()) {
		const size_t slash = rest.find('/');
		const std::string_view part = rest.substr(0, slash);
		const bool last = slash == std::string_view::npos;
		rest = last ? std::string_view() : rest.substr(slash + 1);
		if (part == "..") {
			if (folder.size() == PROJECT.size()) {
				return std::string();
			}
			folder.erase(folder.rfind('/', folder.size() - 2) + 1);
		} else if (!part.empty() && part != ".") {
			folder += part;
			if (!last) {
				folder += '/';
			}
		}
	}
	return folder;
}

} // namespace

bool is_script(FileKind p_kind) {
	return p_kind == FileKind::Script || is_foreign_script(p_kind);
}

std::vector<OutsideName> outside_names(const snapshot::Snapshot &p_snapshot) {
	std::vector<OutsideName> names;
	for (const auto &autoload : p_snapshot.settings().autoloads) {
		if (autoload.singleton) {
			names.push_back({ autoload.name, true });
		}
	}
	for (const base::FileId path : p_snapshot.files()) {
		const snapshot::ScriptClassInfo *info = p_snapshot.script_class(path);
		if (info && info->global_name.is_valid() && is_foreign_script(p_snapshot.file(path)->kind)) {
			names.push_back({ info->global_name, false });
		}
	}
	return names;
}

std::optional<uint32_t> find_file(const base::ProjectTables &p_tables, const snapshot::Snapshot &p_snapshot, std::optional<uint32_t> p_within, std::string_view p_path) {
	if (p_path.substr(0, 6) == "uid://") {
		const base::FileId file = p_snapshot.uid_path(p_path);
		return file.is_valid() ? std::optional<uint32_t>(file.index()) : std::nullopt;
	}
	std::string_view folder = PROJECT;
	if (p_within) {
		const std::string_view from = p_tables.paths.text(p_tables.paths.at(*p_within));
		folder = from.substr(0, from.rfind('/') + 1);
	}
	const base::FileId file = p_tables.paths.find(joined(folder, p_path));
	return file.is_valid() ? std::optional<uint32_t>(file.index()) : std::nullopt;
}

} // namespace petrichor::compiler::names
