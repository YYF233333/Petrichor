#pragma once

#include "compiler/snapshot/snapshot.h"

#include <cstdint>
#include <filesystem>
#include <map>
#include <memory>
#include <string>
#include <vector>

namespace petrichor::tests {

std::vector<uint8_t> file_bytes(const std::filesystem::path &p_path);

// The bytes of each file, by its path from the root of the project ("ui/main.tscn").
// Only those of .pet and .gd scripts, text scenes, text resources, uids and project.godot
// are read.
using FileBytes = std::map<std::string, std::string>;
FileBytes files_in(const std::filesystem::path &p_folder);

// Real projects in the folders that PETRICHOR_FRONT_PROJECTS has with `;` between them, as
// tests/compiler/real_projects.py prepares them for the editor too.
struct RealProject {
	std::string name;
	FileBytes files; // Empty without a script or a folder, which a test has to refuse.
};
std::vector<RealProject> real_projects();

std::shared_ptr<const compiler::snapshot::Snapshot> snapshot_of(const FileBytes &p_files, compiler::base::ProjectTables &r_tables);

} // namespace petrichor::tests
