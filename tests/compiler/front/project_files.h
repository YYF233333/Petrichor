#pragma once

// A project of files, with everything that the front end asks about it, as the editor
// has it from the engine.

#include "compiler/project/state.h"
#include "front/transcript.h"

#include <filesystem>
#include <map>
#include <memory>
#include <optional>
#include <string>
#include <vector>

namespace petrichor::tests {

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

class ProjectFiles {
public:
	// `p_numbers` gives names, files and paths their numbers first, or null.
	explicit ProjectFiles(const std::filesystem::path &p_folder, const Transcript *p_numbers = nullptr);
	// `p_before` is another project, or null. The new one goes on with its tables of
	// numbers and takes over what it knows about the engine, whose classes take longer to
	// read than a small project. It need not outlive the call.
	ProjectFiles(const FileBytes &p_files, const ProjectFiles *p_before);

	// False if `p_numbers` could not be followed.
	bool numbered() const { return numbered_; }
	compiler::base::ProjectTables &tables() { return *tables_; }
	const compiler::project::State &state() const { return *state_; }
	const compiler::front::ProjectFacts &facts() const { return state_->facts(); }
	const compiler::outline::DeclFacts &decls() const { return state_->decls(); }

	// Everything there is an answer about. Of items it has only those of the prelude, of
	// which Front.FactsOk speaks. What paths lead to from the nodes of a class is in it only
	// with `p_items`, which know the bases of the classes. `r_waits` gets the first thing that
	// an answer lacks, without which the transcript is not whole.
	Transcript transcript(const compiler::front::Items *p_items = nullptr, std::optional<compiler::front::Missing> *r_waits = nullptr) const;

	// The members of a script in GDScript, read from its text (gdscript_members.h).
	const compiler::snapshot::ForeignMembers &members(compiler::base::FileId p_script) const;

private:
	// Puts the members of all scripts of other languages where the facts ask for them.
	void read_members(const FileBytes &p_files);

	std::shared_ptr<compiler::base::ProjectTables> tables_;
	compiler::snapshot::InputStore inputs_;
	bool numbered_ = true;
	std::unique_ptr<compiler::project::State> state_;
};

} // namespace petrichor::tests
