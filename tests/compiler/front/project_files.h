#pragma once

// A project of files, with everything that the front end asks about it, as the editor
// has it from the engine.

#include "compiler/project/state.h"
#include "front/transcript.h"

#include <filesystem>
#include <map>
#include <memory>
#include <string>
#include <vector>

namespace petrichor::tests {

struct ProjectOptions {
	// A file that a string in a script names by its `res://` path and that is not there is
	// taken to be there, and to be what its extension says, unless it is a script, of which
	// more would have to be known. For scripts that are kept without the rest of their
	// project.
	bool assume_files = false;
};

// The bytes of each file, by its path from the root of the project ("ui/main.tscn").
// Only those of .pet and .gd scripts, text scenes, text resources, uids and project.godot
// are read.
using FileBytes = std::map<std::string, std::string>;
FileBytes files_in(const std::filesystem::path &p_folder);

// Real projects, whose scripts were converted and are kept here. PETRICHOR_FRONT_PROJECTS has
// them with `;` between them: the folder with the scripts, and after a `=` that of the
// original, a submodule, for everything else. Its scenes, resources and settings then name
// the converted scripts. One that is not fetched is left out.
struct RealProject {
	std::string name;
	FileBytes files;
};
std::vector<RealProject> real_projects();

// `r_assumed` is null or gets how many files were taken to be there.
std::shared_ptr<const compiler::snapshot::Snapshot> snapshot_of(const FileBytes &p_files, compiler::base::ProjectTables &r_tables, ProjectOptions p_options = {}, size_t *r_assumed = nullptr);

class ProjectFiles {
public:
	// `p_numbers` gives names, files and paths their numbers first, or null.
	explicit ProjectFiles(const std::filesystem::path &p_folder, ProjectOptions p_options = {}, const Transcript *p_numbers = nullptr);
	// `p_before` is another project, or null. The new one goes on with its tables of
	// numbers and takes over what it knows about the engine, whose classes take longer to
	// read than a small project. It need not outlive the call.
	ProjectFiles(const FileBytes &p_files, const ProjectFiles *p_before, ProjectOptions p_options = {});

	// False if `p_numbers` could not be followed.
	bool numbered() const { return numbered_; }
	compiler::base::ProjectTables &tables() { return *tables_; }
	const compiler::project::State &state() const { return *state_; }
	const compiler::front::ProjectFacts &facts() const { return state_->facts(); }
	const compiler::outline::DeclFacts &decls() const { return state_->decls(); }
	size_t assumed() const { return assumed_; }

	// Everything there is an answer about. Of items it has only those of the prelude, of
	// which Front.FactsOk speaks. What paths lead to from the nodes of a class is in it only
	// with `p_items`, which know the bases of the classes.
	Transcript transcript(const compiler::front::Items *p_items = nullptr) const;

	// The members of a script in GDScript, read from its text (gdscript_members.h).
	const compiler::snapshot::ForeignMembers &members(compiler::base::FileId p_script) const;

private:
	// Puts the members of all scripts of other languages where the facts ask for them.
	void read_members(const FileBytes &p_files);

	std::shared_ptr<compiler::base::ProjectTables> tables_;
	compiler::snapshot::InputStore inputs_;
	bool numbered_ = true;
	size_t assumed_ = 0;
	std::unique_ptr<compiler::project::State> state_;
};

} // namespace petrichor::tests
