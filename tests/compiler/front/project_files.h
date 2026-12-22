#pragma once

// A project read from a folder, with everything that the front end asks about it, as the
// editor has it from the engine.

#include "compiler/front/project_facts.h"
#include "front/transcript.h"

#include <filesystem>
#include <memory>
#include <string>

namespace petrichor::tests {

struct ProjectOptions {
	// A file that a string in a script names by its `res://` path and that is not there is
	// taken to be there, and to be what its extension says, unless it is a script, of which
	// more would have to be known. For scripts that are kept without the rest of their
	// project.
	bool assume_files = false;
};

class ProjectFiles {
public:
	// `p_numbers` gives names, files and paths their numbers first, or null.
	explicit ProjectFiles(const std::filesystem::path &p_folder, ProjectOptions p_options = {}, const Transcript *p_numbers = nullptr);

	// False if `p_numbers` could not be followed.
	bool numbered() const { return numbered_; }
	compiler::base::ProjectTables &tables() { return *tables_; }
	const compiler::front::ProjectFacts &facts() const { return *facts_; }
	const compiler::outline::DeclFacts &decls() const { return *facts_->parts().decls; }
	size_t assumed() const { return assumed_; }

	// Everything there is an answer about. Of items it has only those of the prelude, of
	// which Front.FactsOk speaks.
	Transcript transcript() const;

private:
	std::unique_ptr<compiler::base::ProjectTables> tables_;
	std::shared_ptr<const compiler::snapshot::Snapshot> snapshot_;
	compiler::snapshot::InputStore inputs_;
	std::unique_ptr<compiler::front::ProjectFacts> facts_;
	bool numbered_ = true;
	size_t assumed_ = 0;
};

} // namespace petrichor::tests
