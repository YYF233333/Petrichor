#pragma once

// Changes to the files of a project, such as somebody makes who works on it, at random:
// what is said of a project has to be right however it came about.

#include "front/project_files.h"

#include <map>
#include <random>
#include <string>
#include <vector>

namespace petrichor::tests {

class Edits {
public:
	Edits(FileBytes p_files, uint64_t p_seed);

	const FileBytes &files() const { return files_; }
	// Makes one to three changes, and says which.
	std::string step();

private:
	size_t below(size_t p_count) { return size_t(random_() % p_count); }
	// The path of a file whose name ends with this, or an empty one.
	std::string any(const std::string &p_extension);
	void put(const std::string &p_path, std::string p_text);

	std::string change();
	std::string change_token(const std::string &p_path);
	std::string change_name(const std::string &p_path);
	std::string change_line(const std::string &p_path);
	std::string change_bases(const std::string &p_path);
	std::string change_files();
	std::string change_autoloads();
	std::string change_resource();

	FileBytes files_;
	std::mt19937_64 random_;
	// Every text that a path has had, so that an edit can be undone.
	std::map<std::string, std::vector<std::string>> before_;
	// The tokens of the scripts at the start, one for each time that it stands there, and
	// the names among them.
	std::vector<std::string> tokens_;
	std::vector<std::string> names_;
	int copies_ = 0;
};

// A report with its places, on one line.
std::string shown(const compiler::base::Diagnostic &p_report, const compiler::base::ProjectTables &p_tables);

} // namespace petrichor::tests
