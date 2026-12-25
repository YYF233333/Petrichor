#pragma once

#include <cstdint>
#include <map>
#include <optional>
#include <string>
#include <vector>

namespace petrichor {

// When a file last changed, in the file system's precision, and its size.
// Not the engine's modified time, which keeps whole seconds
// (drivers/windows/file_access_windows.cpp:445-450, drivers/unix/file_access_unix.cpp:374; 6b1d992).
struct FileStat {
	int64_t time = 0;
	int64_t size = 0;

	bool operator==(const FileStat &p_other) const { return time == p_other.time && size == p_other.size; }
	bool operator!=(const FileStat &p_other) const { return !(*this == p_other); }
};

// The project's files by res:// path, as the editor's file system sees them:
// without hidden entries, other projects and directories with a .gdignore
// file. It calls nothing of the engine, so a thread may walk them. What it passes over goes to
// `r_skipped`, a directory with a "/" at its end: a file in there can be loaded all the same.
std::map<std::string, FileStat> walk_project(const std::string &p_root, std::vector<std::string> *r_skipped = nullptr);
// The project's directory in UTF-8, with a "/" at its end, for walk_project().
std::string project_directory();
// Of the file at a path of the engine's; nullopt if there is none.
std::optional<FileStat> file_stat(const std::string &p_path);

} // namespace petrichor
