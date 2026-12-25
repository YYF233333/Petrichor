#include "adapter/editor/project_files.h"

#ifdef TOOLS_ENABLED
#include "adapter/text.h"

#include <godot_cpp/classes/project_settings.hpp>

#include <algorithm>
#include <utility>

#ifdef _WIN32
#include <cwchar>
#define WIN32_LEAN_AND_MEAN
#ifndef NOMINMAX
#define NOMINMAX
#endif
#include <windows.h>
#else
#include <dirent.h>
#include <fcntl.h>
#include <sys/stat.h>
#endif

using namespace godot;

namespace petrichor {

namespace {

struct Entry {
	std::string name;
	bool directory = false;
	bool hidden = false; // Also one of which the system tells nothing, such as a link to nowhere.
	FileStat stat;
};

#ifdef _WIN32
// With the prefix that lifts MAX_PATH, as the engine's paths
// (drivers/windows/dir_access_windows.cpp:71-87; ed1daf0).
std::wstring native(std::string p_path) {
	std::replace(p_path.begin(), p_path.end(), '/', '\\');
	if (p_path.compare(0, 2, "\\\\") != 0) {
		p_path = "\\\\?\\" + p_path;
	}
	std::wstring wide(size_t(MultiByteToWideChar(CP_UTF8, 0, p_path.data(), int(p_path.size()), nullptr, 0)), L'\0');
	MultiByteToWideChar(CP_UTF8, 0, p_path.data(), int(p_path.size()), wide.data(), int(wide.size()));
	return wide;
}

FileStat stat_of(const FILETIME &p_time, DWORD p_high, DWORD p_low) {
	return { int64_t(uint64_t(p_time.dwHighDateTime) << 32 | p_time.dwLowDateTime), int64_t(uint64_t(p_high) << 32 | p_low) };
}
#else
FileStat stat_of(const struct stat &p_info) {
#ifdef __APPLE__
	const timespec &time = p_info.st_mtimespec;
#else
	const timespec &time = p_info.st_mtim;
#endif
	return { int64_t(time.tv_sec) * 1000000000 + time.tv_nsec, int64_t(p_info.st_size) };
}
#endif

// Hidden as the engine's directory listing tells: by the attribute on
// Windows, by a leading dot elsewhere, and on macOS by the flag too
// (drivers/windows/dir_access_windows.cpp:111, drivers/unix/dir_access_unix.cpp:688-690,
// platform/macos/dir_access_macos.mm:83-90; ed1daf0). None of a directory that cannot be read.
std::optional<std::vector<Entry>> entries(const std::string &p_directory) {
	std::vector<Entry> found;
#ifdef _WIN32
	WIN32_FIND_DATAW data;
	const HANDLE handle = FindFirstFileExW(native(p_directory + "*").c_str(), FindExInfoBasic, &data, FindExSearchNameMatch, nullptr, FIND_FIRST_EX_LARGE_FETCH);
	if (handle == INVALID_HANDLE_VALUE) {
		return std::nullopt;
	}
	do {
		const int length = int(wcslen(data.cFileName));
		std::string name(size_t(WideCharToMultiByte(CP_UTF8, 0, data.cFileName, length, nullptr, 0, nullptr, nullptr)), '\0');
		WideCharToMultiByte(CP_UTF8, 0, data.cFileName, length, name.data(), int(name.size()), nullptr, nullptr);
		found.push_back({ std::move(name), (data.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY) != 0, (data.dwFileAttributes & FILE_ATTRIBUTE_HIDDEN) != 0, stat_of(data.ftLastWriteTime, data.nFileSizeHigh, data.nFileSizeLow) });
	} while (FindNextFileW(handle, &data));
	FindClose(handle);
#else
	DIR *directory = opendir(p_directory.c_str());
	if (!directory) {
		return std::nullopt;
	}
	while (const dirent *each = readdir(directory)) {
		struct stat info;
		if (fstatat(dirfd(directory), each->d_name, &info, 0) == 0) {
			bool hidden = each->d_name[0] == '.';
#ifdef __APPLE__
			hidden = hidden || (info.st_flags & UF_HIDDEN) != 0;
#endif
			found.push_back({ each->d_name, S_ISDIR(info.st_mode) != 0, hidden, stat_of(info) });
		} else {
			found.push_back({ each->d_name, false, true, {} });
		}
	}
	closedir(directory);
#endif
	found.erase(std::remove_if(found.begin(), found.end(), [](const Entry &p_entry) { return p_entry.name == "." || p_entry.name == ".."; }), found.end());
	return found;
}

// As the editor's file system scans: it skips hidden entries, directories
// whose names begin with a dot, and directories with another project or a
// .gdignore file. The editor puts a .gdignore file in the project's data
// directory (editor/file_system/editor_file_system.cpp:1174-1185, 3488-3508,
// editor/file_system/editor_paths.cpp:269-279; ed1daf0). Not by extension:
// listing a directory costs no less, and any file added or removed needs the
// editor's scan.
void walk(const std::string &p_directory, const std::string &p_path, bool p_root, std::map<std::string, FileStat> &r_files, std::vector<std::string> &r_skipped) {
	const std::optional<std::vector<Entry>> found = entries(p_directory);
	const auto skips = [](const Entry &p_entry) { return !p_entry.directory && (p_entry.name == "project.godot" || p_entry.name == ".gdignore"); };
	if (!found || (!p_root && std::any_of(found->begin(), found->end(), skips))) {
		r_skipped.push_back(p_path);
		return;
	}
	for (const Entry &entry : *found) {
		const std::string path = p_path + entry.name + (entry.directory ? "/" : "");
		if (entry.hidden || (entry.directory && entry.name[0] == '.')) {
			r_skipped.push_back(path);
		} else if (entry.directory) {
			walk(p_directory + entry.name + "/", path, false, r_files, r_skipped);
		} else {
			r_files.emplace(path, entry.stat);
		}
	}
}

} // namespace

std::map<std::string, FileStat> walk_project(const std::string &p_root, std::vector<std::string> *r_skipped) {
	std::map<std::string, FileStat> files;
	std::vector<std::string> skipped;
	walk(p_root, "res://", true, files, skipped);
	if (r_skipped) {
		*r_skipped = std::move(skipped);
	}
	return files;
}

std::string project_directory() {
	const std::string path = utf8_of(ProjectSettings::get_singleton()->globalize_path("res://"));
	return path.back() == '/' ? path : path + "/";
}

std::optional<FileStat> file_stat(const std::string &p_path) {
	const std::string path = utf8_of(ProjectSettings::get_singleton()->globalize_path(godot_string(p_path)));
#ifdef _WIN32
	WIN32_FILE_ATTRIBUTE_DATA data;
	if (!GetFileAttributesExW(native(path).c_str(), GetFileExInfoStandard, &data)) {
		return std::nullopt;
	}
	return stat_of(data.ftLastWriteTime, data.nFileSizeHigh, data.nFileSizeLow);
#else
	struct stat info;
	if (stat(path.c_str(), &info) != 0) {
		return std::nullopt;
	}
	return stat_of(info);
#endif
}

} // namespace petrichor
#endif
