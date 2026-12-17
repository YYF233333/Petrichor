// getenv() reads the probe's variables in the child, without the warning MSVC
// gives in favour of its own _dupenv_s().
#define _CRT_SECURE_NO_WARNINGS

#include "stack/probe.h"

#include "compiler/base/stack.h"
#include "doctest.h"
#include "stack/workloads.h"

#include <algorithm>
#include <cerrno>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <sstream>
#include <system_error>
#include <utility>

#ifdef _WIN32
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#ifndef NOMINMAX
#define NOMINMAX
#endif
#include <windows.h>
#else
#include <fcntl.h>
#include <spawn.h>
#include <sys/wait.h>
#include <unistd.h>
#ifdef __APPLE__
#include <mach-o/dyld.h>
#endif
extern char **environ;
#endif

namespace petrichor::tests::stack {

namespace {

constexpr const char *WORKLOAD_VARIABLE = "PETRICHOR_STACK_PROBE";
constexpr const char *BYTES_VARIABLE = "PETRICHOR_STACK_PROBE_BYTES";
constexpr const char *MARKER_VARIABLE = "PETRICHOR_STACK_PROBE_MARKER";
// Relative, so that the child, which starts in this process's working
// directory, finds the same files.
constexpr const char *DIRECTORY = "build/stack-probes";

using Variables = std::vector<std::pair<std::string, std::string>>;

std::string ran_line(const std::string &p_workload, size_t p_bytes) {
	return "stack probe ran " + p_workload + " " + std::to_string(p_bytes);
}

std::string text_of(const std::string &p_path) {
	std::ifstream file(p_path, std::ios::binary);
	std::stringstream text;
	text << file.rdbuf();
	return text.str();
}

#ifdef _WIN32

std::wstring widened(const std::string &p_text) {
	if (p_text.empty()) {
		return std::wstring();
	}
	const int size = MultiByteToWideChar(CP_UTF8, 0, p_text.data(), int(p_text.size()), nullptr, 0);
	std::wstring result(size_t(size), L'\0');
	MultiByteToWideChar(CP_UTF8, 0, p_text.data(), int(p_text.size()), result.data(), size);
	return result;
}

std::string narrowed(const std::wstring &p_text) {
	if (p_text.empty()) {
		return std::string();
	}
	const int size = WideCharToMultiByte(CP_UTF8, 0, p_text.data(), int(p_text.size()), nullptr, 0, nullptr, nullptr);
	std::string result(size_t(size), '\0');
	WideCharToMultiByte(CP_UTF8, 0, p_text.data(), int(p_text.size()), result.data(), size, nullptr, nullptr);
	return result;
}

// An entry's name; those of the current directory of each drive, as
// "=C:=C:\dir", start with "=".
std::wstring name_of(const std::wstring &p_entry) {
	return p_entry.substr(0, p_entry.find(L'=', 1));
}

int compared(const std::wstring &p_a, const std::wstring &p_b) {
	return CompareStringOrdinal(p_a.data(), int(p_a.size()), p_b.data(), int(p_b.size()), TRUE);
}

// This process's environment with `p_variables` set, as the block that
// CreateProcessW takes: sorted by name, without regard to case or locale
// ("Changing Environment Variables", Microsoft's Win32 documentation).
std::wstring environment_with(const Variables &p_variables) {
	std::vector<std::wstring> added;
	for (const auto &[name, value] : p_variables) {
		added.push_back(widened(name + "=" + value));
	}
	std::vector<std::wstring> entries = added;
	wchar_t *block = GetEnvironmentStringsW();
	for (const wchar_t *at = block; at && *at; at += wcslen(at) + 1) {
		const std::wstring entry(at);
		if (std::none_of(added.begin(), added.end(), [&](const std::wstring &p_added) { return compared(name_of(p_added), name_of(entry)) == CSTR_EQUAL; })) {
			entries.push_back(entry);
		}
	}
	if (block) {
		FreeEnvironmentStringsW(block);
	}
	std::stable_sort(entries.begin(), entries.end(), [](const std::wstring &p_a, const std::wstring &p_b) { return compared(name_of(p_a), name_of(p_b)) == CSTR_LESS_THAN; });
	std::wstring result;
	for (const std::wstring &entry : entries) {
		result += entry;
		result.push_back(L'\0');
	}
	result.push_back(L'\0');
	return result;
}

// Runs this program, filtered to the worker, with `p_variables` added to its
// environment and its output in `p_log`, and waits for it; `r_reason` says
// why when it could not be started.
void run_child(const Variables &p_variables, const std::string &p_log, int64_t &r_exit_code, std::string &r_reason) {
	const std::wstring program = widened(self_path());
	if (program.empty()) {
		r_reason = "this program's path is not known";
		return;
	}
	SECURITY_ATTRIBUTES inherited = { sizeof(SECURITY_ATTRIBUTES), nullptr, TRUE };
	const HANDLE log = CreateFileW(widened(p_log).c_str(), GENERIC_WRITE, FILE_SHARE_READ | FILE_SHARE_WRITE, &inherited, CREATE_ALWAYS, FILE_ATTRIBUTE_NORMAL, nullptr);
	if (log == INVALID_HANDLE_VALUE) {
		r_reason = "could not open the log: error " + std::to_string(GetLastError());
		return;
	}
	STARTUPINFOW startup = {};
	startup.cb = sizeof(startup);
	startup.dwFlags = STARTF_USESTDHANDLES;
	startup.hStdOutput = log;
	startup.hStdError = log;
	PROCESS_INFORMATION process = {};
	std::wstring command = L"\"" + program + L"\" \"--test-case=" + widened(WORKER_TEST_CASE) + L"\"";
	std::wstring environment = environment_with(p_variables);
	const BOOL started = CreateProcessW(program.c_str(), command.data(), nullptr, nullptr, TRUE, CREATE_UNICODE_ENVIRONMENT, environment.data(), nullptr, &startup, &process);
	const DWORD error = GetLastError();
	CloseHandle(log);
	if (!started) {
		r_reason = "could not start " + narrowed(program) + ": error " + std::to_string(error);
		return;
	}
	WaitForSingleObject(process.hProcess, INFINITE);
	DWORD code = 0;
	GetExitCodeProcess(process.hProcess, &code);
	CloseHandle(process.hThread);
	CloseHandle(process.hProcess);
	r_exit_code = int64_t(code);
}

#else

void run_child(const Variables &p_variables, const std::string &p_log, int64_t &r_exit_code, std::string &r_reason) {
	std::string program = self_path();
	if (program.empty()) {
		r_reason = "this program's path is not known";
		return;
	}
	std::vector<std::string> entries;
	for (const auto &[name, value] : p_variables) {
		entries.push_back(name + "=" + value);
	}
	for (char **at = environ; *at; at++) {
		const std::string entry(*at);
		const std::string name = entry.substr(0, entry.find('='));
		if (std::none_of(p_variables.begin(), p_variables.end(), [&](const auto &p_added) { return p_added.first == name; })) {
			entries.push_back(entry);
		}
	}
	std::vector<char *> environment;
	for (std::string &entry : entries) {
		environment.push_back(entry.data());
	}
	environment.push_back(nullptr);
	std::string filter = std::string("--test-case=") + WORKER_TEST_CASE;
	char *arguments[] = { program.data(), filter.data(), nullptr };
	posix_spawn_file_actions_t actions;
	posix_spawn_file_actions_init(&actions);
	posix_spawn_file_actions_addopen(&actions, STDOUT_FILENO, p_log.c_str(), O_WRONLY | O_CREAT | O_TRUNC, 0644);
	posix_spawn_file_actions_adddup2(&actions, STDOUT_FILENO, STDERR_FILENO);
	pid_t child = 0;
	const int error = posix_spawn(&child, program.c_str(), &actions, nullptr, arguments, environment.data());
	posix_spawn_file_actions_destroy(&actions);
	if (error != 0) {
		r_reason = "could not start " + program + ": " + std::strerror(error);
		return;
	}
	int status = 0;
	while (waitpid(child, &status, 0) == -1) {
		if (errno != EINTR) {
			r_reason = "could not wait for " + program + ": " + std::strerror(errno);
			return;
		}
	}
	r_exit_code = WIFSIGNALED(status) ? -int64_t(WTERMSIG(status)) : int64_t(WEXITSTATUS(status));
}

#endif

} // namespace

ProbeResult run_probe(const std::string &p_workload, size_t p_stack_bytes) {
	ProbeResult result;
	const std::string stem = std::string(DIRECTORY) + "/" + p_workload + "-" + std::to_string(p_stack_bytes);
	result.log = stem + ".log";
	const std::string marker = stem + ".marker";
	std::error_code error;
	std::filesystem::create_directories(DIRECTORY, error);
	std::filesystem::remove(marker, error);
	std::string reason;
	if (std::filesystem::exists(marker, error)) {
		// What an earlier probe left would read as this one finishing.
		reason = "could not remove " + marker;
	} else {
		const Variables variables = { { WORKLOAD_VARIABLE, p_workload }, { BYTES_VARIABLE, std::to_string(p_stack_bytes) }, { MARKER_VARIABLE, marker } };
		run_child(variables, result.log, result.exit_code, reason);
	}
	if (!reason.empty()) {
		std::ofstream(result.log, std::ios::binary) << "stack probe not started: " << reason << "\n";
		return result;
	}
	// The C runtime of Windows writes a line break to a file as "\r\n".
	const std::string log = text_of(result.log);
	const std::string ran = ran_line(p_workload, p_stack_bytes);
	if (log.find(ran + "\n") == std::string::npos && log.find(ran + "\r\n") == std::string::npos) {
		return result;
	}
	std::ifstream file(marker, std::ios::binary);
	if (!file) {
		result.outcome = ProbeResult::Outcome::Died;
		return result;
	}
	result.outcome = ProbeResult::Outcome::Finished;
	for (std::string line; std::getline(file, line);) {
		result.errors.push_back(line);
	}
	return result;
}

size_t required_stack(const std::string &p_workload, size_t p_low, size_t p_high, size_t p_step) {
	const auto finishes = [&](size_t p_bytes) { return run_probe(p_workload, p_bytes).outcome == ProbeResult::Outcome::Finished; };
	if (p_low > p_high || !finishes(p_high)) {
		return 0;
	}
	if (finishes(p_low)) {
		return p_low;
	}
	const size_t step = std::max<size_t>(p_step, 1);
	size_t dies = p_low;
	size_t finished = p_high;
	while (finished - dies > step) {
		const size_t middle = dies + std::max<size_t>((finished - dies) / 2 / step, 1) * step;
		(finishes(middle) ? finished : dies) = middle;
	}
	return finished;
}

std::string self_path() {
#ifdef _WIN32
	for (DWORD capacity = MAX_PATH; capacity <= 32768 * 2; capacity *= 2) {
		std::wstring path(capacity, L'\0');
		const DWORD size = GetModuleFileNameW(nullptr, path.data(), capacity);
		if (size == 0) {
			return std::string();
		}
		if (size < capacity) {
			path.resize(size);
			return narrowed(path);
		}
	}
	return std::string();
#elif defined(__APPLE__)
	uint32_t size = 0;
	_NSGetExecutablePath(nullptr, &size);
	std::string path(size, '\0');
	if (_NSGetExecutablePath(path.data(), &size) != 0) {
		return std::string();
	}
	path.resize(std::strlen(path.c_str()));
	return path;
#else
	for (size_t capacity = 256; capacity <= 65536; capacity *= 2) {
		std::string path(capacity, '\0');
		const ssize_t size = readlink("/proc/self/exe", path.data(), capacity);
		if (size < 0) {
			return std::string();
		}
		if (size_t(size) < capacity) {
			path.resize(size_t(size));
			return path;
		}
	}
	return std::string();
#endif
}

} // namespace petrichor::tests::stack

using namespace petrichor;
using namespace petrichor::tests::stack;

// The child's side of run_probe(). It writes the marker on the thread that
// waited for the compile, so the marker takes nothing of the probed stack.
TEST_CASE(WORKER_TEST_CASE) {
	const char *name = std::getenv(WORKLOAD_VARIABLE);
	if (name == nullptr || *name == '\0') {
		return;
	}
	const char *bytes_text = std::getenv(BYTES_VARIABLE);
	const char *marker = std::getenv(MARKER_VARIABLE);
	const Workload *workload = find_workload(name);
	const size_t bytes = bytes_text ? size_t(std::strtoull(bytes_text, nullptr, 10)) : 0;
	CHECK_MESSAGE(workload != nullptr, "no workload is named ", name);
	CHECK_MESSAGE(bytes > 0, BYTES_VARIABLE, " is not a number of bytes");
	CHECK_MESSAGE(marker != nullptr, MARKER_VARIABLE, " is not set");
	if (workload == nullptr || bytes == 0 || marker == nullptr) {
		return;
	}
	// Printed on the probed thread, so that the line shows that thread ran.
	const std::string ran = ran_line(workload->name, bytes) + "\n";
	std::vector<std::string> errors;
	const bool started = compiler::base::run_on_stack(bytes, [&] {
		std::fputs(ran.c_str(), stdout);
		std::fflush(stdout);
		errors = compile_workload(*workload);
	});
	CHECK_MESSAGE(started, "no thread with a stack of ", bytes, " bytes");
	if (!started) {
		return;
	}
	std::ofstream file(marker, std::ios::binary);
	for (const std::string &error : errors) {
		file << error << '\n';
	}
}
