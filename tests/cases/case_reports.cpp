// Prints what the compiler reports for many small projects, for tests/cases/run.py.
//
//     case_reports PROJECTS
//
// PROJECTS is a file with one entry after the other:
//
//     project NAME
//     file SIZE PATH          (a path from res://; then the bytes, and a line break)
//
// On the output, with tabs between the fields and one line for each:
//
//     runs PART...            first of all: the parts of the front end that are in here
//     report NAME PATH BEGIN END SEVERITY CODE TEXT       (offsets in bytes)
//     done NAME               after a project, so that a crash shows in which it was
//
// One process for all of them, since the engine's classes have to be read only once.

#include "compiler/base/decl_id.h"
#include "compiler/syntax/parser.h"

#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iterator>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif

namespace base = petrichor::compiler::base;
namespace syntax = petrichor::compiler::syntax;

namespace {

struct Project {
	std::string name;
	std::vector<std::pair<std::string, std::string>> files; // Path and bytes.
};

// Takes what stands before the next `p_end` off the front of `r_rest`.
std::string take(std::string_view &r_rest, char p_end) {
	const size_t at = r_rest.find(p_end);
	const std::string taken(r_rest.substr(0, at));
	r_rest.remove_prefix(at == std::string_view::npos ? r_rest.size() : at + 1);
	return taken;
}

bool read(std::string_view p_text, std::vector<Project> &r_projects) {
	while (!p_text.empty()) {
		const std::string kind = take(p_text, ' ');
		if (kind == "project") {
			r_projects.push_back({ take(p_text, '\n'), {} });
			continue;
		}
		if (kind != "file" || r_projects.empty()) {
			return false;
		}
		const size_t size = std::strtoull(take(p_text, ' ').c_str(), nullptr, 10);
		const std::string path = take(p_text, '\n');
		if (size >= p_text.size() || p_text[size] != '\n') {
			return false;
		}
		r_projects.back().files.emplace_back(path, p_text.substr(0, size));
		p_text.remove_prefix(size + 1);
	}
	return true;
}

const char *name_of(base::Severity p_severity) {
	switch (p_severity) {
		case base::Severity::Error:
			return "error";
		case base::Severity::Warning:
			return "warning";
		case base::Severity::Hint:
			break;
	}
	return "hint";
}

void print(const Project &p_project, const std::string &p_path, const base::Diagnostic &p_report) {
	std::string text = p_report.message;
	for (char &c : text) {
		c = c == '\t' || c == '\n' || c == '\r' ? ' ' : c;
	}
	const std::string code = p_report.severity == base::Severity::Error ? p_report.code : p_report.warning;
	std::printf("report\t%s\t%s\t%u\t%u\t%s\t%s\t%s\n", p_project.name.c_str(), p_path.c_str(), p_report.location.span.begin, p_report.location.span.end, name_of(p_report.severity), code.c_str(), text.c_str());
}

void check(const Project &p_project) {
	base::ProjectTables tables;
	for (const auto &[path, bytes] : p_project.files) {
		if (path.size() < 4 || path.compare(path.size() - 4, 4, ".pet") != 0) {
			continue;
		}
		const std::shared_ptr<const syntax::ParsedFile> file = syntax::parse(tables.paths.intern("res://" + path), base::SourceText::make(bytes));
		for (const base::Diagnostic &report : file->diagnostics) {
			print(p_project, path, report);
		}
	}
}

} // namespace

int main(int p_count, char **p_arguments) {
#ifdef _WIN32
	_setmode(_fileno(stdout), _O_BINARY);
#endif
	std::ifstream file(p_count == 2 ? p_arguments[1] : "", std::ios::binary);
	const std::string bytes{ std::istreambuf_iterator<char>(file), std::istreambuf_iterator<char>() };
	std::vector<Project> projects;
	if (bytes.empty() || !read(bytes, projects)) {
		std::fprintf(stderr, "case_reports PROJECTS: the projects cannot be read\n");
		return 2;
	}
	std::printf("runs\tparser\n");
	for (const Project &project : projects) {
		check(project);
		std::printf("done\t%s\n", project.name.c_str());
		std::fflush(stdout);
	}
	return 0;
}
