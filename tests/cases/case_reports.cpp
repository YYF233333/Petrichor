// Prints what the compiler reports for many small projects, for tests/cases/run.py.
//
//     case_reports PROJECTS [LIBRARY [--recovery]]
//
// LIBRARY is the Lean library (`scons lean_library`). With it each project gets the check that
// the editor asks for (Project::analyze). Without it only the parser in C++ speaks.
//
// Of a file with a syntax error the check says only that. With --recovery the parser in C++ goes
// on behind the error, and the solver checks what it recovers of the scripts. That is no part of
// the check, and looks at no scene.
//
// PROJECTS is a file with one entry after the other:
//
//     project NAME
//     file SIZE PATH          (a path from res://; then the bytes, and a line break)
//
// On the output, with tabs between the fields and one line for each:
//
//     runs PART...            first of all: of `parser`, `lean` and `scenes` those that speak
//     report NAME PATH BEGIN END SEVERITY CODE TEXT
//     done NAME               after a project, so that a crash shows in which it was
//
// BEGIN and END are offsets in the bytes of the file, or both `-` without a place in it. They are
// the same where only the beginning is known, as in every scene. SEVERITY, CODE and TEXT are those
// of the compiler, whose text begins with `[unsupported]` where the source is not to blame. What
// it could not check in a scene has the SEVERITY `gap`.
//
// A project without a whole answer ends the program without its `done`.
//
// One process for all of them, since the engine's classes have to be read only once.

#include "compiler/base/stack.h"
#include "compiler/front/reports.h"
#include "compiler/front/solver.h"
#include "compiler/project/project.h"
#include "front/load_front.h"
#include "front/project_files.h"

#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iterator>
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <string_view>
#include <tuple>
#include <variant>
#include <vector>

#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#define WIN32_LEAN_AND_MEAN
#define NOMINMAX
#include <windows.h>
#endif

namespace base = petrichor::compiler::base;
namespace front = petrichor::compiler::front;
namespace project = petrichor::compiler::project;
namespace tests = petrichor::tests;

namespace {

constexpr std::string_view SCHEME = "res://";

struct Project {
	std::string name;
	tests::FileBytes files;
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
		r_projects.back().files.emplace(path, p_text.substr(0, size));
		p_text.remove_prefix(size + 1);
	}
	return true;
}

// The parser and the check have a type of their own for it, with the same names.
template <typename Severity>
const char *name_of(Severity p_severity) {
	switch (p_severity) {
		case Severity::Error:
			return "error";
		case Severity::Warning:
			return "warning";
		case Severity::Hint:
			break;
	}
	return "hint";
}

void print(const Project &p_project, const std::string &p_path, const std::optional<base::Span> &p_at, const char *p_severity, const std::string &p_code, std::string p_text) {
	for (char &c : p_text) {
		c = c == '\t' || c == '\n' || c == '\r' ? ' ' : c;
	}
	const std::string at = p_at ? std::to_string(p_at->begin) + '\t' + std::to_string(p_at->end) : "-\t-";
	std::printf("report\t%s\t%s\t%s\t%s\t%s\t%s\n", p_project.name.c_str(), p_path.c_str(), at.c_str(), p_severity, p_code.c_str(), p_text.c_str());
}

// The bytes of the excerpt, which begins at this line and column. They count as in
// Scripts.positionOf (lean/Front/Check/Program/Project/Facts.lean): a character is one column, and
// the byte-order mark none. None if the file does not have it there.
std::optional<base::Span> span_of(const Project &p_project, const std::string &p_path, const base::SourcePosition &p_at, std::string_view p_excerpt) {
	const auto file = p_project.files.find(p_path);
	if (file == p_project.files.end()) {
		return std::nullopt;
	}
	const std::string_view bytes = file->second;
	size_t at = bytes.substr(0, 3) == "\xEF\xBB\xBF" ? 3 : 0;
	for (uint32_t line = 1; line < p_at.line; line++) {
		at = bytes.find('\n', at);
		if (at == std::string_view::npos) {
			return std::nullopt;
		}
		at++;
	}
	for (uint32_t column = 1; column < p_at.column; column++) {
		if (at >= bytes.size() || bytes[at] == '\n') {
			return std::nullopt;
		}
		do {
			at++;
		} while (at < bytes.size() && (uint8_t(bytes[at]) & 0xC0) == 0x80);
	}
	if (bytes.substr(at, p_excerpt.size()) != p_excerpt) {
		return std::nullopt;
	}
	return base::Span{ uint32_t(at), uint32_t(at + p_excerpt.size()) };
}

// A text about a scene begins with "path:line:column: " or "path: " (`placed` in
// lean/Front/Check/Program/Contract.lean). The path can be that of an animation. Some gaps have none.
void print_saved(const Project &p_project, const std::string &p_scene, const char *p_severity, const std::string &p_code, const std::string &p_text) {
	const size_t stop = p_text.find(": ");
	if (p_text.rfind(SCHEME, 0) != 0 || stop == std::string::npos) {
		print(p_project, p_scene, std::nullopt, p_severity, p_code, p_text);
		return;
	}
	std::string_view place = std::string_view(p_text).substr(SCHEME.size(), stop - SCHEME.size());
	const std::string path = take(place, ':');
	std::optional<base::Span> at;
	if (!place.empty()) {
		const uint32_t line = uint32_t(std::strtoul(take(place, ':').c_str(), nullptr, 10));
		at = span_of(p_project, path, { line, uint32_t(std::strtoul(std::string(place).c_str(), nullptr, 10)) }, "");
	}
	print(p_project, path, at, p_severity, p_code, p_text.substr(stop + 2));
}

// Empty for a check that has its answer.
std::string why_not_done(const front::Ended &p_ended) {
	if (const front::Failed *failed = std::get_if<front::Failed>(&p_ended)) {
		return "it failed: " + failed->why;
	}
	if (const front::Needs *needs = std::get_if<front::Needs>(&p_ended)) {
		return "it needs " + std::to_string(needs->inputs.size()) + " scenes or resources that only the engine can read";
	}
	return std::holds_alternative<front::Done>(p_ended) ? "" : "it was stopped";
}

// The parser in C++, and with a library the solver on what the parser recovers.
class Recovery {
public:
	explicit Recovery(PetrichorFront p_front) :
			front_(p_front) {}

	// Gives why there is no whole answer, or nothing.
	std::string check(const Project &p_project) {
		// The tables of the project before have the engine's classes already.
		project_ = std::make_unique<tests::ProjectFiles>(p_project.files, project_.get());
		front::Store store;
		const std::string why = front_ ? solve(store) : "";
		const front::Places places(project_->tables(), project_->decls(), nullptr);
		for (const auto &script : project_->decls().scripts()) {
			const base::SourceText &source = script.tree->text();
			const uint32_t mark = uint32_t(source.bytes().size()) - source.size();
			for (const base::Diagnostic &report : front::reports_of(script.outline->file.index(), store, places, project_->decls())) {
				const std::string_view path = project_->tables().paths.text(report.location.file);
				const base::Span &span = report.location.span;
				print(p_project, path.empty() ? "prelude" : std::string(path.substr(SCHEME.size())), base::Span{ mark + span.begin, mark + span.end }, name_of(report.severity), report.severity == base::Severity::Error ? report.code : report.warning, report.message);
			}
		}
		return why;
	}

private:
	std::string solve(front::Store &r_store) const {
		const front::StopFlag go{ front::Stop::No };
		const front::ScriptInputs inputs(project_->decls());
		std::vector<uint32_t> files;
		for (const auto &script : project_->decls().scripts()) {
			files.push_back(script.outline->file.index());
		}
		front::Solver solver(front_, r_store);
		front::Ended ended;
		const bool ran = base::run_on_stack(PETRICHOR_FRONT_STACK, [&] {
			solver.set_state(project_->facts(), inputs);
			ended = solver.files(files, go);
		});
		return ran ? why_not_done(ended) : "its thread did not start";
	}

	PetrichorFront front_;
	std::unique_ptr<tests::ProjectFiles> project_;
};

// What the editor says of a project.
class Checker {
public:
	explicit Checker(PetrichorFront p_front) :
			service_(p_front) {}

	// Gives why there is no whole answer, or nothing.
	std::string check(const Project &p_project) {
		const project::Project::Analysis analysis = service_.analyze(tests::snapshot_of(p_project.files, service_.tables()), {}, front::Worker::Urgency::Awaited);
		if (std::string why = why_not_done(analysis.ticket.wait()); !why.empty()) {
			return why;
		}
		for (const front::CheckedScript &script : analysis.found->scripts) {
			const std::string path = script.path.substr(SCHEME.size());
			for (const front::ScriptReport &report : script.reports) {
				print(p_project, path, report.at ? span_of(p_project, path, *report.at, report.excerpt) : std::nullopt, name_of(report.severity), report.code, report.text);
			}
		}
		if (!analysis.found->scenes) {
			return "the scenes were not checked";
		}
		// Two scenes can use one animation, whose errors both then have (EditorProject::check_all).
		std::set<std::tuple<std::string, std::string, std::string>> seen;
		for (const front::SceneReport &scene : *analysis.found->scenes) {
			const std::string path = scene.path.substr(SCHEME.size());
			const auto print_once = [&](const char *p_severity, const std::string &p_code, const std::string &p_text) {
				if (seen.emplace(p_severity, p_code, p_text).second) {
					print_saved(p_project, path, p_severity, p_code, p_text);
				}
			};
			for (const front::SceneReport::Fault &fault : scene.errors) {
				print_once("error", fault.code, fault.text);
			}
			for (const front::Notice &notice : scene.notices) {
				print_once(notice.hint ? "hint" : "warning", notice.code, notice.text);
			}
			for (const front::SceneReport::Gap &gap : scene.gaps) {
				print_saved(p_project, path, "gap", gap.unsupported ? "unsupported" : "unknown", gap.text);
			}
		}
		return "";
	}

private:
	project::Project service_;
};

} // namespace

int main(int p_count, char **p_arguments) {
#ifdef _WIN32
	_setmode(_fileno(stdout), _O_BINARY);
	// All cases take 50 MB. A checker that grows without end on one of them then fails that
	// program, and does not take the memory of the machine.
	JOBOBJECT_EXTENDED_LIMIT_INFORMATION limits{};
	limits.BasicLimitInformation.LimitFlags = JOB_OBJECT_LIMIT_PROCESS_MEMORY;
	limits.ProcessMemoryLimit = size_t{ 2 } << 30;
	const HANDLE job = CreateJobObjectW(nullptr, nullptr);
	if (!SetInformationJobObject(job, JobObjectExtendedLimitInformation, &limits, sizeof(limits)) || !AssignProcessToJobObject(job, GetCurrentProcess())) {
		std::fprintf(stderr, "no limit on memory could be set\n");
		return 2;
	}
#endif
	std::ifstream file(p_count > 1 ? p_arguments[1] : "", std::ios::binary);
	const std::string bytes{ std::istreambuf_iterator<char>(file), std::istreambuf_iterator<char>() };
	std::vector<Project> projects;
	const bool recovery = p_count == 4 && std::string_view(p_arguments[3]) == "--recovery";
	if (p_count > (recovery ? 4 : 3) || bytes.empty() || !read(bytes, projects)) {
		std::fprintf(stderr, "case_reports PROJECTS [LIBRARY [--recovery]]: the projects cannot be read\n");
		return 2;
	}
	const PetrichorFront library = p_count > 2 ? tests::load_front(p_arguments[2]) : nullptr;
	if (p_count > 2 && !library) {
		std::fprintf(stderr, "%s does not load\n", p_arguments[2]);
		return 2;
	}
	const auto check_all = [&](auto &&p_checker) {
		for (const Project &project : projects) {
			if (const std::string why = p_checker.check(project); !why.empty()) {
				std::fprintf(stderr, "no whole answer: %s\n", why.c_str());
				return 1;
			}
			std::printf("done\t%s\n", project.name.c_str());
			std::fflush(stdout);
		}
		return 0;
	};
	if (library && !recovery) {
		std::printf("runs\tlean\tscenes\n");
		return check_all(Checker(library));
	}
	std::printf(library ? "runs\tparser\tlean\n" : "runs\tparser\n");
	return check_all(Recovery(library));
}
