// Prints what the compiler reports for many small projects, for tests/cases/run.py.
//
//     case_reports PROJECTS [LIBRARY [PROGRAMS]]
//
// LIBRARY is the Lean library (`scons lean_library`). Without it only the parser speaks.
// PROGRAMS is a folder that gets the Core-E of each file without an error that has a program,
// as NAME/PATH.e, and a line `none PROJECT PATH WHY...` for each that has none. If Lean admits
// the program, its artifact and the table of its lines come too, as NAME/PATHk and
// NAME/PATHk.lines, else a line `refused PROJECT PATH WHY`. NAME/PATH.places says where each
// step of the program stands in the source, as `STEP BEGIN END` (in bytes).
// PROJECTS is a file with one entry after the other:
//
//     project NAME
//     file SIZE PATH          (a path from res://; then the bytes, and a line break)
//
// On the output, with tabs between the fields and one line for each:
//
//     runs PART...            first of all: `parser`, and `lean` and `scenes` with a library
//     report NAME PATH BEGIN END SEVERITY CODE TEXT       (offsets in bytes)
//     counts NAME CALLS GIVEN-UP QUESTIONS        what the calls into Lean were
//     done NAME               after a project, so that a crash shows in which it was
//
// One process for all of them, since the engine's classes have to be read only once.

#include "compiler/base/stack.h"
#include "compiler/front/input.h"
#include "compiler/front/reports.h"
#include "compiler/front/solver.h"
#include "front/load_front.h"
#include "front/project_files.h"

#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iterator>
#include <map>
#include <memory>
#include <optional>
#include <regex>
#include <set>
#include <string>
#include <string_view>
#include <tuple>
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
namespace tests = petrichor::tests;

namespace {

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

// Prints the reports about projects, one after the other.
class Printer {
public:
	Printer(PetrichorFront p_front, PetrichorAdmit p_admit, std::string p_programs) :
			front_(p_front), admit_(p_admit), programs_(std::move(p_programs)) {}

	void check(const Project &p_project) {
		// The tables of the project before have the engine's classes already.
		project_ = std::make_unique<tests::ProjectFiles>(p_project.files, project_.get());
		front::Store store;
		if (front_) {
			work(p_project, store);
		}
		base::ProjectTables &tables = project_->tables();
		const front::Places places(tables, project_->decls(), project_->facts().parts().scenes.get());
		for (const auto &script : project_->decls().scripts()) {
			for (const base::Diagnostic &report : reports_of(script.outline->file.index(), store, places, project_->decls())) {
				const std::string_view path = tables.paths.text(report.location.file);
				print(p_project, path.empty() ? std::string("prelude") : std::string(path.substr(6)), report);
			}
		}
		std::set<std::tuple<std::string, uint32_t, uint32_t, std::string>> seen;
		for (const std::optional<uint32_t> file : saved_files()) {
			for (const base::Diagnostic &report : reports_of_saved(file, store, places)) {
				const std::string path = file ? std::string(tables.paths.text(report.location.file).substr(6)) : "project.godot";
				if (seen.emplace(path, report.location.span.begin, report.location.span.end, report.code + report.warning).second) {
					print(p_project, path, report);
				}
			}
		}
	}

private:
	// The scenes and resources, and the autoloads.
	std::vector<std::optional<uint32_t>> saved_files() const {
		const std::vector<uint32_t> files = project_->facts().parts().scenes->files();
		std::vector<std::optional<uint32_t>> all(files.begin(), files.end());
		all.push_back(std::nullopt);
		return all;
	}

	void work(const Project &p_project, front::Store &r_store) {
		const front::StopFlag go{ front::Stop::No };
		const front::ScriptInputs inputs(project_->decls());
		std::vector<uint32_t> files;
		for (const auto &script : project_->decls().scripts()) {
			files.push_back(script.outline->file.index());
		}
		front::Solver solver(front_, r_store);
		solver.set_state(project_->facts(), inputs);
		front::Ended ended = solver.files(files, go);
		if (std::holds_alternative<front::Done>(ended)) {
			ended = solver.saved(saved_files(), go);
		}
		if (!programs_.empty() && std::holds_alternative<front::Done>(ended)) {
			const front::Places places(project_->tables(), project_->decls(), project_->facts().parts().scenes.get());
			for (const auto &script : project_->decls().scripts()) {
				const uint32_t file = script.outline->file.index();
				// A part that is not written yet is no error of the file, and the unit knows it.
				const std::vector<base::Diagnostic> reports = reports_of(file, r_store, places, project_->decls());
				if (std::any_of(reports.begin(), reports.end(), [](const base::Diagnostic &p_report) { return p_report.severity == base::Severity::Error && p_report.code != "internal"; })) {
					continue;
				}
				const std::string_view path = project_->tables().paths.text(script.outline->file);
				front::wire::Bytes program;
				ended = solver.unit(file, go, program);
				const std::string_view text(reinterpret_cast<const char *>(program.data()), program.size());
				if (text.substr(0, 5) == "none\n") {
					std::string why(text.substr(5));
					std::replace(why.begin(), why.end(), '\n', '\t');
					std::printf("none\t%s\t%.*s\t%s\n", p_project.name.c_str(), int(path.size()), path.data(), why.c_str());
				} else if (!path.empty() && !program.empty()) {
					const std::filesystem::path to = std::filesystem::path(programs_) / p_project.name / (std::string(path.substr(6)) + ".e");
					std::filesystem::create_directories(to.parent_path());
					write(to, program);
					std::filesystem::path artifact = to;
					artifact.replace_extension();
					artifact += "k";
					admit(p_project, file, path, program, artifact);
					write_places(text, file, places, std::filesystem::path(to).replace_extension(".places"));
				}
			}
		}
		const front::Solver::Counts &counts = solver.counts();
		std::printf("counts\t%s\t%llu calls\t%llu given up\t%llu questions\n", p_project.name.c_str(), static_cast<unsigned long long>(counts.calls), static_cast<unsigned long long>(counts.given_up), static_cast<unsigned long long>(counts.questions));
		if (!std::holds_alternative<front::Done>(ended)) {
			const auto *failed = std::get_if<front::Failed>(&ended);
			base::Diagnostic report;
			report.code = "internal";
			report.message = failed ? failed->why : "The solver ended before it was done.";
			print(p_project, p_project.files.begin()->first, report);
		}
	}

	void write_places(std::string_view p_program, uint32_t p_file, const front::Places &p_places, const std::filesystem::path &p_to) const {
		// A step as exec::print_loc writes it: piece, node, and what of the node.
		static const std::regex STEP("@([^\\s(){},@]+#[a-z]+[0-9]*)_([0-9]+)(_name|_[0-9]+)?");
		const std::map<std::string, front::wire::Piece> pieces = front::pieces_of(p_file, project_->decls(), project_->tables());
		std::ofstream out(p_to, std::ios::binary);
		std::set<std::string_view> seen;
		for (std::cregex_iterator at(p_program.data(), p_program.data() + p_program.size(), STEP), end; at != end; ++at) {
			const std::cmatch &step = *at;
			const std::string_view text(step[0].first + 1, size_t(step[0].length()) - 1);
			const auto piece = pieces.find(step[1].str());
			if (piece == pieces.end() || !seen.insert(text).second) {
				continue;
			}
			using Spot = front::wire::Spot;
			const uint32_t node = uint32_t(std::stoul(step[2].str()));
			const std::string more = step[3].str();
			const Spot spot = more.empty() ? Spot{ Spot::Node{ node } } : (more == "_name" ? Spot{ Spot::Name{ node } } : Spot{ Spot::Operator{ node, uint32_t(std::stoul(more.substr(1))) } });
			if (const auto range = p_places.range(front::wire::Stand{ front::wire::Stand::Code{ { piece->second, spot } } })) {
				out << text << ' ' << range->span.begin << ' ' << range->span.end << '\n';
			}
		}
	}

	static void print(const Project &p_project, const std::string &p_path, const base::Diagnostic &p_report) {
		std::string text = p_report.message;
		for (char &c : text) {
			c = c == '\t' || c == '\n' || c == '\r' ? ' ' : c;
		}
		const std::string &code = p_report.severity == base::Severity::Error ? p_report.code : p_report.warning;
		std::printf("report\t%s\t%s\t%u\t%u\t%s\t%s\t%s\n", p_project.name.c_str(), p_path.c_str(), p_report.location.span.begin, p_report.location.span.end, name_of(p_report.severity), code.c_str(), text.c_str());
	}

	static void write(const std::filesystem::path &p_to, const std::vector<uint8_t> &p_bytes) {
		std::ofstream(p_to, std::ios::binary).write(reinterpret_cast<const char *>(p_bytes.data()), std::streamsize(p_bytes.size()));
	}

	void admit(const Project &p_project, uint32_t p_file, std::string_view p_path, const std::vector<uint8_t> &p_program, const std::filesystem::path &p_to) const {
		struct Answer {
			bool ok = false;
			std::vector<uint8_t> bytes;
		} answer;
		admit_(p_program.data(), p_program.size(), [](void *r_answer, int p_ok, const uint8_t *p_data, size_t p_size) { *static_cast<Answer *>(r_answer) = { p_ok != 0, { p_data, p_data + p_size } }; }, &answer);
		if (!answer.ok) {
			std::string why(answer.bytes.begin(), answer.bytes.end());
			std::replace(why.begin(), why.end(), '\n', ' ');
			std::printf("refused\t%s\t%.*s\t%s\n", p_project.name.c_str(), int(p_path.size()), p_path.data(), why.c_str());
			return;
		}
		write(p_to, answer.bytes);
		std::filesystem::path lines = p_to;
		lines += ".lines";
		write(lines, front::lines_of(p_file, project_->decls(), project_->tables(), answer.bytes));
	}

	PetrichorFront front_;
	PetrichorAdmit admit_;
	std::string programs_;
	std::unique_ptr<tests::ProjectFiles> project_;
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
	if (bytes.empty() || !read(bytes, projects)) {
		std::fprintf(stderr, "case_reports PROJECTS [LIBRARY]: the projects cannot be read\n");
		return 2;
	}
	const PetrichorFront front = p_count > 2 ? tests::load_front(p_arguments[2]) : nullptr;
	if (p_count > 2 && !front) {
		std::fprintf(stderr, "%s does not load\n", p_arguments[2]);
		return 2;
	}
	std::printf(front ? "runs\tparser\tlean\tscenes\n" : "runs\tparser\n");
	const bool ran = base::run_on_stack(PETRICHOR_FRONT_STACK, [&] {
		Printer printer(front, front ? tests::load_admit(p_arguments[2]) : nullptr, p_count > 3 ? p_arguments[3] : "");
		for (const Project &project : projects) {
			printer.check(project);
			std::printf("done\t%s\n", project.name.c_str());
			std::fflush(stdout);
		}
	});
	return ran ? 0 : 2;
}
