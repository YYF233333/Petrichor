#include "compiler/base/stack.h"
#include "compiler/front/input.h"
#include "compiler/project/project.h"
#include "doctest.h"
#include "front/lean_library.h"
#include "front/project_files.h"
#include "front/solver.h"

#include <fstream>
#include <map>
#include <optional>
#include <set>
#include <sstream>
#include <string_view>

// The front end in Lean: its items through the solver, and whole projects as the editor has
// them checked. A failed REQUIRE goes on here (SConstruct), so each value is tested before use.

using namespace petrichor::tests;
namespace base = petrichor::compiler::base;
namespace front = petrichor::compiler::front;
namespace project = petrichor::compiler::project;

namespace {

const front::StopFlag GO{ front::Stop::No };

const char *kind_of(const wire::Item &p_item) {
	static const char *const NAMES[] = { "alias", "base", "params", "cls", "iface", "type", "const", "legal", "body", "required", "loaded" };
	return NAMES[size_t(p_item.kind())];
}

std::string shown(const wire::Item &p_item, const wire::Bytes &p_bytes) {
	std::ostringstream text;
	text << kind_of(p_item) << ':';
	wire::Reader from(p_bytes);
	for (uint32_t word; from.word(word);) {
		text << ' ' << word;
	}
	return text.str();
}

void check_done(const front::Ended &p_ended) {
	if (const front::Failed *failed = std::get_if<front::Failed>(&p_ended)) {
		FAIL_CHECK(failed->why);
	}
	CHECK(std::holds_alternative<front::Done>(p_ended));
}

// What the check of a project says. The scenes include the resource files and the settings.
struct Checked {
	size_t scripts = 0;
	size_t of_scripts = 0; // Reports, also those of what the compiler does not support.
	size_t unsupported = 0; // Those alone.
	size_t scenes = 0;
	size_t of_scenes = 0; // Reports.
	size_t open = 0; // Scenes of which something was not checked.
	size_t unchecked = 0; // In them.
	std::string reports; // In the lines of EditorProject::check_all.
	std::string gaps; // What was not checked, which is no report.
};

// None if there is no whole answer, which is a failure.
std::optional<Checked> checked(const FileBytes &p_files) {
	project::Project project(lean_front());
	const project::Project::Analysis analysis = project.analyze(snapshot_of(p_files, project.tables()), {}, front::Worker::Urgency::Awaited);
	const front::Ended &ended = analysis.ticket.wait();
	check_done(ended);
	if (!std::holds_alternative<front::Done>(ended)) {
		return std::nullopt;
	}
	CHECK(analysis.found->scenes.has_value());
	if (!analysis.found->scenes) {
		return std::nullopt;
	}
	constexpr size_t SCHEME = std::string_view("res://").size();
	Checked all;
	for (const front::CheckedScript &script : analysis.found->scripts) {
		all.scripts++;
		// The editor shows equal lines once. Here each report counts.
		for (const front::ScriptReport &report : script.reports) {
			all.reports += script.path.substr(SCHEME);
			all.reports += report.at ? ":" + std::to_string(report.at->line) : "";
			all.reports += report.code.empty() ? "" : ": " + report.code;
			all.reports += report.excerpt.empty() ? "" : " at `" + report.excerpt + "`";
			all.reports += ": " + report.text + "\n";
			all.of_scripts++;
			all.unsupported += report.text.rfind("[unsupported] ", 0) == 0;
		}
	}
	std::set<std::string> lines; // Two scenes can use one animation.
	const auto add = [&](const std::string &p_text, const std::string &p_code) {
		const std::string line = p_text.substr(SCHEME) + " (" + p_code + ")\n";
		if (lines.insert(line).second) {
			all.reports += line;
			all.of_scenes++;
		}
	};
	for (const front::SceneReport &scene : *analysis.found->scenes) {
		for (const front::SceneReport::Fault &fault : scene.errors) {
			add(fault.text, fault.code);
		}
		for (const front::Notice &notice : scene.notices) {
			add(notice.text, notice.code);
		}
		for (const front::SceneReport::Gap &gap : scene.gaps) {
			all.gaps += "\n  " + scene.path.substr(SCHEME) + ": " + gap.text + (gap.unsupported ? " (unsupported)" : "");
		}
		all.scenes++;
		all.open += !scene.gaps.empty();
		all.unchecked += scene.gaps.size();
	}
	return all;
}

} // namespace

TEST_CASE("the solver over Lean gives the answers of the sample projects") {
	if (!lean_front() || !samples_folder()) {
		return;
	}
	std::map<std::string, size_t> counts;
	for (const auto &entry : std::filesystem::directory_iterator("tests/front/projects")) {
		const std::string name = entry.path().filename().string();
		CAPTURE(name);
		const std::optional<Transcript> expected = sample(name);
		CHECK(expected.has_value());
		if (!expected) {
			continue;
		}
		const ProjectFiles project(entry.path(), &*expected);
		CHECK(project.numbered());
		const front::ScriptInputs inputs(project.decls());
		front::Store store;
		front::Solver solver(lean_front(), store);
		std::vector<wire::Item> items;
		for (const Answered &answered : expected->items) {
			items.push_back(std::get<wire::Item>(answered.question));
		}
		CHECK(base::run_on_stack(PETRICHOR_FRONT_STACK, [&] {
			solver.set_state(project.facts(), inputs);
			// One by one, so that a mistake tells of which.
			for (const wire::Item &item : items) {
				const std::string of = shown(item, wire::encode(item));
				CAPTURE(of);
				check_done(solver.items({ item }, GO));
			}
		}));
		for (const Answered &answered : expected->items) {
			const wire::Item &item = std::get<wire::Item>(answered.question);
			const std::string of = shown(item, wire::encode(item));
			CAPTURE(of);
			const front::Result *result = store.item(wire::encode(item));
			CHECK(result);
			if (!result) {
				continue;
			}
			CHECK(shown(item, result->answer) == shown(item, answered.answer));
			counts[kind_of(item)]++;
		}
	}
	std::ostringstream text;
	for (const auto &[kind, count] : counts) {
		text << kind << ' ' << count << " compared; ";
	}
	MESSAGE(text.str());
}

// Every search for a name goes up the bases, and so it must not go round a circle of them
// as often as the project has classes: whoever types an `extends` makes such a circle.
TEST_CASE("a circle of classes costs no more questions in a large project") {
	if (!lean_front()) {
		return;
	}
	std::string functions = "\n";
	for (int i = 0; i < 20; i++) {
		functions += "pub func f" + std::to_string(i) + "(x: int) -> Thing:\n\treturn Thing.new()\n\n";
	}
	const auto questions = [&](FileBytes p_files, int p_classes) {
		std::string &others = p_files["others.pet"];
		for (int i = 0; i < p_classes; i++) {
			others += "class K" + std::to_string(i) + ":\n\tpass\n\n";
		}
		const ProjectFiles project(p_files, nullptr);
		const front::ScriptInputs inputs(project.decls());
		std::vector<uint32_t> files;
		for (const auto &script : project.decls().scripts()) {
			files.push_back(script.outline->file.index());
		}
		front::Store store;
		front::Solver solver(lean_front(), store);
		CHECK(base::run_on_stack(PETRICHOR_FRONT_STACK, [&] {
			solver.set_state(project.facts(), inputs);
			check_done(solver.files(files, GO));
		}));
		return solver.counts().questions;
	};
	const auto growth = [&](const FileBytes &p_files) {
		const uint64_t small = questions(p_files, 10);
		const uint64_t large = questions(p_files, 1000);
		CHECK(large > small);
		return large - small;
	};
	const std::string thing = "class_name Thing extends RefCounted\n";
	const uint64_t without = growth({ { "a.pet", "class_name A extends B\n" + functions }, { "b.pet", "class_name B extends Node\n" }, { "thing.pet", thing } });
	const std::vector<FileBytes> circles = {
		{ { "a.pet", "class_name A extends A\n" + functions }, { "thing.pet", thing } },
		{ { "a.pet", "class_name A extends B\n" + functions }, { "b.pet", "class_name B extends A\n" }, { "thing.pet", thing } },
		{ { "a.pet", "class_name A extends B\n" + functions }, { "b.pet", "class_name B extends C\n" }, { "c.pet", "class_name C extends A\n" }, { "thing.pet", thing } },
		// Below a circle.
		{ { "a.pet", "class_name A extends B\n" + functions }, { "b.pet", "class_name B extends C\n" }, { "c.pet", "class_name C extends B\n" }, { "thing.pet", thing } },
	};
	for (size_t i = 0; i < circles.size(); i++) {
		CAPTURE(i);
		CHECK(growth(circles[i]) <= without);
	}
}

// A call that has to wait for an item begins again. When one call checked all bodies of a file,
// it began again for each constant that a function needed, and 60 constants with their functions
// took seven seconds.
TEST_CASE("the questions of a file grow with its size and not with its square") {
	if (!lean_front()) {
		return;
	}
	const auto questions = [](int p_pairs) {
		std::string text = "class_name Pairs\n";
		for (int i = 0; i < p_pairs; i++) {
			const std::string n = std::to_string(i);
			text += "\nconst C" + n + " := " + n + " * 2\nfunc f" + n + "(x: int) -> int:\n\treturn x + C" + n + "\n";
		}
		const ProjectFiles project(FileBytes{ { "pairs.pet", text } }, nullptr);
		const front::ScriptInputs inputs(project.decls());
		std::vector<uint32_t> files;
		for (const auto &script : project.decls().scripts()) {
			files.push_back(script.outline->file.index());
		}
		front::Store store;
		front::Solver solver(lean_front(), store);
		CHECK(base::run_on_stack(PETRICHOR_FRONT_STACK, [&] {
			solver.set_state(project.facts(), inputs);
			check_done(solver.files(files, GO));
		}));
		return solver.counts().questions;
	};
	const uint64_t few = questions(40);
	const uint64_t more = questions(80);
	const uint64_t many = questions(160);
	CAPTURE(few);
	CAPTURE(more);
	CAPTURE(many);
	CHECK(more > few);
	// Twice as many for twice the size. With the square it is four times, less what is linear.
	CHECK(2 * (many - more) <= 5 * (more - few));
}

// tests/front/real has how many scripts each project has, and behind that its reports. Without an
// engine nobody reads a model such as a `.glb`, so what rests on one in a scene is not checked
// here. That is said and is no report: only a run in the editor can show it to be right.
TEST_CASE("the check of real projects gives the reports that are written down") {
	if (!lean_front()) {
		return;
	}
	const std::vector<RealProject> projects = real_projects();
	if (projects.empty()) {
		MESSAGE("no PETRICHOR_FRONT_PROJECTS, which `python tests/compiler/real_projects.py` prints");
	}
	for (const RealProject &real : projects) {
		CAPTURE(real.name);
		CHECK_MESSAGE(!real.files.empty(), real.name << " is not prepared, see tests/compiler/real_projects.py");
		if (real.files.empty()) {
			continue;
		}
		const std::optional<Checked> all = checked(real.files);
		if (!all) {
			continue;
		}
		const std::string text = std::to_string(all->scripts) + " scripts\n" + all->reports;
		const std::string name = real.name + ".txt";
		MESSAGE(name << ": " << all->of_scripts << " reports in " << all->scripts << " scripts, " << all->unsupported << " of them of what is not supported; "
					 << all->of_scenes << " reports in " << all->scenes << " scenes, resources and settings; "
					 << all->unchecked << " parts in " << all->open << " of these NOT checked" << all->gaps);
		const std::filesystem::path expected = "tests/front/real/" + name;
		const std::filesystem::path found = "build/tests/real/" + name;
		std::filesystem::create_directories(found.parent_path());
		std::ofstream(found, std::ios::binary) << text;
		const wire::Bytes bytes = file_bytes(expected);
		CHECK_MESSAGE(std::string(bytes.begin(), bytes.end()) == text, "compare " << expected.string() << " with " << found.string());
	}
}

TEST_CASE("a type in a header is checked where nothing names the declaration") {
	if (!lean_front()) {
		return;
	}
	const std::optional<Checked> all = checked({ { "a.pet", "class Pool[T: Node]:\n\tpass\nfunc f(x: Pool[int]) -> void:\n\tpass\n" } });
	if (all) {
		CHECK(all->reports == "a.pet:3: not_below at `int`: \"int\" does not extend \"Node\".\n");
	}
}
