#include "compiler/base/stack.h"
#include "compiler/front/input.h"
#include "compiler/front/reports.h"
#include "compiler/front/solver.h"
#include "doctest.h"
#include "front/lean_library.h"
#include "front/project_files.h"

#include <algorithm>
#include <cstdlib>
#include <fstream>
#include <map>
#include <optional>
#include <set>
#include <sstream>

// The solver over the front end in Lean.

using namespace petrichor::tests;
namespace base = petrichor::compiler::base;
namespace front = petrichor::compiler::front;

namespace {

const front::StopFlag GO{ front::Stop::No };

const char *kind_of(const wire::Item &p_item) {
	static const char *const NAMES[] = { "alias", "base", "params", "cls", "iface", "type", "const", "legal", "body", "required", "loaded" };
	return NAMES[size_t(p_item.kind())];
}

// Where the result of an item is, a cycle's with its first item.
wire::ItemSaid said_of(const front::Store &p_store, const front::Result &p_result) {
	wire::ItemSaid said;
	const front::Result &of = p_result.cycle ? *p_store.item(wire::encode(p_result.cycle->front())) : p_result;
	CHECK(wire::decode(of.said, said));
	return said;
}

// Whether the check of the item is not written in Lean yet, or it rests on one of which
// that is so.
bool unwritten(const front::Store &p_store, const wire::Item &p_item) {
	const front::Result *result = p_store.item(wire::encode(p_item));
	if (!result) {
		return true;
	}
	for (const wire::Reason &reason : said_of(p_store, *result).because) {
		if (reason.if_is<wire::Reason::Internal>()) {
			return true;
		}
	}
	for (const front::Asked &asked : *result->asked) {
		wire::Question question;
		CHECK(wire::decode(asked.question, question));
		const wire::Item *item = std::get_if<wire::Item>(&question);
		if (item && unwritten(p_store, *item)) {
			return true;
		}
	}
	return false;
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

// What comes of all files of a project.
struct Run {
	size_t files = 0;
	front::Solver::Counts counts;
	std::string reports; // Each with its place, but not what no part of the checker does yet.
	int unwritten = 0;
};

Run run_files(ProjectFiles &p_project) {
	const front::ScriptInputs inputs(p_project.decls());
	std::vector<uint32_t> files;
	for (const auto &script : p_project.decls().scripts()) {
		files.push_back(script.outline->file.index());
	}
	front::Store store;
	front::Solver solver(lean_front(), store);
	CHECK(base::run_on_stack(PETRICHOR_FRONT_STACK, [&] {
		solver.set_state(p_project.facts(), inputs);
		check_done(solver.files(files, GO));
		std::vector<std::optional<uint32_t>> saved(1);
		for (const uint32_t file : p_project.facts().parts().scenes->files()) {
			saved.push_back(file);
		}
		check_done(solver.saved(saved, GO));
	}));

	Run run{ files.size(), solver.counts(), "", 0 };
	const front::Places places(p_project.tables(), p_project.decls(), p_project.facts().parts().scenes.get());
	std::ostringstream text;
	for (const auto &script : p_project.decls().scripts()) {
		const std::string_view source = script.tree->text().text();
		for (const base::Diagnostic &report : front::reports_of(script.outline->file.index(), store, places, p_project.decls())) {
			if (report.code == "internal" && report.message.find(": not written yet") != std::string::npos) {
				run.unwritten++;
				continue;
			}
			const std::string_view before = source.substr(0, report.location.span.begin);
			text << p_project.tables().paths.text(script.outline->file).substr(6) << ':' << 1 + std::count(before.begin(), before.end(), '\n') << ": " << (report.code.empty() ? report.warning : report.code) << " at `" << source.substr(report.location.span.begin, report.location.span.size()) << "`: " << report.message << '\n';
		}
	}
	std::vector<std::optional<uint32_t>> saved(1); // The autoloads, then the scenes and resources.
	for (const uint32_t file : p_project.facts().parts().scenes->files()) {
		saved.push_back(file);
	}
	std::set<std::string> lines;
	for (const std::optional<uint32_t> file : saved) {
		for (const base::Diagnostic &report : front::reports_of_saved(file, store, places)) {
			std::ostringstream line;
			line << (file ? p_project.tables().paths.text(report.location.file).substr(6) : "project.godot");
			const petrichor::compiler::snapshot::FileEntry *entry = file ? p_project.state().snapshot().file(report.location.file) : nullptr;
			if (entry && entry->text) {
				const std::string_view source = entry->text->text();
				const std::string_view before = source.substr(0, report.location.span.begin);
				line << ':' << 1 + std::count(before.begin(), before.end(), '\n') << ": " << (report.code.empty() ? report.warning : report.code) << " at `" << source.substr(report.location.span.begin, report.location.span.size()) << '`';
			} else {
				line << ": " << (report.code.empty() ? report.warning : report.code);
			}
			line << ": " << report.message << '\n';
			// Two scenes can use one animation.
			if (lines.insert(line.str()).second) {
				text << line.str();
			}
		}
	}
	run.reports = text.str();
	return run;
}

} // namespace

TEST_CASE("the solver over Lean gives the answers of the sample projects") {
	if (!lean_front() || !samples_folder()) {
		return;
	}
	std::map<std::string, std::pair<int, int>> counts; // By kind: the same, and not written yet.
	for (const auto &entry : std::filesystem::directory_iterator("tests/front/projects")) {
		const std::string name = entry.path().filename().string();
		CAPTURE(name);
		const std::optional<Transcript> expected = sample(name);
		const ProjectFiles project(entry.path(), {}, expected ? &*expected : nullptr);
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
			auto &[same, missing] = counts[kind_of(item)];
			if (unwritten(store, item)) {
				missing++;
				continue;
			}
			const std::string of = shown(item, wire::encode(item));
			CAPTURE(of);
			CHECK(shown(item, store.item(wire::encode(item))->answer) == shown(item, answered.answer));
			same++;
		}
	}
	std::ostringstream text;
	for (const auto &[kind, count] : counts) {
		text << kind << ' ' << count.first << " the same, " << count.second << " not written yet; ";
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
		const ProjectFiles project({ { "pairs.pet", text } }, nullptr);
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

// What comes of the real projects is in tests/front/real: each report with its place, but not
// what no part of the checker does yet. The GDScript classes and some of the files that the
// scripts name are not kept with them.
TEST_CASE("the solver over Lean goes through the files of real projects") {
	if (!lean_front()) {
		return;
	}
	for (const RealProject &real : real_projects()) {
		CAPTURE(real.name);
		ProjectOptions options;
		options.assume_files = true;
		ProjectFiles project(real.files, nullptr, options);
		const Run run = run_files(project);
		std::ostringstream text;
		text << run.files << " files, " << run.counts.calls << " calls, " << run.counts.given_up << " made again\n"
			 << run.reports;
		const std::string name = real.name + ".txt";
		MESSAGE(name << ": " << run.counts.questions << " questions, " << run.unwritten << " not written yet");
		const std::filesystem::path expected = "tests/front/real/" + name;
		const std::filesystem::path found = "build/tests/real/" + name;
		std::filesystem::create_directories(found.parent_path());
		std::ofstream(found, std::ios::binary) << text.str();
		if (std::filesystem::exists(expected)) {
			const wire::Bytes bytes = file_bytes(expected);
			CHECK_MESSAGE(std::string(bytes.begin(), bytes.end()) == text.str(), "compare " << expected.string() << " with " << found.string());
		}
	}
}

TEST_CASE("a type in a header is checked where nothing names the declaration") {
	if (!lean_front()) {
		return;
	}
	ProjectFiles project(FileBytes{ { "a.pet", "class Pool[T: Node]:\n\tpass\nfunc f(x: Pool[int]) -> void:\n\tpass\n" } }, nullptr);
	CHECK(run_files(project).reports == "a.pet:3: not_below at `int`: \"int\" does not extend \"Node\".\n");
}
