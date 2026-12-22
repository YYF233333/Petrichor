#include "compiler/base/stack.h"
#include "compiler/front/input.h"
#include "compiler/front/solver.h"
#include "doctest.h"
#include "front/lean_library.h"
#include "front/project_files.h"

#include <cstdlib>
#include <map>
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
	for (const front::Asked &asked : result->asked) {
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
			check_done(solver.items(items, GO));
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

namespace {

// What comes of the headers of the projects that are kept in the repository.
struct Expected {
	const char *project;
	size_t items;
	uint64_t given_up; // Calls that had to be made again.
	std::vector<std::pair<std::string, int>> reports;
};
const std::vector<Expected> EXPECTED = {
	{ "deck", 1458, 8, {} },
	{ "fps", 122, 0, {} },
	{ "breakout", 822, 0, {} },
	// The GDScript classes and two files that it names are not kept with it.
	{ "project", 2082, 6, {
								  { "no_file: There is no file \"gradient.tres\".", 1 },
								  { "no_file: There is no file \"preload_unit.gd\".", 1 },
								  { "undeclared: \"CoroutineBridge\" is not declared here.", 4 },
								  { "undeclared: \"GdViewBase\" is not declared here.", 8 },
								  { "undeclared: \"GdViewChild\" is not declared here.", 1 },
						  } },
};

} // namespace

// PETRICHOR_FRONT_PROJECTS, as in test_facts.cpp.
TEST_CASE("the solver over Lean goes through the headers of real projects") {
	const char *projects = std::getenv("PETRICHOR_FRONT_PROJECTS");
	if (!projects || !lean_front()) {
		return;
	}
	std::istringstream list(projects);
	for (std::string path; std::getline(list, path, ';');) {
		CAPTURE(path);
		ProjectOptions options;
		options.assume_files = true;
		const ProjectFiles project(path, options);
		const front::ScriptInputs inputs(project.decls());
		std::vector<wire::Item> items;
		for (const auto &script : project.decls().scripts()) {
			const std::vector<wire::Item> heads = inputs.heads(script.outline->file.index());
			items.insert(items.end(), heads.begin(), heads.end());
		}
		front::Store store;
		front::Solver solver(lean_front(), store);
		CHECK(base::run_on_stack(PETRICHOR_FRONT_STACK, [&] {
			solver.set_state(project.facts(), inputs);
			check_done(solver.items(items, GO));
		}));
		size_t missing = 0;
		std::map<std::string, int> texts;
		for (const wire::Item &item : items) {
			const front::Result *result = store.item(wire::encode(item));
			if (unwritten(store, item)) {
				missing++;
				continue;
			}
			for (const wire::Shown &report : said_of(store, *result).reports) {
				texts[report.code + ": " + report.text]++;
			}
		}
		const front::Solver::Counts &counts = solver.counts();
		std::ostringstream text;
		text << path << ": " << items.size() << " items, " << missing << " not written yet, " << counts.calls << " calls, " << counts.given_up << " given up, " << counts.questions << " questions";
		for (const auto &[report, count] : texts) {
			text << "\n    " << count << " x " << report;
		}
		MESSAGE(text.str());
		for (const Expected &expected : EXPECTED) {
			if (std::filesystem::path(path).filename() == expected.project) {
				CHECK(items.size() == expected.items);
				CHECK(counts.given_up == expected.given_up);
				CHECK(std::vector<std::pair<std::string, int>>(texts.begin(), texts.end()) == expected.reports);
			}
		}
	}
}
