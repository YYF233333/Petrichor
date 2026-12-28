#include "compiler/base/stack.h"
#include "compiler/front/input.h"
#include "compiler/project/project.h"
#include "doctest.h"
#include "front/call_front.h"
#include "front/known_items.h"
#include "front/lean_library.h"
#include "front/project_files.h"

#include <algorithm>
#include <fstream>
#include <map>
#include <optional>
#include <set>
#include <sstream>
#include <string_view>

using namespace petrichor::tests;
namespace base = petrichor::compiler::base;
namespace front = petrichor::compiler::front;
namespace project = petrichor::compiler::project;

namespace {

class OtherItems final : public front::Items {
	const KnownItems &all_;
	const std::vector<wire::Item> &except_;

public:
	OtherItems(const KnownItems &p_all, const std::vector<wire::Item> &p_except) :
			all_(p_all), except_(p_except) {}

	const wire::Bytes *find(const wire::Item &p_item) const override {
		return std::find(except_.begin(), except_.end(), p_item) == except_.end() ? all_.find(p_item) : nullptr;
	}
};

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

TEST_CASE("Lean on the parsed samples gives the answers worked out by hand") {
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
		const KnownItems answers(*expected);
		CHECK_FALSE(expected->items.empty());
		CHECK(base::run_on_stack(PETRICHOR_FRONT_STACK, [&] {
			CAPTURE(name);
			const auto check = [&](PetrichorFrontJob job, const wire::Bytes &input, const OtherItems &others, const wire::Item &item, const wire::Bytes &answer) {
				const Called called = call_here(job, input, &project.facts(), &others);
				if (called.status != PETRICHOR_FRONT_DONE || called.results != 1) {
					FAIL_CHECK("status " << called.status << ", results " << called.results);
					return false;
				}
				if (called.unanswered) {
					const auto *missing = std::get_if<wire::Item>(&*called.unanswered);
					FAIL_CHECK((missing ? shown(*missing, wire::encode(*missing)) : "unanswered fact"));
					return false;
				}
				CHECK_MESSAGE(called.answer == answer, shown(item, called.answer) << " expected " << shown(item, answer));
				return true;
			};
			std::set<wire::Bytes> on_cycle;
			for (const auto &cycle : expected->cycles) {
				const OtherItems others(answers, cycle);
				wire::Bytes substitutes;
				for (size_t i = 0; i < cycle.size(); i++) {
					const wire::Item &item = cycle[i];
					const std::string of = shown(item, wire::encode(item));
					CAPTURE(of);
					const wire::Bytes *answer = answers.find(item);
					const auto input = inputs.item(item);
					if (!answer || !input) {
						FAIL_CHECK("missing cycle member");
						return;
					}
					const Called called = call_here(PETRICHOR_FRONT_ITEM, *input, &project.facts(), &others);
					CHECK(called.status == PETRICHOR_FRONT_DONE);
					CHECK(called.unanswered == wire::Question(cycle[(i + 1) % cycle.size()]));
					wire::write_sized(substitutes, *answer);
					on_cycle.insert(wire::encode(item));
				}
				if (!cycle.empty() && check(PETRICHOR_FRONT_CYCLE, inputs.cycle(cycle), others, cycle.front(), substitutes)) {
					for (const wire::Item &item : cycle) {
						counts[kind_of(item)]++;
					}
				}
			}
			for (const Answered &answered : expected->items) {
				const wire::Item &item = std::get<wire::Item>(answered.question);
				const wire::Bytes key = wire::encode(item);
				if (on_cycle.count(key)) {
					continue;
				}
				const std::string of = shown(item, key);
				CAPTURE(of);
				const auto input = inputs.item(item);
				if (!input) {
					FAIL_CHECK("no parsed input");
				} else if (check(PETRICHOR_FRONT_ITEM, *input, OtherItems(answers, { item }), item, answered.answer)) {
					counts[kind_of(item)]++;
				}
			}
		}));
	}
	std::ostringstream text;
	for (const auto &[kind, count] : counts) {
		text << kind << ' ' << count << " compared; ";
	}
	MESSAGE(text.str());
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

// docs/spec 06 §6.6.2
TEST_CASE("the paths of a class are looked up at the nodes whose scripts extend it") {
	if (!lean_front()) {
		return;
	}
	const std::string ready = "func _ready() -> void:\n\tprint($Name.text)\n";
	const std::string direct = "class_name ParentActor extends Node2D\n\n" + ready;
	const std::string nested = "class_name ParentActor\n\npub class Inner extends Node2D:\n\tfunc _ready() -> void:\n\t\tprint($Name.text)\n";
	const auto scene = [](const std::string &p_node) {
		return "[gd_scene format=3]\n\n[ext_resource type=\"Script\" path=\"res://child.pet\" id=\"1\"]\n\n[node name=\"Actor\" type=\"Node2D\"]\nscript = ExtResource(\"1\")\n\n[node name=\"" + p_node + "\" type=\"Label\" parent=\".\"]\n";
	};
	struct Way {
		const char *child;
		const std::string &parent;
		const char *place;
	};
	const Way ways[] = {
		{ "extends ParentActor\n", direct, "parent.pet:4: no_node at `$Name`" },
		{ "extends \"parent.pet\"\n", direct, "parent.pet:4: no_node at `$Name`" },
		{ "extends Base\n\nconst Base = ParentActor\n", direct, "parent.pet:4: no_node at `$Name`" },
		{ "extends ParentActor.Inner\n", nested, "parent.pet:5: no_node at `$Name`" },
	};
	for (const Way &way : ways) {
		const std::string child = way.child;
		CAPTURE(child);
		for (const std::string node : { "Name", "Renamed" }) {
			CAPTURE(node);
			const std::optional<Checked> all = checked({
					{ "parent.pet", way.parent },
					{ "child.pet", child },
					{ "actor.tscn", scene(node) },
			});
			if (!all) {
				continue;
			}
			const std::string &reports = all->reports;
			CAPTURE(reports);
			if (node == "Name") {
				CHECK(reports.empty());
			} else {
				CHECK(reports.rfind(way.place, 0) == 0);
				CHECK(reports.find('\n') == reports.size() - 1);
			}
		}
	}
	// No node of the scene runs a class that its script does not extend.
	for (const std::string node : { "Name", "Renamed" }) {
		CAPTURE(node);
		const std::optional<Checked> all = checked({
				{ "parent.pet", "class_name ParentActor extends Node2D\n\nfunc _ready() -> void:\n\tprint($Name)\n" },
				{ "child.pet", "extends Node2D\n" },
				{ "actor.tscn", scene(node) },
		});
		if (all) {
			const std::string &reports = all->reports;
			CAPTURE(reports);
			CHECK(reports.find("no_node") == std::string::npos);
		}
	}
}

TEST_CASE("each class in an inheritance cycle points to its next base") {
	if (!lean_front()) {
		return;
	}
	const auto all = checked({ { "a.pet", "class_name A extends B\n" }, { "b.pet", "class_name B extends C\n" }, { "c.pet", "class_name C extends B\n" } });
	if (!all) {
		return;
	}
	const std::string &reports = all->reports;
	CAPTURE(reports);
	const auto points_to = [&](std::string_view report, std::string_view target) {
		const size_t at = reports.find(report);
		return at != std::string::npos && reports.find(target, at) < reports.find('\n', at);
	};
	CHECK(points_to("b.pet:1: cycle at `B`", "res://c.pet:1:12"));
	CHECK(points_to("c.pet:1: cycle at `C`", "res://b.pet:1:12"));
	CHECK(reports.find("a.pet:1: cycle") == std::string::npos);
}
