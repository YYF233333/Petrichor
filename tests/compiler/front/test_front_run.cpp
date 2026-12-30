#include "doctest.h"
#include "front/lean_library.h"

#include <fstream>
#include <set>
#include <string_view>

using namespace petrichor::tests;
namespace front = petrichor::compiler::front;

namespace {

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

Checked checked(const FileBytes &p_files) {
	const auto found = check_project(p_files);
	constexpr size_t SCHEME = std::string_view("res://").size();
	Checked all;
	for (const front::CheckedScript &script : found->scripts) {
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
	for (const front::SceneReport &scene : *found->scenes) {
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

// tests/front/real has how many scripts each project has, and behind that its reports. Without an
// engine nobody reads a model such as a `.glb`, so what rests on one in a scene is not checked
// here. That is said and is no report: only a run in the editor can show it to be right.
TEST_CASE("the check of real projects gives the reports that are written down") {
	if (!lean_front()) {
		return;
	}
	const char *configured = std::getenv("PETRICHOR_FRONT_PROJECTS");
	if (configured && std::string_view(configured) == "none") {
		MESSAGE("PETRICHOR_FRONT_PROJECTS=none, skipping real project front check");
		return;
	}
	const std::vector<RealProject> projects = real_projects();
	CHECK_MESSAGE(!projects.empty(), "set PETRICHOR_FRONT_PROJECTS to what `python tests/compiler/real_projects.py` prints, or `none` to skip");
	for (const RealProject &real : projects) {
		CAPTURE(real.name);
		CHECK_MESSAGE(!real.files.empty(), real.name << " is not prepared, see tests/compiler/real_projects.py");
		if (real.files.empty()) {
			continue;
		}
		const Checked all = checked(real.files);
		const std::string text = std::to_string(all.scripts) + " scripts\n" + all.reports;
		const std::string name = real.name + ".txt";
		MESSAGE(name << ": " << all.of_scripts << " reports in " << all.scripts << " scripts, " << all.unsupported << " of them of what is not supported; "
					 << all.of_scenes << " reports in " << all.scenes << " scenes, resources and settings; "
					 << all.unchecked << " parts in " << all.open << " of these NOT checked" << all.gaps);
		const std::filesystem::path expected = "tests/front/real/" + name;
		const std::filesystem::path found = "build/tests/real/" + name;
		std::filesystem::create_directories(found.parent_path());
		std::ofstream(found, std::ios::binary) << text;
		const auto bytes = file_bytes(expected);
		CHECK_MESSAGE(std::string(bytes.begin(), bytes.end()) == text, "compare " << expected.string() << " with " << found.string());
	}
}

TEST_CASE("a type in a header is checked where nothing names the declaration") {
	if (!lean_front()) {
		return;
	}
	const Checked all = checked({ { "a.pet", "class Pool[T: Node]:\n\tpass\nfunc f(x: Pool[int]) -> void:\n\tpass\n" } });
	CHECK(all.reports == "a.pet:3: not_below at `int`: \"int\" does not extend \"Node\".\n");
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
			const Checked all = checked({
					{ "parent.pet", way.parent },
					{ "child.pet", child },
					{ "actor.tscn", scene(node) },
			});
			const std::string &reports = all.reports;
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
		const Checked all = checked({
				{ "parent.pet", "class_name ParentActor extends Node2D\n\nfunc _ready() -> void:\n\tprint($Name)\n" },
				{ "child.pet", "extends Node2D\n" },
				{ "actor.tscn", scene(node) },
		});
		const std::string &reports = all.reports;
		CAPTURE(reports);
		CHECK(reports.find("no_node") == std::string::npos);
	}
}

TEST_CASE("each class in an inheritance cycle points to its next base") {
	if (!lean_front()) {
		return;
	}
	const auto all = checked({ { "a.pet", "class_name A extends B\n" }, { "b.pet", "class_name B extends C\n" }, { "c.pet", "class_name C extends B\n" } });
	const std::string &reports = all.reports;
	CAPTURE(reports);
	const auto points_to = [&](std::string_view report, std::string_view target) {
		const size_t at = reports.find(report);
		return at != std::string::npos && reports.find(target, at) < reports.find('\n', at);
	};
	CHECK(points_to("b.pet:1: cycle at `B`", "res://c.pet:1:12"));
	CHECK(points_to("c.pet:1: cycle at `C`", "res://b.pet:1:12"));
	CHECK(reports.find("a.pet:1: cycle") == std::string::npos);
}
