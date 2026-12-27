#include "base/support.h"
#include "compiler/project/project.h"
#include "doctest.h"
#include "front/lean_library.h"
#include "project/edits.h"

#include <map>
#include <optional>
#include <random>
#include <set>
#include <string>
#include <vector>

// The project that the editor works on (compiler/project/project.h), as the editor uses it:
// checks that somebody waits for beside one of all files in the background, for what is on
// the disk and for what stands in the editor, some of them dropped.

using namespace petrichor::tests;
namespace front = petrichor::compiler::front;
namespace project = petrichor::compiler::project;
namespace scene = petrichor::compiler::scene;
namespace snapshot = petrichor::compiler::snapshot;
using Urgency = front::Worker::Urgency;

namespace {

using Results = std::map<std::string, std::string>;

// The reports of each script, scene, resource and the project settings, by path.
Results results_of(const project::Checks &p_checks, const base::ProjectTables &p_tables) {
	Results results;
	for (const project::Checked &file : p_checks.files) {
		std::string text;
		for (const base::Diagnostic &report : file.reports) {
			text += shown(report, p_tables) + '\n';
		}
		CHECK(results.emplace(p_tables.paths.text(file.file), text).second);
	}
	for (const project::CheckedSaved &saved : p_checks.saved) {
		std::string text;
		for (const base::Diagnostic &report : saved.reports) {
			text += report.location.file.is_valid() ? shown(report, p_tables) + '\n' : report.message + '\n';
		}
		CHECK(results.emplace("saved " + (saved.file ? std::string(p_tables.paths.text(*saved.file)) : "settings"), text).second);
	}
	return results;
}

Results done(const project::Project::Check &p_check, const base::ProjectTables &p_tables) {
	const front::Ended &ended = p_check.ticket.wait();
	if (const front::Failed *failed = std::get_if<front::Failed>(&ended)) {
		FAIL_CHECK(failed->why);
	}
	REQUIRE(std::holds_alternative<front::Done>(ended));
	REQUIRE(p_check.found->state);
	return results_of(*p_check.found, p_tables);
}

// What a project says that has seen nothing else.
Results from_nothing(const FileBytes &p_files) {
	project::Project other(lean_front());
	return done(other.check(snapshot_of(p_files, other.tables()), std::nullopt, Urgency::Awaited), other.tables());
}

// As a build writes it.
std::string placed(const std::string &p_path, const front::ScriptReport &p_report) {
	return p_path + (p_report.at ? ":" + std::to_string(p_report.at->line) + ":" + std::to_string(p_report.at->column) : "") + ": " + p_report.text;
}

void add_scenes(const std::vector<front::SceneReport> &p_scenes, Results &r_results) {
	for (const front::SceneReport &scene : p_scenes) {
		std::string text;
		for (const front::SceneReport::Fault &fault : scene.errors) {
			text += fault.code + ' ' + fault.text + '\n';
		}
		for (const front::Notice &notice : scene.notices) {
			text += notice.code + ' ' + notice.text + '\n';
		}
		for (const front::SceneReport::Gap &gap : scene.gaps) {
			text += gap.text + '\n';
		}
		CHECK(r_results.emplace("saved " + scene.path, text).second);
	}
}

template <typename Asked>
void finish(const Asked &p_asked) {
	const front::Ended &ended = p_asked.ticket.wait();
	if (const front::Failed *failed = std::get_if<front::Failed>(&ended)) {
		FAIL_CHECK(failed->why);
	}
	REQUIRE(std::holds_alternative<front::Done>(ended));
}

Results done(const project::Project::Analysis &p_analysis) {
	finish(p_analysis);
	Results results;
	for (const front::CheckedScript &script : p_analysis.found->scripts) {
		std::string text;
		for (const front::ScriptReport &report : script.reports) {
			CHECK(report.code.empty() == (report.severity == base::Severity::Error));
			text += report.code + ' ' + placed(script.path, report) + '\n';
		}
		CHECK(results.emplace(script.path, text).second);
	}
	REQUIRE(p_analysis.found->scenes);
	add_scenes(*p_analysis.found->scenes, results);
	return results;
}

Results analyzed_from_nothing(const FileBytes &p_files) {
	project::Project other(lean_front());
	return done(other.analyze(snapshot_of(p_files, other.tables()), {}, Urgency::Awaited));
}

} // namespace

TEST_CASE("an analysis gives what a new project would, whatever was asked before") {
	if (!lean_front()) {
		return;
	}
	const FuzzSettings fuzz = fuzz_settings();
	int dropped = 0;
	int finished = 0;
	for (const std::string folder : { "tests/front/projects/legal", "tests/front/projects/names", "tests/front/projects/scene", "tests/compiler/syntax-inputs/ring/breakout" }) {
		CAPTURE(folder);
		const uint64_t seed = fuzz.count ? fuzz.seed : 1;
		std::mt19937_64 random(seed);
		const auto below = [&](size_t p_count) { return size_t(random() % p_count); };
		Edits edits(files_in(folder), seed);
		project::Project edited(lean_front());
		base::ProjectTables &tables = edited.tables();
		std::shared_ptr<const snapshot::Snapshot> disk = snapshot_of(edits.files(), tables);
		Results on_disk = analyzed_from_nothing(edits.files());
		project::Project::Analysis all = edited.analyze(disk, {}, Urgency::Background);
		std::string changes;
		for (int step = fuzz.count ? fuzz.count : 3; step > 0; step--) {
			changes += '\n' + edits.step();
			CAPTURE(changes);
			const std::shared_ptr<const snapshot::Snapshot> now = snapshot_of(edits.files(), tables);
			const Results expected = analyzed_from_nothing(edits.files());
			const project::Project::Analysis typed = edited.analyze(now, {}, Urgency::Awaited);
			// Nobody needs this one any more, as when somebody types on.
			edited.analyze(now, {}, Urgency::Awaited).ticket.drop();
			CHECK(done(typed) == expected);
			// That of the disk goes on as if nothing had been between.
			if (below(3) == 0) {
				all.ticket.drop();
				const bool gone = std::holds_alternative<front::Dropped>(all.ticket.wait());
				dropped += gone;
				CHECK(gone == all.found->scripts.empty());
			} else {
				finished++;
				CHECK(done(all) == on_disk);
			}
			if (below(2)) { // Saved.
				disk = now;
				on_disk = expected;
			}
			all = edited.analyze(disk, {}, Urgency::Background);
		}
		CHECK(done(all) == on_disk);
	}
	MESSAGE(finished << " analyses in the background ended, " << dropped << " were dropped before");
}

// docs/spec 07 §7.1.2: on one snapshot the editor and a build say the same.
TEST_CASE("an analysis says of the sources what a build does") {
	if (!lean_front()) {
		return;
	}
	for (const std::string folder : { "tests/front/projects/legal", "tests/front/projects/names", "tests/front/projects/scene", "tests/compiler/syntax-inputs/ring/breakout" }) {
		CAPTURE(folder);
		project::Project both(lean_front());
		const std::shared_ptr<const snapshot::Snapshot> now = snapshot_of(files_in(folder), both.tables());
		const project::Input input = project::InputReader(both.tables()).read(*now, {}, nullptr);
		const project::Project::Analysis analysis = both.analyze(now, {}, Urgency::Awaited);
		const project::Project::Build build = both.build(now, input.sources, input.world, true);
		finish(analysis);
		finish(build);
		REQUIRE(analysis.found->scripts.size() == build.found->scripts.size());
		for (size_t i = 0; i < build.found->scripts.size(); i++) {
			const front::Compiled &built = build.found->scripts[i];
			CAPTURE(built.path);
			std::set<std::string> errors;
			std::set<std::string> notices;
			for (const front::ScriptReport &report : analysis.found->scripts[i].reports) {
				(report.severity == base::Severity::Error ? errors : notices).insert(placed(built.path, report));
			}
			// Without an error in its source, a script can still lack its program.
			if (!errors.empty()) {
				CHECK(errors == std::set<std::string>(built.errors.begin(), built.errors.end()));
			}
			std::set<std::string> told;
			for (const front::Notice &notice : built.notices) {
				told.insert(notice.text);
			}
			CHECK(notices == told);
		}
		REQUIRE(analysis.found->scenes);
		REQUIRE(build.found->scenes);
		Results of_analysis;
		Results of_build;
		add_scenes(*analysis.found->scenes, of_analysis);
		add_scenes(*build.found->scenes, of_build);
		CHECK(of_analysis == of_build);
	}
}

TEST_CASE("an analysis that waits for the engine's model of a scene goes on once it is there") {
	if (!lean_front()) {
		return;
	}
	project::Project project(lean_front());
	base::ProjectTables &tables = project.tables();
	const FileBytes files{ { "gate.pet", "extends Node2D\nfunc open() -> void:\n\t$Door.queue_free()\n" }, { "gate.scn", "" } };
	const base::FileId file = tables.paths.intern("res://gate.scn");
	std::shared_ptr<const snapshot::Snapshot> now = snapshot_of(files, tables);
	for (const std::string node : { "Window", "Door" }) {
		CAPTURE(node);
		// Another version of the file, which nobody has read.
		snapshot::SnapshotBuilder builder(tables.paths, *now, now->revision() + 1, snapshot::Snapshot::View::Disk);
		snapshot::FileEntry entry;
		entry.path = file;
		entry.kind = snapshot::FileKind::BinaryScene;
		entry.content = base::fingerprint_of(node);
		builder.set_file(entry);
		now = builder.build();
		const project::Project::Analysis waiting = project.analyze(now, {}, Urgency::Awaited);
		const front::Needs *needs = std::get_if<front::Needs>(&waiting.ticket.wait());
		REQUIRE(needs);
		REQUIRE(needs->inputs.size() == 1);
		const snapshot::SceneModelRequest *request = std::get_if<snapshot::SceneModelRequest>(&needs->inputs[0]);
		REQUIRE(request);
		CHECK(request->path == file);
		CHECK(request->content == entry.content);
		const auto text = base::SourceText::make("[gd_scene format=3]\n[ext_resource type=\"Script\" path=\"res://gate.pet\" id=\"1\"]\n[node name=\"Gate\" type=\"Node2D\"]\nscript = ExtResource(\"1\")\n[node name=\"" + node + "\" type=\"Node\" parent=\".\"]\n");
		const auto model = std::make_shared<scene::SceneModel>(*scene::read_text({ file, "" }, *text));
		model->origin = scene::Origin::Engine;
		model->content = entry.content;
		project.inputs().put_scene_model(model);
		// Of the same snapshot.
		const Results results = done(project.analyze(now, {}, Urgency::Awaited));
		const std::string &said = results.at("res://gate.pet");
		CHECK((said.find("res://gate.pet:3:") != std::string::npos && said.find("\"Door\"") != std::string::npos) == (node == "Window"));
	}
}

TEST_CASE("a project gives what a new one would, whatever it is asked and in which order") {
	if (!lean_front()) {
		return;
	}
	const FuzzSettings fuzz = fuzz_settings();
	int dropped = 0;
	int finished = 0;
	for (const std::string folder : { "tests/front/projects/legal", "tests/front/projects/names", "tests/front/projects/scene", "tests/compiler/syntax-inputs/ring/breakout" }) {
		CAPTURE(folder);
		const uint64_t seed = fuzz.count ? fuzz.seed : 1;
		std::mt19937_64 random(seed);
		const auto below = [&](size_t p_count) { return size_t(random() % p_count); };
		Edits edits(files_in(folder), seed);
		project::Project edited(lean_front());
		base::ProjectTables &tables = edited.tables();
		std::shared_ptr<const snapshot::Snapshot> disk = snapshot_of(edits.files(), tables);
		Results on_disk = from_nothing(edits.files());
		project::Project::Check all = edited.check(disk, std::nullopt, Urgency::Background);
		std::string changes;
		for (int step = fuzz.count ? fuzz.count : 6; step > 0; step--) {
			changes += '\n' + edits.step();
			CAPTURE(changes);
			const std::shared_ptr<const snapshot::Snapshot> now = snapshot_of(edits.files(), tables);
			const Results expected = from_nothing(edits.files());
			// A few files, as they are open in the editor. Some of them are no scripts.
			std::vector<base::FileId> open;
			Results of_open;
			for (const base::FileId file : now->files()) {
				if (below(3) == 0) {
					open.push_back(file);
					if (const auto found = expected.find(std::string(tables.paths.text(file))); found != expected.end()) {
						of_open.insert(*found);
					}
				}
			}
			const project::Project::Check typed = edited.check(now, open, Urgency::Awaited);
			// Nobody needs this one any more, as when somebody types on.
			edited.check(now, open, Urgency::Awaited).ticket.drop();
			CHECK(done(typed, tables) == of_open);
			// That of the disk goes on as if nothing had been between.
			if (below(3) == 0) {
				all.ticket.drop();
				const bool gone = std::holds_alternative<front::Dropped>(all.ticket.wait());
				dropped += gone;
				CHECK(gone == !all.found->state);
			} else {
				finished++;
				CHECK(done(all, tables) == on_disk);
			}
			if (below(2)) { // Saved.
				disk = now;
				on_disk = expected;
			}
			all = edited.check(disk, std::nullopt, Urgency::Background);
		}
		CHECK(done(all, tables) == on_disk);
	}
	MESSAGE(finished << " checks in the background ended, " << dropped << " were dropped before");
}

TEST_CASE("a check that waits for the engine's model of a scene goes on once it is there") {
	if (!lean_front()) {
		return;
	}
	project::Project project(lean_front());
	base::ProjectTables &tables = project.tables();
	const FileBytes files{ { "gate.pet", "extends Node2D\nfunc open() -> void:\n\t$Door.queue_free()\n" }, { "gate.scn", "" } };
	const base::FileId file = tables.paths.intern("res://gate.scn");
	const std::vector<base::FileId> scripts{ tables.paths.intern("res://gate.pet") };
	std::shared_ptr<const snapshot::Snapshot> now = snapshot_of(files, tables);
	for (const std::string node : { "Window", "Door" }) {
		CAPTURE(node);
		// Another version of the file, which nobody has read.
		snapshot::SnapshotBuilder builder(tables.paths, *now, now->revision() + 1, snapshot::Snapshot::View::Disk);
		snapshot::FileEntry entry;
		entry.path = file;
		entry.kind = snapshot::FileKind::BinaryScene;
		entry.content = base::fingerprint_of(node);
		builder.set_file(entry);
		now = builder.build();
		const project::Project::Check waiting = project.check(now, scripts, Urgency::Awaited);
		const front::Needs *needs = std::get_if<front::Needs>(&waiting.ticket.wait());
		REQUIRE(needs);
		REQUIRE(needs->inputs.size() == 1);
		const snapshot::SceneModelRequest *request = std::get_if<snapshot::SceneModelRequest>(&needs->inputs[0]);
		REQUIRE(request);
		CHECK(request->path == file);
		CHECK(request->content == entry.content);
		const auto text = base::SourceText::make("[gd_scene format=3]\n[ext_resource type=\"Script\" path=\"res://gate.pet\" id=\"1\"]\n[node name=\"Gate\" type=\"Node2D\"]\nscript = ExtResource(\"1\")\n[node name=\"" + node + "\" type=\"Node\" parent=\".\"]\n");
		const auto model = std::make_shared<scene::SceneModel>(*scene::read_text({ file, "" }, *text));
		model->origin = scene::Origin::Engine;
		model->content = entry.content;
		project.inputs().put_scene_model(model);
		// Of the same snapshot.
		const Results results = done(project.check(now, scripts, Urgency::Awaited), tables);
		CHECK((results.at("res://gate.pet").find("no_node") != std::string::npos) == (node == "Window"));
	}
}
