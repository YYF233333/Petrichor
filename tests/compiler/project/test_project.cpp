#include "base/support.h"
#include "compiler/project/project.h"
#include "doctest.h"
#include "front/lean_library.h"
#include "project/edits.h"

#include <algorithm>
#include <map>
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
			text += std::to_string(int(report.severity)) + ' ' + report.code + ' ' + placed(script.path, report) + '\n';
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
		for (int step = fuzz.count ? fuzz.count : 6; step > 0; step--) {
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
		const project::Project::Analysis analysis = both.analyze(now, {}, Urgency::Awaited);
		const project::Project::Build build = both.build(now, std::vector<std::string>(), true);
		finish(analysis);
		finish(build);
		REQUIRE(analysis.found->scripts.size() == build.found->scripts.size());
		for (size_t i = 0; i < build.found->scripts.size(); i++) {
			const front::Compiled &built = build.found->scripts[i];
			CAPTURE(built.path);
			std::set<std::string> errors;
			std::set<std::string> notices;
			for (const front::ScriptReport &report : analysis.found->scripts[i].reports) {
				const bool error = report.severity == wire::Severity::Error;
				(error ? errors : notices).insert((error ? "" : std::to_string(report.severity == wire::Severity::Hint) + report.code) + placed(built.path, report));
			}
			const std::set<std::string> refused(built.errors.begin(), built.errors.end());
			CHECK(std::includes(refused.begin(), refused.end(), errors.begin(), errors.end()));
			// Without an error in its source, a script can still lack its program: its code is not
			// supported yet, or a script that it uses has none, which is said without a place.
			for (const std::string &error : refused) {
				const bool of_program = errors.empty() && (error.find(": [unsupported] ") != std::string::npos || error.rfind(built.path + ": This script uses ", 0) == 0);
				CAPTURE(error);
				CHECK((of_program || errors.count(error) > 0));
			}
			std::set<std::string> told;
			for (const front::Notice &notice : built.notices) {
				told.insert(std::to_string(notice.hint) + notice.code + notice.text);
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
