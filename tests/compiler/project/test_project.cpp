#include "base/support.h"
#include "compiler/project/project.h"
#include "doctest.h"
#include "front/lean_library.h"
#include "project/edits.h"

#include <map>
#include <optional>
#include <random>
#include <string>
#include <vector>

// The project that the editor works on (compiler/project/project.h), as the editor uses it:
// checks that somebody waits for beside one of all files in the background, for what is on
// the disk and for what stands in the editor, some of them dropped.

using namespace petrichor::tests;
namespace front = petrichor::compiler::front;
namespace project = petrichor::compiler::project;
namespace snapshot = petrichor::compiler::snapshot;
using Urgency = front::Worker::Urgency;

namespace {

using Results = std::map<std::string, std::string>;

// The reports and the program of each script, by its path, and the reports of everything
// else that was checked.
Results results_of(const project::Checks &p_checks, const base::ProjectTables &p_tables) {
	Results results;
	for (const project::Checked &file : p_checks.files) {
		std::string text(file.artifact.begin(), file.artifact.end());
		for (const base::Diagnostic &report : file.reports) {
			// What no part of the checker does yet says so in the item that needs it, and some
			// items are asked for by scenes and autoloads alone.
			if (report.code != "internal" || report.message.find(": not written yet") == std::string::npos) {
				text += '\n' + shown(report, p_tables);
			}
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

} // namespace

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
