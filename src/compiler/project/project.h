#pragma once

// A project as the editor works on it: the front end's thread (front/worker.h), which goes
// from one state to the next and keeps all that it has worked out.
//
// Whoever wants something of it names the snapshot that it is to be about. What was worked
// out for one snapshot also counts for the next, as far as the files are the same. So there
// is one project for what is on the disk and for what stands in the editor.

#include "compiler/base/diagnostic.h"
#include "compiler/front/build.h"
#include "compiler/front/worker.h"
#include "compiler/project/input.h"
#include "compiler/project/state.h"

#include <memory>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace petrichor::compiler::project {

// What comes of a script.
struct Checked {
	base::FileId file;
	std::vector<base::Diagnostic> reports;
};

// A scene or resource file, or without one the autoloads of the project's settings.
struct CheckedSaved {
	std::optional<base::FileId> file;
	std::vector<base::Diagnostic> reports;
};

struct Checks {
	// It has the texts, lines and declarations that the reports point into.
	std::shared_ptr<const State> state;
	// In the order in which they were asked for. A file that is no script in the snapshot is
	// left out.
	std::vector<Checked> files;
	// The autoloads and every scene and resource, where all scripts were asked for. Two can
	// have the same report, about an animation that both of them use.
	std::vector<CheckedSaved> saved;
};

class Project {
public:
	explicit Project(PetrichorFront p_front);

	// Any thread may use both.
	base::ProjectTables &tables() { return tables_; }
	snapshot::InputStore &inputs() { return inputs_; }

	struct Check {
		front::Ticket ticket;
		// To be read once the ticket has ended as Done. Empty before, and after any other
		// end.
		std::shared_ptr<const Checks> found;
	};
	// Works these scripts out, or without a list all that the project has. Any thread may ask. Of a check
	// in the background nobody needs the result once the files are others: whoever posts the
	// next one drops the last, or the project goes back to the older state for it.
	Check check(std::shared_ptr<const snapshot::Snapshot> p_snapshot, std::optional<std::vector<base::FileId>> p_files, front::Worker::Urgency p_urgency);

	struct Analysis {
		front::Ticket ticket;
		// To be read once the ticket has ended as Done. Without scripts before, and after any
		// other end.
		std::shared_ptr<const front::CheckAnswer> found;
	};
	// Checks all scripts and scenes of the snapshot by the rules of a build, and makes no
	// program. `p_skipped` is World::skipped. It asks for the models of binary files that are
	// not in `inputs` yet, and has nothing to say before they are.
	Analysis analyze(std::shared_ptr<const snapshot::Snapshot> p_snapshot, std::vector<std::string> p_skipped, front::Worker::Urgency p_urgency);

	struct Build {
		front::Ticket ticket;
		// To be read once the ticket has ended as Done.
		std::shared_ptr<const front::BuildAnswer> found;
	};
	// Compiles all scripts of the project, and checks its scenes against them. The snapshot
	// answers for the engine, and for the names of autoloads and of classes of other languages;
	// the scripts and scenes in it are not looked at. Somebody waits for it.
	Build build(std::shared_ptr<const snapshot::Snapshot> p_snapshot, std::vector<front::Source> p_sources, std::optional<front::World> p_world, bool p_debug);

	// Runs something else on the thread, after the checks that were posted as Awaited before.
	front::Ticket run(front::Job p_job) { return worker_.post(std::move(p_job), front::Worker::Urgency::Awaited); }

	// Ends every job, and waits for the thread. Only then may the Lean library go.
	void stop() { worker_.stop(); }

private:
	const std::shared_ptr<const State> &go_to(front::Bench &r_bench, const std::shared_ptr<const snapshot::Snapshot> &p_snapshot);
	// A call about the whole project, with the engine that the snapshot has.
	front::Ended call(PetrichorFrontJob p_job, const std::shared_ptr<const snapshot::Snapshot> &p_snapshot, const front::wire::Bytes &p_input, const front::StopFlag &p_stop, front::wire::Bytes &r_answer);

	PetrichorFront front_;
	base::ProjectTables tables_;
	snapshot::InputStore inputs_;
	// Of the worker's thread alone: the solver's state.
	std::shared_ptr<const State> state_;
	uint64_t state_inputs_ = 0; // What was there when it was made (`InputStore::count`).
	// Of the last call about the whole project, which has the engine's tables for the next one.
	std::shared_ptr<const engine::HostFacts> host_;
	InputReader reader_{ tables_ };
	// Last, so that the thread has ended when the others go.
	front::Worker worker_;
};

} // namespace petrichor::compiler::project
