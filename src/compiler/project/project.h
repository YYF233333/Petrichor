#pragma once

// A project as the editor works on it: the front end's thread (front/worker.h), and what it
// keeps from one call about the whole project to the next.
//
// Whoever wants something of it names the snapshot that it is to be about, so there is one
// project for what is on the disk and for what stands in the editor.

#include "compiler/front/build.h"
#include "compiler/front/worker.h"
#include "compiler/project/input.h"

#include <memory>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace petrichor::compiler::project {

class Project {
public:
	explicit Project(PetrichorFront p_front) :
			front_(p_front), worker_(p_front) {}

	// Any thread may use both.
	base::ProjectTables &tables() { return tables_; }
	snapshot::InputStore &inputs() { return inputs_; }

	template <typename Found>
	struct Asked {
		front::Ticket ticket;
		// To be read once the ticket has ended as Done. Without scripts before, and after any
		// other end.
		std::shared_ptr<const Found> found;
	};
	using Analysis = Asked<front::CheckAnswer>;
	using Build = Asked<front::BuildAnswer>;

	// Checks all scripts and scenes of the snapshot by the rules of a build, and makes no
	// program. `p_skipped` is World::skipped. It asks for the models of binary files that are
	// not in `inputs` yet, and has nothing to say before they are. Any thread may ask.
	Analysis analyze(std::shared_ptr<const snapshot::Snapshot> p_snapshot, std::vector<std::string> p_skipped, front::Worker::Urgency p_urgency);

	// Compiles all scripts of the snapshot, and checks its scenes against them. Without
	// `p_skipped` the rest of the project is not known yet, and nothing is said of it. What is
	// in binary files stays unknown. Somebody waits for it.
	Build build(std::shared_ptr<const snapshot::Snapshot> p_snapshot, std::optional<std::vector<std::string>> p_skipped, bool p_debug);

	// Runs something else on the thread, after the checks that were posted as Awaited before.
	front::Ticket run(front::Job p_job) { return worker_.post(std::move(p_job), front::Worker::Urgency::Awaited); }

	// Ends every job, and waits for the thread. Only then may the Lean library go.
	void stop() { worker_.stop(); }

private:
	struct Request {
		PetrichorFrontJob job;
		std::shared_ptr<const snapshot::Snapshot> snapshot;
		std::optional<std::vector<std::string>> skipped;
		bool debug;
		const snapshot::InputStore *models; // As InputReader::read takes them.
	};
	template <typename Found>
	using Read = std::string (*)(const front::wire::Bytes &, const std::vector<front::Source> &, Found &);
	template <typename Found>
	Asked<Found> ask(Request p_request, Read<Found> p_read, front::Worker::Urgency p_urgency);

	PetrichorFront front_;
	base::ProjectTables tables_;
	snapshot::InputStore inputs_;
	// Of the worker's thread alone. The facts of the last call have the engine's tables for the
	// next one.
	std::shared_ptr<const engine::HostFacts> host_;
	InputReader reader_{ tables_ };
	// Last, so that the thread has ended when the others go.
	front::Worker worker_;
};

} // namespace petrichor::compiler::project
