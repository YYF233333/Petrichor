#pragma once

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
			front_(p_front) {}

	// Any thread may use both.
	base::ProjectTables &tables() { return tables_; }
	snapshot::InputStore &inputs() { return inputs_; }

	template <typename Found>
	struct Asked {
		front::Ticket ticket;
		// Read only after the ticket returns Done.
		std::shared_ptr<const Found> found;
	};
	using Analysis = Asked<front::CheckAnswer>;
	using Build = Asked<front::BuildAnswer>;

	// May request binary scene models through Needs.
	Analysis analyze(std::shared_ptr<const snapshot::Snapshot> p_snapshot, std::vector<std::string> p_skipped, front::Worker::Urgency p_urgency);

	// As analyze does. Without p_skipped the file scan is incomplete. Binary contents remain unknown.
	Build build(std::shared_ptr<const snapshot::Snapshot> p_snapshot, std::optional<std::vector<std::string>> p_skipped, bool p_debug);

	front::Ticket run(front::Job p_job) { return worker_.post(std::move(p_job), front::Worker::Urgency::Awaited); }

	// Stop before unloading Lean.
	void stop() { worker_.stop(); }

private:
	struct Request {
		PetrichorFrontJob job;
		std::shared_ptr<const snapshot::Snapshot> snapshot;
		std::optional<std::vector<std::string>> skipped;
		bool debug;
		const snapshot::InputStore *models;
	};
	template <typename Found>
	using Read = std::string (*)(const front::wire::Bytes &, const std::vector<front::Source> &, Found &);
	template <typename Found>
	Asked<Found> ask(Request p_request, Read<Found> p_read, front::Worker::Urgency p_urgency);

	PetrichorFront front_;
	base::ProjectTables tables_;
	snapshot::InputStore inputs_;
	// Worker thread only.
	std::shared_ptr<const engine::HostFacts> host_;
	InputReader reader_{ tables_ };
	// Last, so that the thread has ended when the others go.
	front::Worker worker_;
};

} // namespace petrichor::compiler::project
