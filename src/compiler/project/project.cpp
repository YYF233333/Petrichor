#include "compiler/project/project.h"

namespace petrichor::compiler::project {

using front::Ended;

template <typename Found>
Project::Asked<Found> Project::ask(Request p_request, Read<Found> p_read, front::Worker::Urgency p_urgency) {
	const auto found = std::make_shared<Found>();
	front::Job job = [this, request = std::move(p_request), p_read, found](const front::StopFlag &p_stop) -> Ended {
		const snapshot::Snapshot &snapshot = *request.snapshot;
		Input input = reader_.read(snapshot, request.skipped.value_or(std::vector<std::string>()), request.models);
		if (!input.needs.empty()) {
			return front::Needs{ std::move(input.needs) };
		}
		// Nothing here asks since when an answer is the same, which the last argument is for.
		host_ = std::make_shared<const engine::HostFacts>(tables_, request.snapshot, inputs_, engine::ForeignScripts::Named(), host_.get(), 1);
		const front::wire::Bytes bytes = front::build_input(request.debug, input.sources, request.skipped ? &input.world : nullptr, snapshot.engine());
		front::wire::Bytes answer;
		Ended ended = front::run_project(front_, request.job, front::BuildFacts(tables_, snapshot, host_), bytes, p_stop, answer);
		if (!std::holds_alternative<front::Done>(ended)) {
			return ended;
		}
		if (std::string why = p_read(answer, input.sources, *found); !why.empty()) {
			return front::Failed{ std::move(why) };
		}
		return ended;
	};
	return { worker_.post(std::move(job), p_urgency), found };
}

Project::Analysis Project::analyze(std::shared_ptr<const snapshot::Snapshot> p_snapshot, std::vector<std::string> p_skipped, front::Worker::Urgency p_urgency) {
	// Checked as the editor builds what it runs.
	return ask<front::CheckAnswer>({ PETRICHOR_FRONT_CHECK, std::move(p_snapshot), std::move(p_skipped), true, &inputs_ }, front::read_check, p_urgency);
}

Project::Build Project::build(std::shared_ptr<const snapshot::Snapshot> p_snapshot, std::optional<std::vector<std::string>> p_skipped, bool p_debug) {
	const snapshot::InputStore *models = p_skipped ? &inputs_ : nullptr;
	return ask<front::BuildAnswer>({ PETRICHOR_FRONT_BUILD, std::move(p_snapshot), std::move(p_skipped), p_debug, models }, front::read_build, front::Worker::Urgency::Awaited);
}

} // namespace petrichor::compiler::project
