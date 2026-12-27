#include "compiler/project/project.h"

#include "compiler/front/reports.h"

namespace petrichor::compiler::project {

using front::Ended;

Project::Project(PetrichorFront p_front) :
		front_(p_front), worker_(p_front) {}

const std::shared_ptr<const State> &Project::go_to(front::Bench &r_bench, const std::shared_ptr<const snapshot::Snapshot> &p_snapshot) {
	const uint64_t inputs = inputs_.count();
	if (state_ && &state_->snapshot() == p_snapshot.get() && inputs == state_inputs_) {
		return state_;
	}
	state_inputs_ = inputs;
	// A job that gives way meanwhile is not missed: whatever comes next needs these texts
	// parsed too.
	auto next = std::make_shared<const State>(State::Shared{ &tables_, &inputs_ }, p_snapshot, state_.get());
	r_bench.solver.set_state(next->facts(), next->inputs());
	bool gone = false;
	std::vector<uint32_t> files;
	if (state_) {
		for (const outline::Script &script : state_->scripts()) {
			gone = gone || !next->decls().script(script.outline->file.index());
		}
	}
	if (gone) {
		for (const outline::Script &script : next->scripts()) {
			files.push_back(script.outline->file.index());
		}
		for (const base::FileId file : p_snapshot->files()) {
			files.push_back(file.index());
		}
		r_bench.store.retain(files);
	}
	state_ = std::move(next);
	return state_;
}

Project::Check Project::check(std::shared_ptr<const snapshot::Snapshot> p_snapshot, std::optional<std::vector<base::FileId>> p_files, front::Worker::Urgency p_urgency) {
	const auto found = std::make_shared<Checks>();
	front::Job job = [this, snapshot = std::move(p_snapshot), wanted = std::move(p_files), found](front::Bench &r_bench) -> Ended {
		const std::shared_ptr<const State> state = go_to(r_bench, snapshot);
		std::vector<uint32_t> files;
		if (wanted) {
			for (const base::FileId file : *wanted) {
				if (state->decls().script(file.index())) {
					files.push_back(file.index());
				}
			}
		} else {
			for (const base::FileId file : snapshot->files()) {
				if (state->decls().script(file.index())) {
					files.push_back(file.index());
				}
			}
		}
		Ended ended = r_bench.solver.files(files, r_bench.stop);
		if (!std::holds_alternative<front::Done>(ended)) {
			return ended;
		}
		const scene::SceneFacts &scenes = *state->facts().parts().scenes;
		std::vector<std::optional<uint32_t>> saved;
		if (!wanted) {
			saved.push_back(std::nullopt);
			const std::vector<uint32_t> all = scenes.files();
			saved.insert(saved.end(), all.begin(), all.end());
			ended = r_bench.solver.saved(saved, r_bench.stop);
			if (!std::holds_alternative<front::Done>(ended)) {
				return ended;
			}
		}
		const front::Places places(tables_, state->decls(), &scenes);
		for (const uint32_t file : files) {
			found->files.push_back({ tables_.paths.at(file), front::reports_of(file, r_bench.store, places, state->decls()) });
		}
		for (const std::optional<uint32_t> file : saved) {
			found->saved.push_back({ file ? std::optional<base::FileId>(tables_.paths.at(*file)) : std::nullopt, front::reports_of_saved(file, r_bench.store, places) });
		}
		found->state = state;
		return ended;
	};
	return { worker_.post(std::move(job), p_urgency), found };
}

Ended Project::call(PetrichorFrontJob p_job, const std::shared_ptr<const snapshot::Snapshot> &p_snapshot, const front::wire::Bytes &p_input, const front::StopFlag &p_stop, front::wire::Bytes &r_answer) {
	// Not from a State, for which C++ would parse every script too: Lean reads them itself.
	// So the state that the checks go on from stays. Nothing here asks since when an answer
	// is the same, which the last argument is for.
	const engine::HostFacts *before = state_ ? state_->facts().parts().host.get() : host_.get();
	host_ = std::make_shared<const engine::HostFacts>(tables_, p_snapshot, inputs_, engine::ForeignScripts::Named(), before, 1);
	return front::run_project(front_, p_job, front::BuildFacts(tables_, *p_snapshot, host_), p_input, p_stop, r_answer);
}

Project::Analysis Project::analyze(std::shared_ptr<const snapshot::Snapshot> p_snapshot, std::vector<std::string> p_skipped, front::Worker::Urgency p_urgency) {
	const auto found = std::make_shared<front::CheckAnswer>();
	front::Job job = [this, snapshot = std::move(p_snapshot), skipped = std::move(p_skipped), found](front::Bench &r_bench) -> Ended {
		Input input = reader_.read(*snapshot, skipped, &inputs_);
		if (!input.needs.empty()) {
			return front::Needs{ std::move(input.needs) };
		}
		front::wire::Bytes answer;
		// As the editor builds what it runs.
		Ended ended = call(PETRICHOR_FRONT_CHECK, snapshot, front::build_input(true, input.sources, &input.world, snapshot->engine()), r_bench.stop, answer);
		if (!std::holds_alternative<front::Done>(ended)) {
			return ended;
		}
		if (std::string why = front::read_check(answer, input.sources, *found); !why.empty()) {
			return front::Failed{ std::move(why) };
		}
		return ended;
	};
	return { worker_.post(std::move(job), p_urgency), found };
}

Project::Build Project::build(std::shared_ptr<const snapshot::Snapshot> p_snapshot, std::vector<front::Source> p_sources, std::optional<front::World> p_world, bool p_debug) {
	const auto found = std::make_shared<front::BuildAnswer>();
	front::Job job = [this, snapshot = std::move(p_snapshot), sources = std::move(p_sources), world = std::move(p_world), p_debug, found](front::Bench &r_bench) -> Ended {
		if (sources.empty()) {
			return front::Done{};
		}
		front::wire::Bytes answer;
		Ended ended = call(PETRICHOR_FRONT_BUILD, snapshot, front::build_input(p_debug, sources, world ? &*world : nullptr, snapshot->engine()), r_bench.stop, answer);
		if (!std::holds_alternative<front::Done>(ended)) {
			return ended;
		}
		if (std::string why = front::read_build(answer, sources, *found); !why.empty()) {
			return front::Failed{ std::move(why) };
		}
		return ended;
	};
	return { worker_.post(std::move(job), front::Worker::Urgency::Awaited), found };
}

} // namespace petrichor::compiler::project
