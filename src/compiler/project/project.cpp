#include "compiler/project/project.h"

#include "compiler/front/reports.h"

#include <algorithm>

namespace petrichor::compiler::project {

using front::Ended;

Project::Project(PetrichorFront p_front) :
		worker_(p_front) {}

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

Project::Check Project::check(std::shared_ptr<const snapshot::Snapshot> p_snapshot, std::optional<std::vector<base::FileId>> p_files, front::Worker::Urgency p_urgency, bool p_programs) {
	const auto found = std::make_shared<Checks>();
	front::Job job = [this, snapshot = std::move(p_snapshot), wanted = std::move(p_files), p_programs, found](front::Bench &r_bench) -> Ended {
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
		std::vector<Checked> checked;
		for (const uint32_t file : files) {
			checked.push_back({ tables_.paths.at(file), front::reports_of(file, r_bench.store, places, state->decls()), r_bench.store.file(file)->answer, {} });
			const std::vector<base::Diagnostic> &reports = checked.back().reports;
			// What no part of the checker does yet is no error of the script. The unit says it.
			if (!p_programs || std::any_of(reports.begin(), reports.end(), [](const base::Diagnostic &p_report) { return p_report.severity == base::Severity::Error && p_report.code != "internal"; })) {
				continue;
			}
			ended = r_bench.solver.unit(file, r_bench.stop, checked.back().program);
			if (!std::holds_alternative<front::Done>(ended)) {
				return ended;
			}
		}
		for (const std::optional<uint32_t> file : saved) {
			found->saved.push_back({ file ? std::optional<base::FileId>(tables_.paths.at(*file)) : std::nullopt, front::reports_of_saved(file, r_bench.store, places) });
		}
		found->state = state;
		found->files = std::move(checked);
		return ended;
	};
	return { worker_.post(std::move(job), p_urgency), found };
}

} // namespace petrichor::compiler::project
