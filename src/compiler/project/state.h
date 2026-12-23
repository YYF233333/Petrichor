#pragma once

// One state of a project, as the front end works on it: the snapshot of its files, and
// all that is worked out from them without Lean.
//
// An edit makes the next state. It parses only the files whose text is another one, and
// shares everything else with the state before. For each fact it says from which state on
// the answer has been what it is (front::Facts::since), by which the solver knows the
// results that are still right.

#include "compiler/base/decl_id.h"
#include "compiler/front/input.h"
#include "compiler/front/project_facts.h"
#include "compiler/outline/decl_facts.h"
#include "compiler/snapshot/input.h"
#include "compiler/snapshot/snapshot.h"

#include <cstdint>
#include <memory>

namespace petrichor::compiler::project {

class State {
public:
	// What stays the same over the states of a project. Both have to outlive them.
	struct Shared {
		base::ProjectTables *tables = nullptr;
		const snapshot::InputStore *inputs = nullptr;
	};
	// The first state, or the one after `p_before`, which need not outlive the call.
	State(const Shared &p_shared, std::shared_ptr<const snapshot::Snapshot> p_snapshot, const State *p_before);

	uint64_t revision() const { return facts_.revision(); }
	const snapshot::Snapshot &snapshot() const { return *snapshot_; }
	const front::ProjectFacts &facts() const { return facts_; }
	const front::Inputs &inputs() const { return inputs_; }
	const outline::DeclFacts &decls() const { return *facts_.parts().decls; }
	// The prelude first, then the scripts by their paths.
	const std::vector<outline::Script> &scripts() const { return decls().scripts(); }

private:
	static front::ProjectFacts::Parts parts(const Shared &p_shared, const std::shared_ptr<const snapshot::Snapshot> &p_snapshot, const State *p_before, uint64_t p_revision);

	std::shared_ptr<const snapshot::Snapshot> snapshot_;
	front::ProjectFacts facts_;
	front::ScriptInputs inputs_;
};

} // namespace petrichor::compiler::project
