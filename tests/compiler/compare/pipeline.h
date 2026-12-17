#pragma once

// A pipeline the comparison tool runs on a snapshot. B0 has the old compiler
// and the editor's own check; the new pipeline joins from B3 with records of
// the kinds it can give, and a comparison takes only kinds both sides give.

#include "compare/observations.h"
#include "compare/snapshot_dir.h"

#include <cstdint>
#include <memory>
#include <set>
#include <string>
#include <vector>

namespace petrichor::compare {

struct RunOptions {
	std::set<RecordKind> kinds; // empty: every kind the pipeline gives
	// 0: the scripts in the manifest's pet_order and the scenes in the order
	// ProjectApi::scene_paths() gave them, as pet check runs them. Another
	// seed permutes both lists with shuffled(), the scenes with seed + 1.
	uint64_t seed = 0;
};

class Pipeline {
public:
	virtual ~Pipeline() = default;
	virtual std::string name() const = 0;
	// Runs on the snapshot and appends records and notes to
	// `r_observations`, filling its header; its `kinds` are the kinds asked
	// for (all when none) that this pipeline gives, even when it finds no
	// record of one. False, with a note, when it could
	// not run at all (facts that do not decode, a compiler_id that is not
	// this build's for the old compiler).
	virtual bool run(const SnapshotDir &p_snapshot, const RunOptions &p_options, Observations &r_observations) = 0;
};

// The old compiler as pet check runs it in the editor, over the snapshot's
// facts (tests/compare/format.md §6, "the old pipeline").
std::unique_ptr<Pipeline> make_old_pipeline();

// What pet check reported in the editor that exported the snapshot: the
// Summary record and a Diagnostic record per line, from check.json, with
// the line and column it printed.
bool godot_observations(const SnapshotDir &p_snapshot, Observations &r_observations, std::string &r_error);

// A permutation that is the same on every platform: Fisher–Yates driven by
// splitmix64 from `p_seed`. std::shuffle's algorithm is the standard
// library's own, and differs between them.
std::vector<std::string> shuffled(std::vector<std::string> p_items, uint64_t p_seed);

} // namespace petrichor::compare
