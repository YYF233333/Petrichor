#pragma once

// What `compare inputs` tells of a snapshot: whether the new pipeline's
// reader, load_snapshot_input(), reads its inputs, and how much it read. The
// exporter writes inputs/ and only that reader reads it, with no round trip
// between them (tests/compare/format.md §5); this is how a real export meets
// the reader before B2 and B3 depend on it.

#include "compare/snapshot_dir.h"

#include <cstddef>
#include <string>
#include <utility>
#include <vector>

namespace petrichor::compare {

struct InputsReport {
	// Each message of the reader. When there is any, it built nothing and the
	// counts are 0.
	std::vector<std::string> errors;
	size_t files = 0;
	// Files of each snapshot::FileKind, by its enumerator's name, in the
	// enum's order, every kind included.
	std::vector<std::pair<std::string, size_t>> kinds;
	size_t unreadable = 0; // files with text that is not readable (FileState::Unreadable)
	size_t engine_classes = 0;
	size_t scene_models = 0; // the engine-read models the snapshot carries
};

InputsReport report_inputs(const SnapshotDir &p_snapshot);

} // namespace petrichor::compare
