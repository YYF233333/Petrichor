#pragma once

// What a call about a whole project gets (front/build.h), from a snapshot of it. The snapshot
// has all that the engine and the disk had to tell. So this runs on the front end's thread.

#include "compiler/front/build.h"
#include "compiler/snapshot/input.h"
#include "compiler/snapshot/snapshot.h"

#include <cstdint>
#include <memory>
#include <string>
#include <unordered_map>
#include <vector>

namespace petrichor::compiler::project {

struct Input {
	std::vector<front::Source> sources; // By their paths.
	front::World world;
	// The models that only the engine can make, and that are not there yet.
	std::vector<snapshot::InputRequest> needs;
};

class InputReader {
public:
	explicit InputReader(const base::ProjectTables &p_tables) :
			tables_(p_tables) {}

	// `p_skipped` is World::skipped. `p_models` has the models of binary files. Without it
	// nothing is needed, and what is in these files stays unknown.
	Input read(const snapshot::Snapshot &p_snapshot, std::vector<std::string> p_skipped, const snapshot::InputStore *p_models);

private:
	const base::ProjectTables &tables_;
	// The scenes and resources of the last snapshot that have a text, by their files.
	std::unordered_map<uint32_t, std::shared_ptr<const scene::SceneModel>> read_;
};

} // namespace petrichor::compiler::project
