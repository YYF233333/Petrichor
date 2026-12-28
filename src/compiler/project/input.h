#pragma once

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
	std::vector<front::Source> sources;
	front::World world;
	std::vector<snapshot::SceneModelRequest> needs;
};

class InputReader {
public:
	explicit InputReader(const base::ProjectTables &p_tables) :
			tables_(p_tables) {}

	// A null store leaves binary files unread and suppresses requests for their models.
	Input read(const snapshot::Snapshot &p_snapshot, std::vector<std::string> p_skipped, const snapshot::InputStore *p_models);

private:
	const base::ProjectTables &tables_;
	std::unordered_map<uint32_t, std::shared_ptr<const scene::SceneModel>> read_;
};

} // namespace petrichor::compiler::project
