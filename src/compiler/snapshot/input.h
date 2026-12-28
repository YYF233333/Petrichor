#pragma once

#include "compiler/scene/scene_model.h"

#include <cstdint>
#include <memory>
#include <mutex>
#include <string>
#include <unordered_map>

namespace petrichor::compiler::snapshot {

struct SceneModelRequest {
	base::FileId path;
	std::string embedded;
	base::Fingerprint content;

	bool operator==(const SceneModelRequest &p_other) const {
		return path == p_other.path && embedded == p_other.embedded && content == p_other.content;
	}
};

// The worker asks for binary files and the editor supplies the models between calls.
class InputStore {
public:
	std::shared_ptr<const scene::SceneModel> scene_model(const SceneModelRequest &p_request) const;
	void put_scene_model(std::shared_ptr<const scene::SceneModel> p_model);
	uint64_t count() const;

private:
	struct KeyHash {
		size_t operator()(const SceneModelRequest &p_request) const;
	};
	mutable std::mutex mutex_;
	std::unordered_map<SceneModelRequest, std::shared_ptr<const scene::SceneModel>, KeyHash> scenes_;
};

} // namespace petrichor::compiler::snapshot
