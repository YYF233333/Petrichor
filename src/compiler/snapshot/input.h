#pragma once

#include "compiler/scene/scene_model.h"

#include <cstdint>
#include <memory>
#include <mutex>
#include <unordered_map>

namespace petrichor::compiler::snapshot {

struct SceneModelRequest {
	base::FileId path;
	base::Fingerprint content;
};

// The worker asks for binary files and the editor supplies the models between calls. Of each file
// the store has the model that came last.
class InputStore {
public:
	// Null if the store has another version of the file, or none.
	std::shared_ptr<const scene::SceneModel> scene_model(const SceneModelRequest &p_request) const;
	// Keeps the model that it has of the same version.
	void put_scene_model(std::shared_ptr<const scene::SceneModel> p_model);
	// Counts the versions that came.
	uint64_t count() const;

private:
	mutable std::mutex mutex_;
	std::unordered_map<base::FileId, std::shared_ptr<const scene::SceneModel>, base::InternedHash<base::FileTag>> scenes_;
	uint64_t count_ = 0;
};

} // namespace petrichor::compiler::snapshot
