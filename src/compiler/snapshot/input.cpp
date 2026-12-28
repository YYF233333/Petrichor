#include "compiler/snapshot/input.h"

#include <utility>

namespace petrichor::compiler::snapshot {

std::shared_ptr<const scene::SceneModel> InputStore::scene_model(const SceneModelRequest &p_request) const {
	std::lock_guard<std::mutex> lock(mutex_);
	const auto found = scenes_.find(p_request.path);
	return found == scenes_.end() || found->second->content != p_request.content ? nullptr : found->second;
}

void InputStore::put_scene_model(std::shared_ptr<const scene::SceneModel> p_model) {
	std::lock_guard<std::mutex> lock(mutex_);
	auto &held = scenes_[p_model->path];
	if (!held || held->content != p_model->content) {
		held = std::move(p_model);
		count_++;
	}
}

uint64_t InputStore::count() const {
	std::lock_guard<std::mutex> lock(mutex_);
	return count_;
}

} // namespace petrichor::compiler::snapshot
