#include "compiler/snapshot/input.h"

#include <functional>
#include <utility>

namespace petrichor::compiler::snapshot {

size_t InputStore::KeyHash::operator()(const SceneModelRequest &p_request) const {
	return size_t(p_request.content.low ^ (uint64_t(p_request.path.index()) * 0x9E3779B97F4A7C15ull)) ^ std::hash<std::string>()(p_request.embedded);
}

std::shared_ptr<const scene::SceneModel> InputStore::scene_model(const SceneModelRequest &p_request) const {
	std::lock_guard<std::mutex> lock(mutex_);
	const auto found = scenes_.find(p_request);
	return found == scenes_.end() ? nullptr : found->second;
}

void InputStore::put_scene_model(std::shared_ptr<const scene::SceneModel> p_model) {
	SceneModelRequest key{ p_model->key.path, p_model->key.embedded, p_model->content };
	std::lock_guard<std::mutex> lock(mutex_);
	scenes_.emplace(std::move(key), std::move(p_model));
}

uint64_t InputStore::count() const {
	std::lock_guard<std::mutex> lock(mutex_);
	return scenes_.size();
}

} // namespace petrichor::compiler::snapshot
