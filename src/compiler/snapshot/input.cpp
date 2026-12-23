#include "compiler/snapshot/input.h"

#include "compiler/scene/scene_model.h"

#include <algorithm>
#include <functional>
#include <unordered_set>

namespace petrichor::compiler::snapshot {

namespace {

struct RequestFields {
	base::FileId path;
	size_t kind = 0;
	const std::string *embedded = nullptr;
	base::Fingerprint content;
};

RequestFields fields_of(const InputRequest &p_request) {
	static const std::string none;
	if (const ForeignMembersRequest *foreign = std::get_if<ForeignMembersRequest>(&p_request)) {
		return { foreign->script, p_request.index(), &none, foreign->source };
	}
	if (const ResourceTypeRequest *resource = std::get_if<ResourceTypeRequest>(&p_request)) {
		return { resource->path, p_request.index(), &none, resource->content };
	}
	const SceneModelRequest *scene = std::get_if<SceneModelRequest>(&p_request);
	return { scene->path, p_request.index(), &scene->embedded, scene->content };
}

template <typename Map, typename Key>
typename Map::mapped_type find_answer(const Map &p_answers, const Key &p_key) {
	const auto found = p_answers.find(p_key);
	return found == p_answers.end() ? nullptr : found->second;
}

} // namespace

void normalize(const base::PathTable &p_paths, std::vector<InputRequest> &r_requests) {
	// Past the path and the kind, the embedded id and the fingerprint order
	// the rest, so that requests that differ in anything are ordered too.
	const auto less = [&p_paths](const InputRequest &p_a, const InputRequest &p_b) {
		const RequestFields a = fields_of(p_a);
		const RequestFields b = fields_of(p_b);
		if (a.path != b.path) {
			return p_paths.text(a.path) < p_paths.text(b.path);
		}
		if (a.kind != b.kind) {
			return a.kind < b.kind;
		}
		if (*a.embedded != *b.embedded) {
			return *a.embedded < *b.embedded;
		}
		return a.content < b.content;
	};
	const auto equal = [](const InputRequest &p_a, const InputRequest &p_b) {
		const RequestFields a = fields_of(p_a);
		const RequestFields b = fields_of(p_b);
		return a.path == b.path && a.kind == b.kind && *a.embedded == *b.embedded && a.content == b.content;
	};
	std::sort(r_requests.begin(), r_requests.end(), less);
	r_requests.erase(std::unique(r_requests.begin(), r_requests.end(), equal), r_requests.end());
}

size_t InputStore::KeyHash::operator()(const Key &p_key) const {
	return size_t(p_key.content.low ^ (uint64_t(p_key.file) * 0x9E3779B97F4A7C15ull)) ^ std::hash<std::string>()(p_key.embedded);
}

std::shared_ptr<const ForeignMembers> InputStore::foreign_members(base::FileId p_script, const base::Fingerprint &p_source) const {
	std::lock_guard<std::mutex> lock(mutex_);
	return find_answer(foreign_, Key{ p_script.index(), p_source, {} });
}

std::shared_ptr<const ResourceInfo> InputStore::resource(base::FileId p_path, const base::Fingerprint &p_content) const {
	std::lock_guard<std::mutex> lock(mutex_);
	return find_answer(resources_, Key{ p_path.index(), p_content, {} });
}

std::shared_ptr<const scene::SceneModel> InputStore::scene_model(base::FileId p_path, const std::string &p_embedded, const base::Fingerprint &p_content) const {
	Key key{ p_path.index(), p_content, p_embedded };
	std::lock_guard<std::mutex> lock(mutex_);
	return find_answer(scenes_, key);
}

uint64_t InputStore::count() const {
	std::lock_guard<std::mutex> lock(mutex_);
	return count_;
}

// A second answer for the same key is dropped: whoever read the first keeps
// reading what every later reader gets.
void InputStore::put_foreign_members(std::shared_ptr<const ForeignMembers> p_members) {
	Key key{ p_members->script.index(), p_members->source, {} };
	std::lock_guard<std::mutex> lock(mutex_);
	count_ += foreign_.emplace(std::move(key), std::move(p_members)).second;
}

void InputStore::put_resource(base::FileId p_path, const base::Fingerprint &p_content, std::shared_ptr<const ResourceInfo> p_info) {
	std::lock_guard<std::mutex> lock(mutex_);
	count_ += resources_.emplace(Key{ p_path.index(), p_content, {} }, std::move(p_info)).second;
}

void InputStore::put_scene_model(std::shared_ptr<const scene::SceneModel> p_model) {
	Key key{ p_model->key.path.index(), p_model->content, p_model->key.embedded };
	std::lock_guard<std::mutex> lock(mutex_);
	count_ += scenes_.emplace(std::move(key), std::move(p_model)).second;
}

void InputStore::retain_only(const std::vector<base::Fingerprint> &p_live) {
	const std::unordered_set<base::Fingerprint, base::FingerprintHash> live(p_live.begin(), p_live.end());
	const auto prune = [&live](auto &r_answers) {
		for (auto it = r_answers.begin(); it != r_answers.end();) {
			if (live.count(it->first.content)) {
				++it;
			} else {
				it = r_answers.erase(it);
			}
		}
	};
	std::lock_guard<std::mutex> lock(mutex_);
	prune(foreign_);
	prune(resources_);
	prune(scenes_);
}

} // namespace petrichor::compiler::snapshot
