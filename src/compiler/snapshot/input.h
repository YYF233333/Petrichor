#pragma once

// Inputs that a snapshot does not hold, and how analysis asks for them
// (target architecture §7 flow steps 2-4): a job that needs one records a
// request and suspends; the calling thread fetches it from the engine,
// outside analysis and holding no lock of the compile service, and puts the
// answer in the InputStore; the job runs again and finds it.
//
// This header fixes the data of requests and answers. The job protocol that
// carries them (suspension, which thread fetches, the debug assertions of §7
// invariants 1 and 2) is B6b's.

#include "compiler/base/fingerprint.h"
#include "compiler/base/source.h"
#include "compiler/snapshot/foreign.h"
#include "compiler/snapshot/snapshot.h"

#include <memory>
#include <mutex>
#include <string>
#include <unordered_map>
#include <variant>
#include <vector>

namespace petrichor::compiler::scene {
class SceneModel;
struct SceneKey;
} // namespace petrichor::compiler::scene

namespace petrichor::compiler::snapshot {

// The members of another language's class. `source` is of all scripts of other languages
// together: the types in one can come from another, as in `var x := Helper.count()`.
struct ForeignMembersRequest {
	base::FileId script;
	base::Fingerprint source;
};

// What a resource file holds, when the snapshot's ResourceInfo lacks it (a
// custom format only the engine types, review E2).
struct ResourceTypeRequest {
	base::FileId path;
	base::Fingerprint content;
};

// A scene or resource file's model (scene/scene_model.h), when the scene
// service has none for this version: for binary and imported scenes, whose text
// this language cannot read. The request names the file and the version; how
// the model is made is the answering side's.
struct SceneModelRequest {
	base::FileId path;
	std::string embedded; // the id of a scene embedded in a resource ("file::id"); empty for the file itself
	base::Fingerprint content;
};

using InputRequest = std::variant<ForeignMembersRequest, ResourceTypeRequest, SceneModelRequest>;

// Requests in a deterministic order with duplicates removed (by path text,
// then kind), so that what a job asks for does not depend on the order its
// parts ran in.
void normalize(const base::PathTable &p_paths, std::vector<InputRequest> &r_requests);

// The answers fetched so far, kept by what they were fetched for (the file
// and its fingerprint), so that every job and every view whose inputs match
// reads the same answer (§7 invariant 3). Thread-safe: jobs read while the
// calling thread writes. Answers are immutable once in.
class InputStore {
public:
	std::shared_ptr<const ForeignMembers> foreign_members(base::FileId p_script, const base::Fingerprint &p_source) const;
	std::shared_ptr<const ResourceInfo> resource(base::FileId p_path, const base::Fingerprint &p_content) const;
	std::shared_ptr<const scene::SceneModel> scene_model(base::FileId p_path, const std::string &p_embedded, const base::Fingerprint &p_content) const;

	// How many answers have come so far. A state (project/state.h) that has missed one keeps
	// waiting for it, as its facts do not change: with another number a new state is due.
	uint64_t count() const;

	void put_foreign_members(std::shared_ptr<const ForeignMembers> p_members);
	void put_resource(base::FileId p_path, const base::Fingerprint &p_content, std::shared_ptr<const ResourceInfo> p_info);
	void put_scene_model(std::shared_ptr<const scene::SceneModel> p_model);

	// Drops answers no current snapshot's fingerprint refers to (the project
	// service decides when, risks.md 12 and 18); never during a lookup.
	void retain_only(const std::vector<base::Fingerprint> &p_live);

private:
	struct Key {
		uint32_t file;
		base::Fingerprint content;
		std::string embedded;
		bool operator==(const Key &p_other) const { return file == p_other.file && content == p_other.content && embedded == p_other.embedded; }
	};
	struct KeyHash {
		size_t operator()(const Key &p_key) const;
	};
	mutable std::mutex mutex_;
	uint64_t count_ = 0;
	std::unordered_map<Key, std::shared_ptr<const ForeignMembers>, KeyHash> foreign_;
	std::unordered_map<Key, std::shared_ptr<const ResourceInfo>, KeyHash> resources_;
	std::unordered_map<Key, std::shared_ptr<const scene::SceneModel>, KeyHash> scenes_;
};

} // namespace petrichor::compiler::snapshot
