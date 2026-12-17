#pragma once

// The boundary through which analysis obtains scene facts (owner, 12-18:
// "场景解析as a service"). Analysis never loads a scene: it asks this service
// for a file's SceneModel and gets either the model or a request for a
// missing input, which suspends the job (target architecture §7; the request
// is answered on the calling thread, outside analysis).
//
// Either implementation fits behind it, and B2 chooses:
// - the service reads `.tscn`/`.tres` text from the snapshot itself, on the
//   compile thread, and answers Missing only for files without text (binary
//   and imported scenes), which the engine reads outside analysis;
// - or the service answers Missing for every scene it has no model of, and
//   the calling thread has the engine read the file and put the model in the
//   InputStore.
// Analysis is written once against this interface and does not know which.

#include "compiler/scene/scene_model.h"
#include "compiler/snapshot/input.h"
#include "compiler/snapshot/snapshot.h"

#include <memory>

namespace petrichor::compiler::scene {

struct SceneAnswer {
	enum class State : uint8_t {
		Ready, // `model` is the file's model at the snapshot's version
		Missing, // `request` names what to fetch; ask again after it is answered
		Absent, // the snapshot has no such file, or it is not a scene or resource
	};
	State state = State::Absent;
	std::shared_ptr<const SceneModel> model;
	snapshot::SceneModelRequest request;
};

// Implementations are thread-safe and never call the engine, never wait for
// an engine thread, and never hold a lock while a caller could be inside the
// engine (§7 invariants 1, 2). The answer for a key depends only on the
// file's entry in `p_snapshot` (its fingerprint) and on what the InputStore
// holds for that fingerprint: so two jobs asking about the same version get
// the same model, whichever asked first (§7 invariant 3).
class SceneService {
public:
	virtual ~SceneService() = default;

	virtual SceneAnswer model(const snapshot::Snapshot &p_snapshot, const SceneKey &p_key) const = 0;
};

} // namespace petrichor::compiler::scene
