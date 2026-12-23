#pragma once

// Scene and resource files as they stand, and scenes as they open: the inherited scene, the
// instances and what outer scenes change, put together in the order of the engine
// (SceneState::_instantiate, scene/resources/packed_scene.cpp:226 at 6b1d992). This is the
// one place that does so.

#include "compiler/names/name_facts.h"
#include "compiler/scene/scene_model.h"
#include "compiler/snapshot/engine_api.h"
#include "compiler/snapshot/input.h"

#include <algorithm>
#include <cstdint>
#include <functional>
#include <map>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

namespace petrichor::compiler::scene {

namespace wire = front::wire;
using base::Span;

// What a file names in another place of the project.
struct Target {
	std::optional<uint32_t> file; // None where no file is there.
	snapshot::FileKind kind = snapshot::FileKind::Other;
	bool operator==(const Target &p_other) const { return file == p_other.file && kind == p_other.kind; }

	bool is_script() const { return file && names::is_script(kind); }
	// Every way to a script names its class so (names/name_facts.h).
	wire::ClassRef cls() const { return wire::ClassRef{ wire::ClassRef::Script{ { *file, 0 } } }; }
};

// A scene or resource file as it stands, and where its references lead. As long as
// nothing of that changes, every state has the same object.
struct File {
	uint32_t number = 0;
	std::shared_ptr<const SceneModel> model; // Null where nothing of it can be read.
	std::optional<snapshot::SceneModelRequest> request; // What would read it.
	std::unordered_map<std::string_view, Target> external; // By the ids in the file.
	std::unordered_map<std::string_view, uint32_t> subs;
	std::map<std::string, Target> paths; // What it names by a path alone.
	std::vector<uint32_t> names; // The other files, in any of these ways.

	// The engine makes a model of a file anew for each state.
	bool same(const File &p_other) const {
		const bool same_model = model == p_other.model || (model && p_other.model && model->origin == p_other.model->origin && model->content == p_other.model->content);
		return same_model && request.has_value() == p_other.request.has_value() && external == p_other.external && paths == p_other.paths && (!request || request->content == p_other.request->content);
	}
	bool whole() const { return model && model->diagnostics.empty(); }
	std::string_view text(uint32_t p_string) const { return p_string == NONE ? std::string_view() : std::string_view(model->string(p_string)); }
	const Value &value(uint32_t p_index) const { return model->values[p_index]; }
	Target external_at(uint32_t p_id) const {
		const auto found = external.find(text(p_id));
		return found == external.end() ? Target() : found->second;
	}
};
using FilePtr = std::shared_ptr<const File>;

// The path to a node, taken apart as the engine does it (core/string/node_path.cpp:419 at
// 6b1d992).
struct Path {
	bool absolute = false;
	std::vector<std::string_view> names;
	std::string_view properties; // `a:b` after the first colon.

	explicit Path(std::string_view p_text);
	bool empty() const { return !absolute && names.empty(); }
};

// A value that some file stores for a node.
struct Given {
	std::string_view name;
	const File *in = nullptr; // Which file stores it.
	uint32_t value = 0;
	bool to_nodes = false;
	Span span;
};

// A node of an open scene.
struct Live {
	std::string_view name;
	std::string_view native;
	std::optional<wire::ClassRef> script;
	// What it had for a script in the scenes inside, once `cls_from` has given it another.
	std::optional<std::optional<wire::ClassRef>> script_inside;
	uint32_t parent = NONE;
	uint32_t owner = NONE;
	std::vector<uint32_t> children;
	int32_t unique_id = 0;
	bool unique = false; // `%Name` leads to it from its owner, and from what that owns.
	bool instance = false; // The root of one.
	bool closed = false; // Stands for a scene that the game loads later.
	std::vector<Given> given;
	// The last file that gave it its class or script, that put it where it is, and that
	// has a header for it, by which a report shows it.
	const File *cls_from = nullptr;
	const File *place_from = nullptr;
	const File *header_from = nullptr;
	Span header; // The node's name in there.

	const Given *find(std::string_view p_name) const {
		const auto found = std::find_if(given.begin(), given.end(), [&](const Given &p_given) { return p_given.name == p_name; });
		return found == given.end() ? nullptr : &*found;
	}
};

// A connection of an open scene.
struct Link {
	uint32_t source;
	uint32_t target; // NONE where no node is there.
	const File *in;
	const Connection *connection;
};

// Where a path leads that begins at a node.
struct Reached {
	enum Kind : uint8_t {
		Node,
		Nowhere,
		Above, // Out of the scene, with the names from `rest` on left.
		// To a unique name that the scene does not have, asked of its root. The engine then
		// looks for it in the owner of the root, which the scene around it gives (engine
		// 6b1d992 scene/main/node.cpp:1961-1964).
		OfOwner,
		Unknown, // Into something that is not in the project's files.
	};
	Kind kind;
	uint32_t node = 0;
	size_t rest = 0;
};

// A scene as it opens.
struct Open {
	std::vector<Live> nodes; // The root first; `order` has them as the tree does.
	std::vector<uint32_t> order;
	std::vector<Link> links;
	bool whole = true; // Everything could be read.
	std::vector<FilePtr> from; // Every file that it rests on. They hold what the rest points to.

	// NONE if there is no such child.
	uint32_t child(uint32_t p_node, std::string_view p_name) const;
	// `%Name` among those that the node owns, or its owner
	// (scene/main/node.cpp:1905-1965 at 6b1d992).
	uint32_t unique(uint32_t p_node, std::string_view p_name) const;
	Reached walk(uint32_t p_from, const Path &p_path) const;
	// The scene that a node belongs to, by which copies of a resource are apart
	// (SceneState::make_local_resource, scene/resources/packed_scene.cpp at 6b1d992).
	uint32_t scope(uint32_t p_node) const;
};
using OpenPtr = std::shared_ptr<const Open>;

// `p_open` gives another scene as it opens, or null where nothing of it is known.
OpenPtr compose(const FilePtr &p_file, const snapshot::EngineApiTable &p_engine, const std::function<OpenPtr(uint32_t)> &p_open);

} // namespace petrichor::compiler::scene
