#pragma once

// The facts of one scene or resource file, as data: what the scene service
// gives analysis (scene_facts.h). One model is one file's layer as stored,
// not merged: inherited and instanced scenes, editable children, base values
// and animation tracks are combined once, in S5 (B2, target architecture §4
// S5: "层合并只做一处"), from the models of every file involved.
//
// Two kinds of reader can fill a model, and the boundary admits both without
// choosing (owner, 12-18): this language's own reader of `.tscn`/`.tres`
// text, and the engine reading a file outside analysis (binary scenes,
// imported scenes, the editor's unsaved scenes, or every scene if B2 so
// decides). So every reference to another file is kept as written (an id, a
// path, a uid), never resolved to what that file holds: resolving needs the
// other file's model, which either reader gets the same way (a request,
// snapshot/input.h).

#include "compiler/base/diagnostic.h"
#include "compiler/base/fingerprint.h"
#include "compiler/base/source.h"

#include <cstdint>
#include <string>
#include <vector>

namespace petrichor::compiler::scene {

inline constexpr uint32_t NONE = 0xFFFFFFFFu;

// A scene or resource file, or a scene embedded in one as a sub-resource
// (old "file::id", scene_index.cpp:223-227).
struct SceneKey {
	base::FileId path;
	std::string embedded; // the sub-resource id; empty for the file itself

	bool operator==(const SceneKey &p_other) const { return path == p_other.path && embedded == p_other.embedded; }
};

// Who read it, which decides what its values are.
enum class Origin : uint8_t {
	// This language's reader of text: values are the literals as written
	// (int versus float, element types before conversion), and headers have
	// byte spans for diagnostics and rename.
	Text,
	// The engine, from a file: values as the engine's parse gives them; no
	// spans. The engine converts a node's stored values only when it
	// instantiates the scene (engine-facts row 133), so node values here are
	// unconverted too; a loaded resource's values went through set().
	Engine,
	// The engine, from the editor's unsaved scene: packed from live nodes, so
	// every value went through set() (old scene_index.cpp:1090-1107).
	Unsaved,
};

enum class ModelKind : uint8_t {
	Scene, // a PackedScene: nodes, connections
	Resource, // any other resource: its own properties
};

enum class ValueKind : uint8_t {
	Nil,
	Bool,
	Int,
	Float,
	String,
	StringName,
	NodePath,
	// A math value or a packed array: `Vector2(1, 2)`, `PackedInt32Array(…)`, and `RID()`,
	// `Signal()`, `Callable()`. text: the type. What is in it no rule reads.
	Construct,
	Array, // children: the elements; see Value::types
	Dictionary, // children: key, value, key, value, …; see Value::types
	Type, // text: a type of the engine, as in `Array[Node]`
	ExtResource, // text: the ext_resource id (see Model::ext_resources)
	SubResource, // text: the sub_resource id
	File, // `Resource("res://…")`, text: the path, or the uid if there is no path
	// An object stored inline (engine: an object without a path), with its
	// class in text and its properties as children of kind Property.
	Object,
	Property, // text: the name; one child, the value
	// What the reader could not read, kept as its text so the diagnostic and
	// rename can still name it.
	Unread,
};

// A value tree, flat: children of a value are the values `first_child` ..
// `first_child + child_count - 1` of Model::children (indices into
// Model::values). Values are never shared between holders.
struct Value {
	ValueKind kind = ValueKind::Nil;
	bool whole = false; // Float: written or held without a fractional part
	uint32_t text = NONE; // into Model::strings
	uint32_t first_child = 0;
	uint32_t child_count = 0;
	// Of a typed Array 1 and of a typed Dictionary 2: so many of the first children are
	// the types of what is in it, each a Type or a reference to a script.
	uint32_t types = 0;
	int64_t integer = 0; // Bool, Int
	double real = 0.0; // Float
	base::Span span; // As written, of a text without its quotes; empty unless Origin::Text.
};

struct PropertyValue {
	uint32_t name = NONE; // into Model::strings
	uint32_t value = NONE; // into Model::values
	base::Span span; // of the name; empty unless Origin::Text
	// The paths in the value stand for the nodes themselves (`node_paths` in the
	// header of the node).
	bool to_nodes = false;
};

// Whether a node's script is set by this layer, cleared by it, or left as
// the layers below have it.
enum class ScriptSetting : uint8_t {
	Inherited,
	Set,
	Cleared, // `script = null`, old: "" means removed (scene_index.cpp:77-87)
};

struct Node {
	uint32_t name = NONE; // into strings
	// The parent's path from this file's root as written ("." for the root's
	// children), empty for the root. A path, not an index: the parent may be a
	// node of an instanced or inherited scene that only S5's merge knows.
	uint32_t parent_path = NONE;
	// Godot 4.6's ids: the node's own and its parent's path of ids, by which
	// the engine finds a changed node of a base scene when its name changed
	// (BACKLOG Editor; packed_scene.cpp:205-217, 353-378, 6b1d992). 0 and
	// empty when the file has none.
	int32_t unique_id = 0;
	std::vector<int32_t> parent_id_path;
	// The engine class, as written; empty for a node this layer only changes
	// (of an instanced or inherited scene) and for an instance.
	uint32_t type = NONE;
	uint32_t instance = NONE; // ext_resource id of the instanced scene; for the root, the inherited base scene
	uint32_t instance_placeholder = NONE; // a path, for an instance placeholder
	uint32_t owner_path = NONE; // as `parent_path`; usually none, for the root
	std::vector<int32_t> owner_id_path; // as `parent_id_path`
	ScriptSetting script_setting = ScriptSetting::Inherited;
	uint32_t script = NONE; // the value (ExtResource or SubResource) when Set
	std::vector<uint32_t> groups; // into strings
	int32_t index = -1; // the position among siblings if written
	// This layer's stored values, without `script`, in file order.
	uint32_t first_property = 0, property_count = 0; // into Model::properties
	// Whether these values went through set() (see Origin). Per node, as a
	// model may mix them (review: the converted flag is per value holder).
	bool converted = false;
	base::Span span; // the node's header; empty unless Origin::Text
	base::Span name_span; // its name in there
};

struct Connection {
	uint32_t signal = NONE, from = NONE, to = NONE, method = NONE; // into strings; paths as written
	std::vector<int32_t> from_id_path, to_id_path; // as Node::parent_id_path
	uint32_t flags = 0;
	std::vector<uint32_t> binds; // into values
	int32_t unbinds = 0;
	base::Span span;
	base::Span signal_span, method_span; // of the names
};

struct ExtResource {
	uint32_t id = NONE; // into strings
	uint32_t type = NONE;
	uint32_t path = NONE; // as written: res:// or relative; empty if only a uid
	uint32_t uid = NONE; // "uid://…" as written, NONE if none
	base::Span span;
};

struct SubResource {
	uint32_t id = NONE;
	uint32_t type = NONE;
	uint32_t first_property = 0, property_count = 0;
	bool converted = false;
	base::Span span;
};

// One file's (or one embedded scene's) facts.
//
// Invariants:
// - Made from one version of one file, which `content` names (the text's
//   fingerprint, or the snapshot's FileEntry::content for a file without
//   text); whoever uses a model records that fingerprint (the cache-hit gap
//   behind M2, checker_scenes.cpp:67-70, is closed by recording it on every
//   use, hit or not).
// - Holds only this file's layer, references as written, and no fact of
//   another file.
// - Nodes are in file order; the root first.
class SceneModel {
public:
	SceneKey key;
	base::Fingerprint content;
	Origin origin = Origin::Text;
	ModelKind kind = ModelKind::Scene;
	uint32_t type = NONE; // the resource's engine class: "PackedScene" for a scene
	uint32_t script_class = NONE; // a .tres header's script_class

	std::vector<std::string> strings;
	std::vector<Value> values;
	std::vector<uint32_t> children; // see Value
	std::vector<PropertyValue> properties;

	std::vector<Node> nodes;
	std::vector<Connection> connections;
	std::vector<uint32_t> editable_children; // `[editable path="…"]`, paths into strings
	std::vector<ExtResource> ext_resources;
	std::vector<SubResource> sub_resources;
	// A resource's own `[resource]` properties.
	uint32_t first_own_property = 0, own_property_count = 0;
	base::Span own_span; // its header
	bool own_converted = false;

	// What the reader found wrong with the file itself (malformed text), in
	// that file. Empty from the engine, which refuses such files instead.
	std::vector<base::Diagnostic> diagnostics;

	const std::string &string(uint32_t p_index) const { return strings[p_index]; }
	size_t heap_bytes() const;
};

} // namespace petrichor::compiler::scene
