#include "adapter/editor/scene_reader.h"

#ifdef TOOLS_ENABLED
#include "adapter/text.h"

#include <godot_cpp/classes/class_db_singleton.hpp>
#include <godot_cpp/classes/scene_state.hpp>
#include <godot_cpp/classes/script.hpp>
#include <godot_cpp/variant/utility_functions.hpp>

#include <algorithm>
#include <cmath>
#include <cstring>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <utility>
#include <vector>

using namespace godot;

namespace petrichor {

namespace scene = compiler::scene;
using scene::Value;
using scene::ValueKind;

namespace {

// Of a node in the bundled form of a scene (scene/resources/packed_scene.h:55-68 and
// SceneState::get_bundled_scene; 6b1d992).
constexpr int32_t FLAG_ID_IS_PATH = 1 << 30;
constexpr int32_t FLAG_PATH_PROPERTY_IS_NODE = 1 << 30;
constexpr int32_t FLAG_MASK = (1 << 24) - 1;
constexpr int32_t NO_PARENT_SAVED = 0x7FFFFFFF;

int64_t properties_of(const PackedInt32Array &p_nodes, int64_t &r_at) {
	const int64_t first = r_at + 6;
	r_at = first + 2 * int64_t(p_nodes[r_at + 5]);
	r_at += 1 + p_nodes[r_at]; // The groups.
	return first;
}

class Reader {
public:
	Reader(compiler::base::FileId p_path, const std::optional<compiler::base::Fingerprint> &p_content, const String &p_file) :
			file_(p_file), content_(p_content) {
		model_->path = p_path;
		model_->origin = p_content ? scene::Origin::Engine : scene::Origin::Unsaved;
	}

	std::shared_ptr<const scene::SceneModel> scene(const Ref<PackedScene> &p_scene) {
		const Ref<SceneState> state = p_scene->get_state();
		const Dictionary bundled = p_scene->get("_bundled");
		model_->kind = scene::ModelKind::Scene;
		model_->type = text("PackedScene");
		const PackedInt32Array nodes = bundled.get("nodes", PackedInt32Array());
		const PackedInt32Array ids = bundled.get("node_ids", PackedInt32Array());
		const Array id_paths = bundled.get("id_paths", Array());
		int64_t at = 0;
		for (int32_t i = 0; i < state->get_node_count(); i++) {
			node(*state.ptr(), i, nodes, at, i < ids.size() ? ids[i] : 0, id_paths);
		}
		// Not from get_connection_source_id_path(), which gives none for any connection
		// (scene/resources/packed_scene.cpp:2265-2281; 6b1d992).
		const PackedInt32Array connections = bundled.get("conns", PackedInt32Array());
		at = 0;
		for (int32_t i = 0; i < state->get_connection_count(); i++) {
			scene::Connection made;
			made.from_id_path = id_path(connections[at], id_paths);
			made.to_id_path = id_path(connections[at + 1], id_paths);
			at += 7 + connections[at + 5]; // The binds, and the unbinds behind them.
			made.signal = text(state->get_connection_signal(i));
			made.from = path(state->get_connection_source(i));
			made.to = path(state->get_connection_target(i));
			made.method = text(state->get_connection_method(i));
			made.flags = uint32_t(state->get_connection_flags(i));
			for (const Variant &bind : state->get_connection_binds(i)) {
				made.binds.push_back(value(bind));
			}
			made.unbinds = state->get_connection_unbinds(i);
			model_->connections.push_back(std::move(made));
		}
		for (const Variant &editable : Array(bundled.get("editable_instances", Array()))) {
			model_->editable_children.push_back(path(editable));
		}
		finish();
		return model_;
	}

	std::shared_ptr<const scene::SceneModel> resource(const Ref<Resource> &p_resource) {
		model_->kind = scene::ModelKind::Resource;
		model_->type = text(p_resource->get_class());
		model_->own_converted = true;
		const std::vector<scene::PropertyValue> own = properties(p_resource);
		model_->first_own_property = uint32_t(model_->properties.size());
		model_->own_property_count = uint32_t(own.size());
		model_->properties.insert(model_->properties.end(), own.begin(), own.end());
		finish();
		return model_;
	}

private:
	uint32_t text(const String &p_text) {
		const std::string bytes = utf8_of(p_text);
		const auto [found, added] = strings_.emplace(bytes, uint32_t(model_->strings.size()));
		if (added) {
			model_->strings.push_back(bytes);
		}
		return found->second;
	}

	// As the engine writes it into the text of a scene.
	uint32_t path(const NodePath &p_path) {
		const String simple = String(p_path).simplify_path();
		return text(simple.is_empty() ? String(".") : simple);
	}

	// The path of ids beside the path by which the bundled form names a node.
	static std::vector<int32_t> id_path(int32_t p_node, const Array &p_id_paths) {
		if (p_node < 0 || !(p_node & FLAG_ID_IS_PATH) || (p_node & FLAG_MASK) >= p_id_paths.size()) {
			return {};
		}
		const PackedInt32Array ids = p_id_paths[p_node & FLAG_MASK];
		return { ids.ptr(), ids.ptr() + ids.size() };
	}

	void node(SceneState &r_state, int32_t p_index, const PackedInt32Array &p_nodes, int64_t &r_at, int32_t p_id, const Array &p_id_paths) {
		scene::Node made;
		const int32_t parent = p_nodes[r_at];
		const int32_t owned_by = p_nodes[r_at + 1];
		const int64_t first_property = properties_of(p_nodes, r_at);

		made.name = text(r_state.get_node_name(p_index));
		if (parent >= 0 && parent != NO_PARENT_SAVED) {
			made.parent_path = path(r_state.get_node_path(p_index, true));
			made.parent_id_path = id_path(parent, p_id_paths);
		}
		made.unique_id = p_id;
		if (const String type = r_state.get_node_type(p_index); !type.is_empty()) {
			made.type = text(type);
		}
		if (const String placeholder = r_state.get_node_instance_placeholder(p_index); !placeholder.is_empty()) {
			made.instance_placeholder = text(placeholder);
		} else if (const Ref<PackedScene> instance = r_state.get_node_instance(p_index); instance.is_valid()) {
			made.instance = external(instance);
		}
		if (const NodePath owner = r_state.get_node_owner_path(p_index); !owner.is_empty() && owner != NodePath(".")) {
			made.owner_path = path(owner);
			made.owner_id_path = id_path(owned_by, p_id_paths);
		}
		for (const String &group : r_state.get_node_groups(p_index)) {
			made.groups.push_back(text(group));
		}
		made.index = r_state.get_node_index(p_index);
		made.converted = !content_;
		std::vector<scene::PropertyValue> stored;
		for (int32_t i = 0; i < r_state.get_node_property_count(p_index); i++) {
			const String name = r_state.get_node_property_name(p_index, i);
			const Variant given = r_state.get_node_property_value(p_index, i);
			if (name == "script") {
				const Ref<Script> script = given;
				made.script_setting = script.is_valid() ? scene::ScriptSetting::Set : scene::ScriptSetting::Cleared;
				made.script = script.is_valid() ? value(given) : scene::NONE;
				continue;
			}
			scene::PropertyValue property;
			property.name = text(name);
			property.value = value(given);
			property.to_nodes = p_nodes[first_property + 2 * int64_t(i)] & FLAG_PATH_PROPERTY_IS_NODE;
			stored.push_back(property);
		}
		made.first_property = uint32_t(model_->properties.size());
		made.property_count = uint32_t(stored.size());
		model_->properties.insert(model_->properties.end(), stored.begin(), stored.end());
		model_->nodes.push_back(std::move(made));
	}

	// A resource that has a file of its own, by its path.
	uint32_t external(const Ref<Resource> &p_resource) {
		const uint32_t file = text(p_resource->get_path());
		if (external_.emplace(file, true).second) {
			scene::ExtResource made;
			made.id = file;
			made.path = file;
			made.type = text(p_resource->get_class());
			model_->ext_resources.push_back(made);
		}
		return file;
	}

	// What the engine would write of an object: the properties that it stores and that
	// differ from those of a new one.
	std::vector<scene::PropertyValue> properties(const Ref<Resource> &p_resource) {
		std::vector<scene::PropertyValue> found;
		for (const Variant &each : Array(p_resource->get_property_list())) {
			const Dictionary info = each;
			const String name = info.get("name", String());
			if (!(int64_t(info.get("usage", 0)) & PROPERTY_USAGE_STORAGE) || name == "resource_path") {
				continue;
			}
			const Variant given = p_resource->get(name);
			if (name != "script" && (given.get_type() == Variant::NIL || given == ClassDBSingleton::get_singleton()->class_get_property_default_value(p_resource->get_class(), name))) {
				continue;
			}
			found.push_back({ text(name), value(given), {}, false });
		}
		return found;
	}

	// Of these what is inside is large, and no rule reads it. With a script it is one of the
	// project's own.
	static bool is_data(const Ref<Resource> &p_resource) {
		if (p_resource->get_script().get_type() != Variant::NIL) {
			return false;
		}
		static const char *const CLASSES[] = { "Mesh", "Texture", "Image", "AudioStream", "Font", "Shape2D", "Shape3D", "MeshLibrary", "OccluderPolygon2D" };
		return std::any_of(std::begin(CLASSES), std::end(CLASSES), [&](const char *p_class) { return p_resource->is_class(p_class); });
	}

	// By the id that it has in a text, or by its number if it never was in one.
	uint32_t sub_resource(const Ref<Resource> &p_resource) {
		const auto [found, added] = subs_.emplace(p_resource->get_instance_id(), scene::NONE);
		if (added) {
			const String own = p_resource->get_scene_unique_id();
			uint32_t id = text(own);
			if (own.is_empty() || !ids_.insert(id).second) {
				id = text("#" + String::num_uint64(pending_.size()));
			}
			found->second = id;
			pending_.emplace_back(id, p_resource);
		}
		return found->second;
	}

	// The resources inside of the file, one after the other: each can name others.
	void finish() {
		for (size_t i = 0; i < pending_.size(); i++) {
			const auto [id, resource] = pending_[i];
			scene::SubResource made;
			made.id = id;
			made.type = text(resource->get_class());
			made.converted = true;
			if (!is_data(resource)) {
				const std::vector<scene::PropertyValue> own = properties(resource);
				made.first_property = uint32_t(model_->properties.size());
				made.property_count = uint32_t(own.size());
				model_->properties.insert(model_->properties.end(), own.begin(), own.end());
			}
			model_->sub_resources.push_back(made);
		}
		model_->content = content_ ? *content_ : fingerprint();
	}

	// Of what is in the model: a scene packed twice without a change between is the same.
	compiler::base::Fingerprint fingerprint() const {
		compiler::base::FingerprintBuilder all;
		const auto numbers = [&](std::initializer_list<uint64_t> p_numbers) {
			for (const uint64_t number : p_numbers) {
				all.add_u64(number);
			}
		};
		const auto list = [&](const auto &p_list, auto p_add) {
			all.add_u64(p_list.size());
			for (const auto &each : p_list) {
				p_add(each);
			}
		};
		const auto number = [&](auto p_number) { all.add_u64(uint64_t(p_number)); };
		numbers({ uint64_t(model_->kind), model_->type, model_->first_own_property, model_->own_property_count });
		list(model_->strings, [&](const std::string &p_text) { all.add_string(p_text); });
		list(model_->values, [&](const Value &p_value) {
			uint64_t real;
			std::memcpy(&real, &p_value.real, sizeof(real));
			numbers({ uint64_t(p_value.kind), p_value.text, p_value.first_child, p_value.child_count, p_value.types, uint64_t(p_value.integer), real });
		});
		list(model_->children, number);
		list(model_->properties, [&](const scene::PropertyValue &p_property) { numbers({ p_property.name, p_property.value, p_property.to_nodes }); });
		list(model_->nodes, [&](const scene::Node &p_node) {
			numbers({ p_node.name, p_node.parent_path, uint64_t(p_node.unique_id), p_node.type, p_node.instance, p_node.instance_placeholder, p_node.owner_path, uint64_t(p_node.script_setting), p_node.script, uint64_t(p_node.index), p_node.first_property, p_node.property_count });
			list(p_node.parent_id_path, number);
			list(p_node.owner_id_path, number);
			list(p_node.groups, number);
		});
		list(model_->connections, [&](const scene::Connection &p_connection) {
			numbers({ p_connection.signal, p_connection.from, p_connection.to, p_connection.method, p_connection.flags, uint64_t(p_connection.unbinds) });
			list(p_connection.from_id_path, number);
			list(p_connection.to_id_path, number);
			list(p_connection.binds, number);
		});
		list(model_->editable_children, number);
		list(model_->ext_resources, [&](const scene::ExtResource &p_external) { numbers({ p_external.id, p_external.type, p_external.path }); });
		list(model_->sub_resources, [&](const scene::SubResource &p_sub) { numbers({ p_sub.id, p_sub.type, p_sub.first_property, p_sub.property_count }); });
		return all.finish();
	}

	uint32_t add(Value p_value, const std::vector<uint32_t> &p_children = {}) {
		p_value.first_child = uint32_t(model_->children.size());
		p_value.child_count = uint32_t(p_children.size());
		model_->children.insert(model_->children.end(), p_children.begin(), p_children.end());
		model_->values.push_back(p_value);
		return uint32_t(model_->values.size() - 1);
	}

	uint32_t of_text(ValueKind p_kind, uint32_t p_text) {
		Value made;
		made.kind = p_kind;
		made.text = p_text;
		return add(made);
	}

	// The type of what is in a typed container.
	uint32_t type(int64_t p_type, const StringName &p_class, const Variant &p_script) {
		const Ref<Script> script = p_script;
		if (script.is_valid() && in_a_file(script)) {
			return of_text(ValueKind::ExtResource, external(script));
		}
		return of_text(ValueKind::Type, text(p_type == Variant::OBJECT ? String(p_class) : (p_type == Variant::NIL ? String("Variant") : UtilityFunctions::type_string(p_type))));
	}

	// Not inside of another resource.
	bool in_a_file(const Ref<Resource> &p_resource) const {
		const String path = p_resource->get_path();
		return !path.is_empty() && !path.contains("::") && path != file_;
	}

	uint32_t value(const Variant &p_value, int p_depth = 0) {
		Value made;
		if (p_depth > 128) { // An array can have itself inside.
			made.kind = ValueKind::Unread;
			made.text = text("");
			return add(made);
		}
		switch (p_value.get_type()) {
			case Variant::NIL:
				return add(made);
			case Variant::BOOL:
				made.kind = ValueKind::Bool;
				made.integer = bool(p_value);
				return add(made);
			case Variant::INT:
				made.kind = ValueKind::Int;
				made.integer = p_value;
				return add(made);
			case Variant::FLOAT:
				made.kind = ValueKind::Float;
				made.real = p_value;
				made.whole = std::floor(made.real) == made.real;
				return add(made);
			case Variant::STRING:
				return of_text(ValueKind::String, text(p_value));
			case Variant::STRING_NAME:
				return of_text(ValueKind::StringName, text(p_value));
			case Variant::NODE_PATH:
				return of_text(ValueKind::NodePath, text(p_value));
			case Variant::OBJECT: {
				const Ref<Resource> resource = p_value;
				if (resource.is_null()) {
					return add(made); // Also a node: a scene that is open can hold one.
				}
				return in_a_file(resource) ? of_text(ValueKind::ExtResource, external(resource)) : of_text(ValueKind::SubResource, sub_resource(resource));
			}
			case Variant::ARRAY: {
				const Array array = p_value;
				std::vector<uint32_t> children;
				if (array.is_typed()) {
					made.types = 1;
					children.push_back(type(array.get_typed_builtin(), array.get_typed_class_name(), array.get_typed_script()));
				}
				for (const Variant &each : array) {
					children.push_back(value(each, p_depth + 1));
				}
				made.kind = ValueKind::Array;
				return add(made, children);
			}
			case Variant::DICTIONARY: {
				const Dictionary dictionary = p_value;
				std::vector<uint32_t> children;
				if (dictionary.is_typed()) {
					made.types = 2;
					children.push_back(type(dictionary.get_typed_key_builtin(), dictionary.get_typed_key_class_name(), dictionary.get_typed_key_script()));
					children.push_back(type(dictionary.get_typed_value_builtin(), dictionary.get_typed_value_class_name(), dictionary.get_typed_value_script()));
				}
				for (const Variant &key : dictionary.keys()) {
					children.push_back(value(key, p_depth + 1));
					children.push_back(value(dictionary[key], p_depth + 1));
				}
				made.kind = ValueKind::Dictionary;
				return add(made, children);
			}
			default:
				return of_text(ValueKind::Construct, text(Variant::get_type_name(p_value.get_type())));
		}
	}

	const std::shared_ptr<scene::SceneModel> model_ = std::make_shared<scene::SceneModel>();
	const String file_;
	const std::optional<compiler::base::Fingerprint> content_;
	std::map<std::string, uint32_t> strings_;
	std::map<uint32_t, bool> external_;
	std::map<uint64_t, uint32_t> subs_;
	std::set<uint32_t> ids_;
	std::vector<std::pair<uint32_t, Ref<Resource>>> pending_;
};

} // namespace

void read_deferred(const Ref<PackedScene> &p_scene, int32_t p_index, HashSet<StringName> &r_names) {
	const Dictionary bundled = p_scene->get("_bundled");
	const PackedInt32Array nodes = bundled["nodes"];
	int64_t at = 0;
	for (int32_t i = 0; i < p_index; ++i) {
		properties_of(nodes, at);
	}
	const int64_t first = properties_of(nodes, at);
	const Ref<SceneState> state = p_scene->get_state();
	for (int32_t i = 0; i < state->get_node_property_count(p_index); ++i) {
		if (nodes[first + 2 * int64_t(i)] & FLAG_PATH_PROPERTY_IS_NODE) {
			r_names.insert(state->get_node_property_name(p_index, i));
		}
	}
}

std::shared_ptr<const scene::SceneModel> read_scene(const Ref<Resource> &p_resource, compiler::base::FileId p_path, const std::optional<compiler::base::Fingerprint> &p_content) {
	Reader reader(p_path, p_content, p_resource->get_path());
	const Ref<PackedScene> scene = p_resource;
	return scene.is_valid() ? reader.scene(scene) : reader.resource(p_resource);
}

} // namespace petrichor
#endif
