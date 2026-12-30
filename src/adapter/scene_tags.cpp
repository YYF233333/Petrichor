#include "adapter/scene_tags.h"

#ifdef TOOLS_ENABLED
#include "adapter/editor/inspector.h"
#endif
#include "adapter/export_info.h"
#include "adapter/pet_script.h"

#include <godot_cpp/classes/resource_saver.hpp>
#include <godot_cpp/classes/scene_state.hpp>

using namespace godot;

namespace petrichor {

namespace {

// ResourceSaver.save(load("...tscn"), "...scn") never packs a node. Only
// this path needs to supply the same storage record without an instance.
Ref<PetScript> script_of(Ref<SceneState> p_state, int32_t p_index) {
	HashSet<uint64_t> seen;
	while (!seen.has(p_state->get_instance_id())) {
		seen.insert(p_state->get_instance_id());
		for (int32_t j = 0; j < p_state->get_node_property_count(p_index); ++j) {
			if (p_state->get_node_property_name(p_index, j) == StringName("script")) {
				return p_state->get_node_property_value(p_index, j);
			}
		}
		const Ref<PackedScene> base = p_state->get_node_instance(p_index);
		if (base.is_null()) {
			return {};
		}
		p_state = base->get_state();
		p_index = 0;
	}
	return {};
}

PackedStringArray unmarked(const Ref<SceneState> &p_state, int32_t p_index) {
	PackedStringArray names;
	Ref<PetScript> script;
	for (int32_t j = 0; j < p_state->get_node_property_count(p_index); ++j) {
		const String name = p_state->get_node_property_name(p_index, j);
		if (name == STORED_CONTAINERS) {
			return {};
		}
		const Variant value = p_state->get_node_property_value(p_index, j);
		if ((value.get_type() == Variant::ARRAY && Array(value).is_typed()) ||
				(value.get_type() == Variant::DICTIONARY && Dictionary(value).is_typed())) {
			if (script.is_null()) {
				script = script_of(p_state, p_index);
				if (script.is_null()) {
					return {};
				}
			}
#ifdef TOOLS_ENABLED
			if (script->inspector) {
				if (script->inspector->restore_tags(name)) {
					names.push_back(name);
				}
				continue;
			}
#endif
			if (const Property *property = script->property(name); property && property->restore_tags) {
				names.push_back(name);
			}
		}
	}
	return names;
}

} // namespace

bool PetSceneSaver::_recognize(const Ref<Resource> &p_resource) const {
	return p_resource->get_class() == PackedScene::get_class_static();
}

bool PetSceneSaver::_recognize_path(const Ref<Resource> &p_resource, const String &p_path) const {
	const String ext = p_path.get_extension().to_lower();
	if (ext != "scn" && ext != "res") {
		return false;
	}
	const Ref<PackedScene> scene = p_resource;
	const Ref<SceneState> state = scene->get_state();
	for (int32_t i = 0; i < state->get_node_count(); ++i) {
		if (!unmarked(state, i).is_empty()) {
			return true;
		}
	}
	return false;
}

Error PetSceneSaver::_save(const Ref<Resource> &p_resource, const String &p_path, uint32_t p_flags) {
	const Ref<PackedScene> scene = p_resource;
	const Ref<SceneState> state = scene->get_state();
	Dictionary bundle = scene->get("_bundled");
	PackedStringArray names = bundle["names"];
	Array values = Array(bundle["variants"]).duplicate();
	const PackedInt32Array nodes = bundle["nodes"];
	const int32_t marker = int32_t(names.size());
	names.push_back(STORED_CONTAINERS);
	PackedInt32Array out;
	// SceneState::get_bundled_scene (6b1d992 scene/resources/packed_scene.cpp:1871-1906).
	int64_t at = 0, start = 0;
	for (int32_t i = 0; i < state->get_node_count(); ++i) {
		const int64_t count = at + 5;
		at = count + 1 + 2 * int64_t(nodes[count]);
		at += 1 + nodes[at]; // Groups.
		const PackedStringArray fields = unmarked(state, i);
		if (fields.is_empty()) {
			continue;
		}
		int64_t before = count + 1;
		for (int32_t j = 0; j < nodes[count]; ++j) {
			if (state->get_node_property_name(i, j) == StringName("script")) {
				before += 2 * (j + 1);
				break;
			}
		}
		out.append_array(nodes.slice(start, count));
		out.push_back(nodes[count] + 1);
		out.append_array(nodes.slice(count + 1, before));
		out.push_back(marker);
		out.push_back(int32_t(values.size()));
		values.push_back(String(",").join(fields));
		start = before;
	}
	out.append_array(nodes.slice(start));
	bundle["nodes"] = out;
	bundle["names"] = names;
	bundle["variants"] = values;
	Ref<PackedScene> copy;
	copy.instantiate();
	for (const Variant &row : scene->get_property_list()) {
		const Dictionary info = row;
		if (int64_t(info["usage"]) & PROPERTY_USAGE_STORAGE) {
			const StringName name = info["name"];
			copy->set(name, name == StringName("_bundled") ? Variant(bundle) : scene->get(name));
		}
	}
	return ResourceSaver::get_singleton()->save(copy, p_path, BitField<ResourceSaver::SaverFlags>(p_flags & ~ResourceSaver::FLAG_CHANGE_PATH));
}

} // namespace petrichor
