#pragma once

#ifdef TOOLS_ENABLED
#include "compiler/scene/scene_model.h"

#include <godot_cpp/classes/packed_scene.hpp>
#include <godot_cpp/templates/hash_set.hpp>

#include <memory>
#include <optional>

namespace petrichor {

void read_deferred(const godot::Ref<godot::PackedScene> &p_scene, int32_t p_index, godot::HashSet<godot::StringName> &r_names);

// The model of a scene or resource that the engine has read from a binary or imported file
// with this content. Without a content, of a scene that is open in the editor, packed from
// its nodes: its content is a fingerprint of the model. The front end's own reader takes
// the files that are texts (scene/scene_text.cpp).
std::shared_ptr<const compiler::scene::SceneModel> read_scene(const godot::Ref<godot::Resource> &p_resource, compiler::base::FileId p_path, const std::optional<compiler::base::Fingerprint> &p_content);

} // namespace petrichor
#endif
