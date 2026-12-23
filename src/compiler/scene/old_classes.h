#pragma once

#include "compiler/snapshot/engine_api.h"

#include <string_view>

namespace petrichor::compiler::scene {

// The class that the engine makes where a scene or resource file says `p_name`, which can be
// a name of Godot 3. Empty where it has none, such as one of an extension that is not loaded.
std::string_view class_today(std::string_view p_name, const snapshot::EngineApiTable &p_engine);

} // namespace petrichor::compiler::scene
