#pragma once

#ifdef TOOLS_ENABLED
#include <godot_cpp/variant/packed_string_array.hpp>

namespace petrichor {

// For the tests: reads every scene and resource of the project that is a text with the front
// end's own reader and from the engine (scene_reader.h), and gives what differs, then how many
// there were. A line has `node:` for the nodes and connections of a scene, where nothing may
// differ. With `inside:` it is about a value inside of a resource, which has gone through the
// engine's setters: only what the text writes is compared there, and some of that differs, as
// the code of a visual shader does, which the engine writes anew.
godot::PackedStringArray compare_scenes();

} // namespace petrichor
#endif
