#pragma once

#include "exec/exec.h"

#include <godot_cpp/classes/resource.hpp>
#include <godot_cpp/classes/resource_loader.hpp>

#include <unordered_set>

namespace petrichor {

// The resource at a path as the engine's loader gives it, or null. Not by the methods of
// godot-cpp: a Variant that is made from the Ref that they return releases a script of this
// language once too often, and the next one that goes with it ends the program.
inline godot::Ref<godot::Resource> load_resource(const godot::String &p_path) {
	return godot::ResourceLoader::get_singleton()->call("load", p_path);
}
// What a load on the engine's threads has given (ResourceLoader::load_threaded_request).
inline godot::Ref<godot::Resource> loaded_resource(const godot::String &p_path) {
	return godot::ResourceLoader::get_singleton()->call("load_threaded_get", p_path);
}

struct PreloadedValue {
	godot::Variant held;
	exec::Slot reference[2];
};

bool bind_preload(const exec::Image &p_image, uint32_t p_request, const exec::Host::Types &p_types, exec::RequestFn &r_fn, std::string &r_error);
bool prepare_entries(const exec::Image &p_image, std::string &r_error);
// What the code of these objects, each with its id and class, can still read of what is loaded.
std::unordered_set<std::shared_ptr<const PreloadedValue>> retain_preloads(const std::vector<std::pair<uint64_t, std::shared_ptr<const exec::Class>>> &p_live);
// What code of the program that the host enters or wakes has to hold until it is back.
struct PreloadBatch;
std::vector<std::shared_ptr<const PreloadBatch>> retain_running(const exec::Image &p_image);
bool prepare_preloads(const exec::Image &p_image, std::vector<std::shared_ptr<const PreloadBatch>> &r_held, std::string &r_error);

} // namespace petrichor
