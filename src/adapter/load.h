#pragma once

#include "exec/exec.h"

#include <godot_cpp/classes/resource.hpp>
#include <godot_cpp/classes/resource_loader.hpp>

#include <cstdint>
#include <memory>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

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

// A program can read what it preloads as long as a script, a function, a task or a call has this.
struct PreloadedValue {
	godot::Variant held;
	exec::Slot reference[2];

	uint64_t object() const { return reference[0]; }
};
using Preloads = std::vector<std::shared_ptr<const PreloadedValue>>;

bool bind_preload(const exec::Image &p_image, uint32_t p_request, const exec::Host::Types &p_types, exec::RequestFn &r_fn, std::string &r_error);
bool prepare_entries(const exec::Image &p_image, std::string &r_error);
bool prepare_preloads(const exec::Image &p_image, Preloads &r_held, std::string &r_error);
Preloads retain_running(const exec::Image &p_image);
// What the code of these objects can still read of what is loaded, in the order of the paths.
Preloads retain_preloads(const std::vector<std::pair<uint64_t, std::shared_ptr<const exec::Class>>> &p_live);

// Which objects lead to which as the game ends. One with a script leads to each preloaded resource
// that its code can read, and to what its members and connections hold.
class PreloadLinks {
	std::unordered_map<const exec::Class *, std::vector<uint64_t>> readable;

	void add_next(uint64_t p_object, std::vector<uint64_t> &r_open);
	std::unordered_set<uint64_t> follow(std::vector<uint64_t> p_open, uint64_t p_to = 0);

public:
	std::unordered_set<uint64_t> from(uint64_t p_object);
	bool leads(const exec::TypeRecord &p_type, const exec::Slot *p_at, uint64_t p_to);
};

} // namespace petrichor
