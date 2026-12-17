#pragma once

#include <godot_cpp/variant/packed_byte_array.hpp>
#include <godot_cpp/variant/string.hpp>

#include <map>
#include <string>
#include <vector>

namespace petrichor {

// The loads that code of this language starts while scripts of this language
// load on the thread (spec §7.6).

// A script of this language whose load the engine has handed to its loader
// on this thread, until the loader returns it. Nested loads end in reverse
// order.
void begin_file_load(const godot::String &p_path);
void end_file_load();

// Why code of this language may not load `p_path` now: the files that the
// engine loads with it, not in its cache, lead to a script of this language
// still loading on this thread, which the engine would give them as null
// (core/io/resource_loader.cpp:1046-1057; 6b1d992). Empty when it may. A
// GDScript file that this thread is compiling is not in the cache either, and
// nothing tells it from one not loaded, so a load that it would not repeat
// is stopped too (spec §7.6); before 4.6 the engine caches it, and a cached
// GDScript counts as not cached until it can be instantiated. The files are
// those that the build wrote in ENGINE_LOADS_PATH, for a script of this
// language those that its loader loads before its code runs; that code
// checks its own loads as it runs.
godot::String load_cycle(const godot::String &p_path);

// Why the last load_resource() on this thread gave nothing when it did not
// load at all, as load_cycle() says; empty when it loaded or tried.
const godot::String &refused_load();
void set_refused_load(const godot::String &p_why);

// What the build writes for load_cycle(): what each GDScript, scene or
// resource file loads, by its path (compiler::ScriptClasses::engine_loads()).
extern const char *const ENGINE_LOADS_PATH;
godot::PackedByteArray engine_loads_bytes(const std::map<std::string, std::vector<std::string>> &p_loads);

} // namespace petrichor
