#pragma once

#include "runtime/class_image.h"

#include <godot_cpp/classes/ref.hpp>
#include <godot_cpp/variant/packed_byte_array.hpp>
#include <godot_cpp/variant/string.hpp>

namespace petrichor {
class PetScript;

godot::String cache_path(const godot::String &p_script_path);
ClassHandle load_compiled(const godot::String &p_compiled_path, const godot::String &p_script_path, const godot::String *p_source, godot::String &r_error, godot::Ref<PetScript> &r_base);
godot::PackedByteArray compiled_bytes(const bytecode::Module &p_module);
bool write_compiled(const godot::String &p_compiled_path, const ClassImage &p_image);

} // namespace petrichor
