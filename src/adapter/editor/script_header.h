#pragma once

#include <godot_cpp/classes/script.hpp>
#include <godot_cpp/variant/array.hpp>
#include <godot_cpp/variant/dictionary.hpp>
#include <godot_cpp/variant/string.hpp>
#include <godot_cpp/variant/string_name.hpp>

#include <utility>
#include <vector>

namespace petrichor {

// What the editor asks of a script without checking it: for its list of the classes that
// have a name, and of a script that it has just loaded.
struct ScriptHeader {
	godot::String class_name;
	// The class that it extends, by its global name or as the engine's class. Where it extends
	// a file whose class has no name, what that one extends.
	godot::String base;
	godot::String icon_path;
	std::vector<std::pair<godot::StringName, std::vector<godot::StringName>>> signals;
	bool is_abstract = false;
	bool is_tool = false;
};

// From the text alone, and those of the files that it extends by their paths. Any thread may
// ask: the editor does from the one that scans the project
// (editor/file_system/editor_file_system.cpp:384, 1310, 2095-2105; 6b1d992).
ScriptHeader read_header(const godot::String &p_path, const godot::String &p_source);
// The line of a method of the script's class, from 1, or -1.
int32_t line_of_function(const godot::String &p_source, const godot::String &p_function);
// Whether the class of the script at `p_path` stands below that of `p_other`, or is the same,
// from the texts of the files. Also true where nobody can say it: a name above it that is
// not there, or classes that extend each other in a circle. The engine asks before it puts an
// object into a typed array or dictionary, and an array that has one wrong object ends up
// empty (core/variant/container_type_validate.cpp:108, core/variant/array.cpp:230-237; 6b1d992). So
// with a no, a list in a resource would be gone when somebody saves it.
bool inherits_script(const godot::String &p_path, const godot::Ref<godot::Script> &p_other);
godot::Dictionary global_class(const godot::Array &p_classes, const godot::String &p_name);
// Resolve named bases through the project's class list, including their signals.
godot::String native_base(ScriptHeader &r_header);

} // namespace petrichor
