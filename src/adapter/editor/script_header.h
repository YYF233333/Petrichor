#pragma once

#include <godot_cpp/variant/string.hpp>

namespace petrichor {

// What the editor asks of a script without checking it: for its list of the classes that
// have a name, and of a script that it has just loaded.
struct ScriptHeader {
	godot::String class_name;
	// The class that it extends, by its global name or as the engine's class. Where it extends
	// a file whose class has no name, what that one extends.
	godot::String base;
	godot::String icon_path;
	bool is_abstract = false;
	bool is_tool = false;
};

// From the text alone, and those of the files that it extends by their paths. Any thread may
// ask: the editor does from the one that scans the project
// (editor/file_system/editor_file_system.cpp:384, 1310, 2095-2105; 6b1d992).
ScriptHeader read_header(const godot::String &p_path, const godot::String &p_source);
// The line of a method of the script's class, from 1, or -1.
int32_t line_of_function(const godot::String &p_source, const godot::String &p_function);
// The engine's class under it, through the list that the project has of its classes.
godot::String native_base(const ScriptHeader &p_header);

} // namespace petrichor
