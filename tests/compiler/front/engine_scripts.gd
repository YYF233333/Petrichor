# Loads every GDScript file of a project in the engine and writes what its reflection tells of
# the members, in the form of gdscript_members.cpp, which reads them from the text:
#
#     godot --headless --path <project> --script <this file> -- <out.txt>
#
# It takes the same lists as src/adapter/editor/foreign_members.cpp. The project has to be
# imported first. engine_scripts.py compares the two.
extends SceneTree


func element_of(text: String) -> String:
	# `Node`, or of an exported variable `24/34:Node`.
	var colon := text.find(":")
	if colon < 0:
		return text
	var type := int(text.get_slice("/", 0))
	return text.substr(colon + 1) if type == TYPE_OBJECT else type_string(type)


func type_of(info: Dictionary) -> String:
	match info.type:
		TYPE_NIL:
			return "Variant" if info.usage & PROPERTY_USAGE_NIL_IS_VARIANT else "void"
		TYPE_OBJECT:
			return info["class_name"]
		TYPE_ARRAY, TYPE_DICTIONARY:
			if info.hint in [PROPERTY_HINT_ARRAY_TYPE, PROPERTY_HINT_DICTIONARY_TYPE, PROPERTY_HINT_TYPE_STRING]:
				return "%s[%s]" % [type_string(info.type), ";".join(Array(info.hint_string.split(";")).map(element_of))]
	return type_string(info.type)


func params_of(method: Dictionary) -> String:
	var first_default: int = method.args.size() - method.default_args.size()
	var params: PackedStringArray
	for i: int in method.args.size():
		params.append("%s: %s%s" % [method.args[i].name, type_of(method.args[i]), " = ?" if i >= first_default else ""])
	return "(%s)" % ", ".join(params)


# Each list has the script's own first, and then those of its base.
func own(script: Script, list: Callable) -> Array:
	var base := script.get_base_script()
	var all: Array = list.call(script)
	return all.slice(0, all.size() - (list.call(base).size() if base else 0))


func variables(script: Script) -> Array:
	return script.get_script_property_list().filter(func(info: Dictionary) -> bool: return info.usage & PROPERTY_USAGE_SCRIPT_VARIABLE)


func members_of(script: Script) -> PackedStringArray:
	var lines: PackedStringArray
	for method: Dictionary in own(script, func(of: Script) -> Array: return of.get_script_method_list()):
		if method.name.begins_with("@"):
			continue  # An accessor, or what gives the variables their values.
		var words := "static func " if method.flags & METHOD_FLAG_STATIC else "func "
		lines.append(words + method.name + params_of(method) + ("..." if method.flags & METHOD_FLAG_VARARG else "") + " -> " + type_of(method["return"]))
	for info: Dictionary in own(script, variables):
		lines.append("var %s: %s" % [info.name, type_of(info)])
	# The script object itself lists the static ones, those of the bases first.
	var base := script.get_base_script()
	var statics := func(of: Script) -> Array:
		return of.get_property_list().filter(func(info: Dictionary) -> bool: return info.usage & PROPERTY_USAGE_SCRIPT_VARIABLE)
	for info: Dictionary in statics.call(script).slice(statics.call(base).size() if base else 0):
		lines.append("var %s: %s" % [info.name, type_of(info)])
	for found: Dictionary in own(script, func(of: Script) -> Array: return of.get_script_signal_list()):
		lines.append("signal " + found.name)
	var constants := script.get_script_constant_map()
	for name: String in constants:
		var value: Variant = constants[name]
		var type: String = value.get_class() if value is Object else ("Variant" if value == null else type_string(typeof(value)))
		lines.append("const %s: %s%s" % [name, type, " = %d" % value if value is int else ""])
	lines.sort()
	if script.is_abstract():
		lines.insert(0, "abstract")
	return lines


func scripts_in(folder: String) -> PackedStringArray:
	var found: PackedStringArray
	for file: String in DirAccess.get_files_at(folder):
		if file.get_extension() == "gd":
			found.append(folder.path_join(file))
	for inner: String in DirAccess.get_directories_at(folder):
		if not inner.begins_with("."):
			found.append_array(scripts_in(folder.path_join(inner)))
	return found


func _initialize() -> void:
	var out := FileAccess.open(OS.get_cmdline_user_args()[0], FileAccess.WRITE)
	var paths := scripts_in("res://")
	var start := Time.get_ticks_usec()
	var scripts := Array(paths).map(func(path: String) -> Script: return load(path))
	var loaded := Time.get_ticks_usec()
	for i: int in paths.size():
		out.store_line("script " + paths[i])
		var script: Script = scripts[i]
		if script and script.get_instance_base_type():
			out.store_line("\n".join(members_of(script)))
		else:
			out.store_line("not compiled")
	print("%d scripts, loaded in %d ms, read in %d ms" % [paths.size(), (loaded - start) / 1000, (Time.get_ticks_usec() - loaded) / 1000])
	quit()
