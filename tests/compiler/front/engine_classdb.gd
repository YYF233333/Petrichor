# Writes what the running engine's ClassDB has, in the form of engine_api.py, which writes
# the same from extension_api.json. engine_compare.py holds one to the other:
#
#     godot --headless --editor --path <an empty project> --script <this file> -- <out.txt>
#
# As the editor, since only that can create the classes of the editor.
extends SceneTree

const GROUPS := PROPERTY_USAGE_CATEGORY | PROPERTY_USAGE_GROUP | PROPERTY_USAGE_SUBGROUP

var lines: PackedStringArray


func line(fields: Array) -> void:
	var texts: PackedStringArray
	for field: Variant in fields:
		texts.append(str(int(field) if field is bool else field).c_escape().replace("\\\"", "\"").replace("\\'", "'"))
	lines.append("\t".join(texts))


# As get_property_info_type_name() in core/extension/extension_api_dump.cpp.
func type_of(info: Dictionary, result: bool = false) -> String:
	var usage: int = info.usage
	if info.type == TYPE_INT and info.hint == PROPERTY_HINT_INT_IS_POINTER:
		return (info.hint_string if info.hint_string else "void") + "*"
	if info.type == TYPE_INT and usage & (PROPERTY_USAGE_CLASS_IS_ENUM | PROPERTY_USAGE_CLASS_IS_BITFIELD):
		return ("enum::" if usage & PROPERTY_USAGE_CLASS_IS_ENUM else "bitfield::") + str(info["class_name"])
	if info["class_name"] != &"" and not (info.type == TYPE_INT and usage & PROPERTY_USAGE_ARRAY):
		return info["class_name"]
	if info.type == TYPE_ARRAY and info.hint == PROPERTY_HINT_ARRAY_TYPE:
		return "typedarray::" + info.hint_string
	if info.type == TYPE_DICTIONARY and info.hint == PROPERTY_HINT_DICTIONARY_TYPE:
		return "typeddictionary::" + info.hint_string
	if info.type == TYPE_OBJECT:
		return info.hint_string if info.hint == PROPERTY_HINT_RESOURCE_TYPE else "Object"
	if info.type == TYPE_NIL:
		return "" if result and not usage & PROPERTY_USAGE_NIL_IS_VARIANT else "Variant"
	return type_string(info.type)


func write_class(name: StringName, singletons: Dictionary) -> void:
	line(["class", name, ClassDB.get_parent_class(name), ClassDB.can_instantiate(name), singletons.has(name)])
	for method in ClassDB.class_get_method_list(name, true):
		var arguments: Array = method.args
		var defaults: Array = method.default_args
		var flags: int = method.flags
		var fields: Array = ["method", method.name,
				("v" if flags & METHOD_FLAG_VIRTUAL else "") + ("s" if flags & METHOD_FLAG_STATIC else "") + ("a" if flags & METHOD_FLAG_VARARG else ""),
				defaults.size(), type_of(method.return, true)]
		for i in arguments.size():
			var at := i - (arguments.size() - defaults.size())
			fields.append_array([arguments[i].name, type_of(arguments[i]), var_to_str(defaults[at]) if at >= 0 else ""])
		line(fields)
	for property in ClassDB.class_get_property_list(name, true):
		if not property.usage & GROUPS and not (property.type == TYPE_NIL and property.usage & PROPERTY_USAGE_ARRAY):
			line(["property", property.name, type_of(property), ClassDB.class_get_property_getter(name, property.name), ClassDB.class_get_property_setter(name, property.name)])
	for entry in ClassDB.class_get_signal_list(name, true):
		var fields: Array = ["signal", entry.name]
		for argument: Dictionary in entry.args:
			fields.append_array([argument.name, type_of(argument)])
		line(fields)
	var in_enums: Dictionary
	for of in ClassDB.class_get_enum_list(name, true):
		var fields: Array = ["enum", of, ClassDB.is_class_enum_bitfield(name, of, true)]
		for case in ClassDB.class_get_enum_constants(name, of, true):
			in_enums[case] = true
			fields.append_array([case, ClassDB.class_get_integer_constant(name, case)])
		line(fields)
	for constant in ClassDB.class_get_integer_constant_list(name, true):
		if not in_enums.has(constant):
			line(["constant", constant, ClassDB.class_get_integer_constant(name, constant)])


func _init() -> void:
	var singletons: Dictionary
	for name in Engine.get_singleton_list():
		singletons[StringName(name)] = true
		singletons[StringName(Engine.get_singleton(name).get_class())] = true
	var classes := ClassDB.get_class_list()
	classes.sort()
	for name in classes:
		write_class(name, singletons)
	var file := FileAccess.open(OS.get_cmdline_user_args()[0], FileAccess.WRITE)
	file.store_string("\n".join(lines) + "\n")
	file.close()
	quit()
