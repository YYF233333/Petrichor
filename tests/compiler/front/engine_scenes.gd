# Opens every scene of a project in the engine and writes what comes of it, in the form of
# test_scenes.cpp, which writes the same from the front end's facts:
#
#     godot --headless --path <project> --script <this file> -- <out.txt>
#
# engine_scenes.py copies a project so that this works without its assets.
extends SceneTree

const INHERITED := 32  # Object::CONNECT_INHERITED, which scripts do not see.

const ASKED: PackedStringArray = ["%Same", "%N1", "%N2", "%N3", "N1/%Same"]

var lines: PackedStringArray
# By the path that is asked and the script that asks: the nodes that it leads to, the scenes
# where it leads nowhere, and "?" where that is the root's scene alone.
var hits: Dictionary[String, Dictionary]
var missing: Dictionary[String, Dictionary]
var open: Dictionary[String, bool]


func script_of(object: Object) -> String:
	var script: Script = object.get_script()
	return script.resource_path if script else "-"


func path_of(root: Node, node: Node) -> String:
	return str(root.get_path_to(node)) if node and (node == root or root.is_ancestor_of(node)) else "-"


func shown(value: Variant) -> String:
	match typeof(value):
		TYPE_OBJECT:
			return "object" if value else "null"
		TYPE_ARRAY:
			return "[" + ", ".join(value.map(shown)) + "]"
		TYPE_DICTIONARY:
			return "{" + ", ".join(value.keys().map(func(key: Variant) -> String: return shown(key) + ": " + shown(value[key]))) + "}"
		TYPE_NIL, TYPE_BOOL, TYPE_INT, TYPE_STRING, TYPE_STRING_NAME, TYPE_NODE_PATH:
			return var_to_str(value)
		TYPE_FLOAT:
			return "%.4f" % value if is_finite(value) else str(value)
	return type_string(typeof(value))


func write_node(root: Node, node: Node) -> void:
	lines.append("node %s %s %s owner %s%s" % [path_of(root, node), node.get_class(), script_of(node), path_of(root, node.owner),
			" unique" if node.unique_name_in_owner else ""])
	for child in node.get_children():
		write_node(root, child)


func write_connections(root: Node, node: Node) -> void:
	for entry in node.get_signal_list():
		for connection in node.get_signal_connection_list(entry.name):
			var callable: Callable = connection.callable
			var target := callable.get_object()
			if not connection.flags & CONNECT_PERSIST or not target is Node:
				continue
			lines.append("connection %s %s %s %s %d %d %s" % [path_of(root, node), entry.name, path_of(root, target), callable.get_method(),
					connection.flags & ~INHERITED, callable.get_unbound_arguments_count(), shown(callable.get_bound_arguments())])
	for child in node.get_children():
		write_connections(root, child)


func ask(path: String, root: Node, node: Node, entry: bool) -> void:
	var script: Script = node.get_script()
	while script:
		for asked in ASKED:
			var key := "path %s by %s:" % [asked, script.resource_path]
			var found := node.get_node_or_null(asked)
			if found:
				hits.get_or_add(key, {})["%s %s" % [found.get_class(), script_of(found)]] = true
			elif node == root and asked[0] == "%" and not entry:
				open[key] = true
			else:
				missing.get_or_add(key, {})[path] = true
		script = script.get_base_script()
	for child in node.get_children():
		ask(path, root, child, entry)


func write_paths(folder: String) -> void:
	for file in DirAccess.get_files_at(folder):
		for asked in ASKED if file.ends_with(".gd") else PackedStringArray():
			var key := "path %s by %s:" % [asked, folder.path_join(file)]
			var found: Array = hits.get(key, {}).keys()
			var lacking: Array = missing.get(key, {}).keys()
			found.sort()
			lacking.sort()
			lines.append(key + "".join(found.map(func(hit: String) -> String: return " %s," % hit))
					+ "".join(lacking.map(func(scene: String) -> String: return " not in " + scene)) + (" ?" if key in open else ""))
	for inner in DirAccess.get_directories_at(folder):
		if not inner.begins_with("."):
			write_paths(folder.path_join(inner))


# The values as the file has them, before a setter sees them.
func write_layer(state: SceneState) -> void:
	for i in state.get_node_count():
		for j in state.get_node_property_count(i):
			var name := state.get_node_property_name(i, j)
			if name != &"script":
				lines.append("stored %s %s %s" % [str(state.get_node_path(i)).trim_prefix("./"), name, shown(state.get_node_property_value(i, j))])


func scenes_in(folder: String) -> PackedStringArray:
	var found: PackedStringArray
	for file in DirAccess.get_files_at(folder):
		if file.ends_with(".tscn"):
			found.append(folder.path_join(file))
	for inner in DirAccess.get_directories_at(folder):
		if not inner.begins_with("."):
			found.append_array(scenes_in(folder.path_join(inner)))
	return found


func _init() -> void:
	ResourceLoader.set_abort_on_missing_resources(false)
	var paths := scenes_in("res://")
	paths.sort()
	var entries: PackedStringArray = [ResourceUID.ensure_path(ProjectSettings.get_setting("application/run/main_scene", ""))]
	for setting in ProjectSettings.get_property_list():
		if setting.name.begins_with("autoload/"):
			entries.append(ResourceUID.ensure_path(ProjectSettings.get_setting(setting.name).trim_prefix("*")))
	for path in paths:
		lines.append("scene " + path)
		var scene: PackedScene = load(path)
		if not scene:
			lines.append("does not load")
			continue
		var first := lines.size()
		write_layer(scene.get_state())
		var stored := lines.slice(first)
		stored.sort()
		lines.resize(first)
		lines.append_array(stored)
		var root := scene.instantiate()
		if not root:
			lines.append("does not open")
			continue
		write_node(root, root)
		var before := lines.size()
		write_connections(root, root)
		var connections := lines.slice(before)
		connections.sort()
		lines.resize(before)
		lines.append_array(connections)
		ask(path, root, root, path in entries)
		root.free()
	lines.append("scene paths")
	write_paths("res://")
	var file := FileAccess.open(OS.get_cmdline_user_args()[0], FileAccess.WRITE)
	file.store_string("\n".join(lines) + "\n")
	file.close()
	quit()
