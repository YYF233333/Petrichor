# Opens every scene of a project and writes what each path leads to, for each script that a node has there:
#
#     godot --headless --path <project> --script <this file> -- <out.json>
#
# scenes.py holds the compiler to that.
extends SceneTree

const PATHS := 24

var carriers: Dictionary[String, Array]  # By script: its nodes, each with the root of its scene.


func bases(name: StringName) -> Array:
	var found := []
	while name and name != &"Object":
		found.append(name)
		name = ClassDB.get_parent_class(name)
	return found


func chain(node: Node) -> Array:
	var script: Script = node.get_script()
	return [script.resource_path] + bases(script.get_instance_base_type()) if script else bases(node.get_class())


func walk(root: Node, node: Node) -> void:
	var script: Script = node.get_script()
	if script:
		carriers.get_or_add(script.resource_path, []).append([root, node])
	for child in node.get_children():
		walk(root, child)


func asked(root: Node, node: Node, at: Node, paths: Dictionary) -> void:
	if at != node:
		paths[str(node.get_path_to(at))] = true
	if at.unique_name_in_owner:
		paths["%" + at.name] = true
	for child in at.get_children():
		asked(root, node, child, paths)


# Whether the path leaves the scene, or asks its root for a name that the scene around it could have.
func leaves(root: Node, node: Node, path: String) -> bool:
	if path[0] == "%":
		return node == root
	for part in path.split("/"):
		if part != "..":
			return false
		if node == root:
			return true
		node = node.get_parent()
	return false


func _init() -> void:
	var files := DirAccess.get_files_at("res://")
	files.sort()
	for file in files:
		if file.ends_with(".tscn"):
			var scene: Node = load("res://" + file).instantiate()
			walk(scene, scene)
	var out := {}
	for script in carriers:
		var paths := { "Nowhere": true }
		for at in carriers[script]:
			asked(at[0], at[1], at[0], paths)
		out[script] = {}
		# Evenly from all of them, with the one that is nowhere.
		var every := paths.keys()
		for n in mini(every.size(), PATHS):
			var path: String = every[n * every.size() / mini(every.size(), PATHS)]
			var said := { hits = [], lacks = 0, open = false }
			for at in carriers[script]:
				var found: Node = at[1].get_node_or_null(path)
				if found:
					said.hits.append(chain(found))
				elif leaves(at[0], at[1], path):
					said.open = true
				else:
					said.lacks += 1
			out[script][path] = said
	FileAccess.open(OS.get_cmdline_user_args()[0], FileAccess.WRITE).store_string(JSON.stringify(out))
	quit()
