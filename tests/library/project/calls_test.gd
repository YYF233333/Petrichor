extends RefCounted

# Calls of the engine's methods, new objects, free(), singletons and autoloads
# (calls.py writes the program). That it loads says that the run time has the
# same line for each method of the engine as the API of the build.

var program := RefCounted.new()
var wrong := 0
var count := 0
var done := false

func is_(name: String, args: Array, want) -> void:
	var got = program.callv(name, args)
	var report := PetExecTest.take_report()
	expect(name, report.get_slice(": ", 1).get_slice(" ", 0) if report else got, want)

func expect(name: String, got, want) -> void:
	count += 1
	if typeof(got) != typeof(want) or got != want:
		wrong += 1
		print("  %s: %s, not %s" % [name, got, want])

func run(tree: SceneTree) -> void:
	program.set_script(PetExecTest.load_core_e("res://calls.e"))
	if program.get_script() == null:
		return
	var root: Node = program.new_Node()
	var child: Node = program.new_Node()
	child.name = "child"
	is_("child_count", [root, false], 0)
	is_("add_child", [root, child, false, 0], null)
	is_("child_count", [root, false], 1)
	is_("parent", [child], root)
	is_("parent", [root], null)
	is_("set_owner", [child, root], null)
	is_("find_children", [root, "*", "", true, true], Array([child], TYPE_OBJECT, &"Node", null))
	is_("priority", [child, 5], null)
	is_("priority", [child, 1 << 31], "NarrowInt")
	expect("the priority", child.process_priority, 5)
	expect("the owner", child.owner, root)
	# an argument that can be missing
	var list := Tree.new()
	expect("the first item", program.create_item(list, null, -1), list.get_root())
	expect("an item below it", program.create_item(list, list.get_root(), -1), list.get_root().get_first_child())
	list.free()
	# static, and one that tells why it failed
	is_("exists", ["res://calls.e"], true)
	is_("exists", ["res://none"], false)
	is_("open", ["res://none", 1], null)
	is_("try_open", ["res://none", 1], "Err(%d)" % ERR_FILE_NOT_FOUND)
	var file: FileAccess = program.open("res://calls.e", 1)
	expect("holds on a file", file.get_reference_count(), 1)
	is_("length", [file], FileAccess.get_file_as_bytes("res://calls.e").size())
	expect("a file that opens", program.try_open("res://calls.e", 1).get_slice("#", 0), "Ok(<FileAccess")
	# any number of arguments
	var heard := []
	is_("add_signal", [root, "met", []], null)
	root.connect("met", func(a, b): heard.append([a, b]))
	is_("emit", [root, &"met", [1, "x"]], OK)
	expect("what a signal brings", heard, [[1, "x"]])
	# free(): not a counted object, and not the receiver of a call that runs
	var resource: Resource = program.new_Resource()
	expect("holds on a resource", resource.get_reference_count(), 1)
	is_("free_it", [resource], "FreeRefused")
	is_("free_it", [program], "FreeRefused")
	is_("free_it", [root], null)
	expect("a node after free()", is_instance_valid(root) or is_instance_valid(child), false)
	is_("the_engine", [], Engine)
	is_("autoload", [], tree.root.get_node("Main"))
	tree.root.get_node("Main").free()
	is_("autoload", [], "AutoloadMissing")
	done = true
	print("%d calls of the engine, %d wrong" % [count, wrong])
