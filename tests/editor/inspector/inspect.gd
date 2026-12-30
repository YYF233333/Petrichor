@tool
extends RefCounted

var tests
const MAIN := "res://main.tscn"
const CHILD := "res://child.tscn"
const ITEM := "res://item.tres"
const NESTED := "res://nested.tscn"
const DERIVED := "res://derived.tscn"
const OUTER := "res://outer.tscn"


func property(key: String) -> EditorProperty:
	for p: EditorProperty in EditorInterface.get_inspector().find_children("*", "EditorProperty", true, false):
		if p.get_edited_property() == key:
			return p
	return null


func wait_for(ready: Callable) -> bool:
	var start := Time.get_ticks_msec()
	while not ready.call():
		if Time.get_ticks_msec() - start > 8000:
			return false
		await tests.frames(1)
	return true


func inspect(obj: Object) -> void:
	EditorInterface.inspect_object(obj)
	await tests.frames(6)


func widgets() -> void:
	var edit := property("title").find_children("*", "LineEdit", true, false)
	var spin := property("hp").find_children("*", "EditorSpinSlider", true, false)
	tests.check(not edit.is_empty() and edit[0].text == "", "empty String in the text editor")
	tests.check(not spin.is_empty() and spin[0].value == 0, "zero in the number editor")


func sample(extension: String, lines: String) -> Node:
	var path := "user://stored.tscn"
	var file := FileAccess.open(path, FileAccess.WRITE)
	file.store_string("""[gd_scene format=3]

[ext_resource type="Script" path="res://values.%s" id="1"]

[sub_resource type="Curve" id="curve"]

[node name="Stored" type="Node"]
script = ExtResource("1")
%s
""" % [extension, lines])
	file.close()
	return ResourceLoader.load(path, "", ResourceLoader.CACHE_MODE_IGNORE).instantiate()


func stored(node: Node, expected: Dictionary, prefix: String) -> void:
	for key in expected:
		var actual = node.get(prefix + key)
		var wanted = expected[key]
		var ok: bool = typeof(actual) == typeof(wanted) and actual == wanted
		if ok and (actual is Array or actual is Dictionary):
			ok = actual.is_same_typed(wanted)
		tests.check(ok, "%s%s = %s" % [prefix, key, var_to_str(actual)])


func run(plugin: EditorPlugin) -> void:
	tests = plugin
	var gd := sample("gd", "")
	await inspect(gd)
	var reference: Script = gd.get_script()
	var rows := reference.get_script_property_list()
	print("gd ", rows.map(func(r): return r.name))
	print("gd runtime defaults ", [gd.get("hp"), gd.get("title"), gd.get("maybe")])
	tests.check(property("level") != null, "GDScript control in the inspector")
	var lines := """speed = 2
level = 2.5
tag = 7
kind = 9
names = ["a"]
xs = Array[int]([1])
ds = {"a": 2}
bare = ["a", 2]
opt = null
tex = SubResource("curve")
"""
	var both := lines
	var control := sample("gd", lines)
	print("gd stored ", [control.get("speed"), control.get("level"), control.get("tag"), control.get("kind"), control.get("names"), control.get("xs"), control.get("ds"), control.get("opt"), control.get("tex")])
	control.free()
	for line in lines.split("\n", false):
		both += "row/" + line + "\n"
	PetExecTest.hold_checks(true)
	var links := check_links("before the table", ResourceLoader.CACHE_MODE_IGNORE)
	var base: PackedScene = load(NESTED)
	var nested := base.instantiate()
	var saved_nested := PackedScene.new()
	tests.check(saved_nested.pack(nested) == OK, "pack child references before the table")
	var early_child: Node = load(DERIVED).instantiate()
	var early := sample("pet", both)
	var packed := PackedScene.new()
	var path := "user://early.tscn"
	tests.check(packed.pack(early) == OK and ResourceSaver.save(packed, path) == OK, "saved before the check ended")
	var early_text := FileAccess.get_file_as_string(path)
	tests.check("row/opt = null" in early_text and "row/speed = 2" in early_text and "hp =" not in early_text, "early save preserves old keys only")
	EditorInterface.open_scene_from_path(MAIN)
	await tests.frames(4)
	var node := EditorInterface.get_edited_scene_root()
	await inspect(node)
	PetExecTest.hold_checks(false)
	var ready := await wait_for(func(): return property("hit/at") != null)
	var script: Script = node.get_script()
	var found := script.get_script_property_list()
	print("pet ", found.map(func(r): return r.name))
	tests.check(ready, "leaves arrive on the selected node")
	if not ready:
		print(PetExecTest.check_project())
		gd.free()
		early.free()
		nested.free()
		early_child.free()
		links.free()
		return
	tests.check(script.get_base_script() == load("res://base.pet"), "base script")
	tests.check(await wait_for(func(): return links.get("by_name").get("a") == links.get_node("A")), "late dictionary values resolve")
	var a := links.get_node("A")
	tests.check(links.nodes == [a] and links.by_node == {a: "a"} and links.paths == {"a": ^"A"}, "node keys and plain paths stay distinct")
	links.free()
	check_deep(nested.get_node("Deep"), "B")
	var copy := saved_nested.instantiate()
	check_deep(copy.get_node("Deep"), "B")
	copy.free()
	check_deep(early_child.get_node("Deep"), "B")
	nested.free()
	early_child.free()
	tests.check(found[0].name == "InspectorValues" and found[-4].name == "base.pet", "derived class then base")
	widgets()
	var by_name := {}
	for row in found:
		by_name[row.name] = row
	for row in rows:
		if row.usage & PROPERTY_USAGE_CATEGORY:
			continue
		var key := String(row.name)
		if key in ["hp", "title", "maybe"]:
			continue
		var same := by_name.has(key)
		for field in ["type", "hint", "hint_string"]:
			same = same and by_name[key][field] == row[field]
		if key == "opt":
			same = by_name[key].type == TYPE_NIL and by_name[key].usage & PROPERTY_USAGE_NIL_IS_VARIANT
		tests.check(same, key + " has the GDScript type and hint")
		if not row.usage & PROPERTY_USAGE_EDITOR:
			continue
		var expected = gd.get(key)
		for prefix in ["", "row/"] if not key.begins_with("move_") else [""]:
			stored(node, {key: expected}, prefix)
	stored(node, {"hit/at": Vector2i(1, 2), "hit/damage": 0, "hp": 0, "title": "", "root": 0.0, "created": null,
			"other": 0, "maybe": null, "delayed": 0, "pending": Array([], TYPE_STRING, "", null)}, "")
	gd.free()
	var expected := {"speed": 2.0, "level": 3, "tag": "t", "kind": 1, "names": Array(["a"], TYPE_STRING, "", null),
			"xs": Array([1.0], TYPE_FLOAT, "", null), "ds": Dictionary({"a": 2}, TYPE_STRING, "", null, TYPE_INT, "", null),
			"bare": ["a", 2], "opt": null, "tex": null}
	for obj in [early, sample("pet", both)]:
		for prefix in ["", "row/"]:
			stored(obj, expected, prefix)
		obj.free()
	for value in ['["a", 1]', 'Array[int]([1])', 'Array[String](["a"])']:
		lines = 'level = null\nopt = "x"\nnames = ' + value + '\nds = {"a": "x"}\n'
		var obj := sample("pet", lines + "row/" + lines.strip_edges().replace("\n", "\nrow/"))
		for prefix in ["", "row/"]:
			stored(obj, {"level": 3, "opt": 4, "names": Array(["a"] if "String" in value else [], TYPE_STRING, "", null),
					"ds": Dictionary({}, TYPE_STRING, "", null, TYPE_INT, "", null)}, prefix)
		obj.free()
	tests.check(EditorInterface.save_scene() == OK, "saved defaults")
	tests.check(FileAccess.get_file_as_string(MAIN).split("\n", false).size() == 4, "defaults add no lines")
	await edits(node)


func shortcut(redo: bool) -> void:
	var viewport := EditorInterface.get_base_control().get_viewport()
	for pressed in [true, false]:
		var event := InputEventKey.new()
		event.keycode = KEY_Z
		event.ctrl_pressed = true
		event.shift_pressed = redo
		event.pressed = pressed
		viewport.push_input(event)
	await tests.frames(4)


func revert(p: EditorProperty) -> bool:
	EditorInterface.get_inspector().ensure_control_visible(p)
	await tests.frames(3)
	p.call("_update_editor_property_status")
	var event := InputEventMouseButton.new()
	event.position = p.get_global_rect().position + Vector2(12, 12)
	event.global_position = event.position
	event.button_index = MOUSE_BUTTON_RIGHT
	event.pressed = true
	p.get_viewport().push_input(event, true)
	event = event.duplicate()
	event.pressed = false
	p.get_viewport().push_input(event, true)
	await tests.frames(2)
	for menu: PopupMenu in p.find_children("*", "PopupMenu", true, false):
		for i in menu.item_count:
			if menu.get_item_text(i) == "Revert Value":
				menu.id_pressed.emit(menu.get_item_id(i))
				menu.hide()
				await tests.frames(4)
				return true
		menu.hide()
	return false


func saved(key: String, wanted: String, path: String = MAIN, item: Resource = null) -> void:
	var error := ResourceSaver.save(item, path) if item else EditorInterface.save_scene()
	var lines := FileAccess.get_file_as_string(path).split("\n")
	var matches := []
	for line in lines:
		if line.begins_with(key + " = "):
			matches.append(line)
	tests.check(error == OK and matches == ([] if wanted.is_empty() else [key + " = " + wanted]), "%s %s wants [%s], has %s" % [path, key, wanted, matches])


func edits(node: Node) -> void:
	var empty := {"hp": 0, "title": "", "maybe": null}
	for key in empty:
		var p := property(key)
		tests.check(p != null, key + " in inspector")
		if not p:
			continue
		var arrows := []
		p.property_can_revert_changed.connect(func(_key, shown): arrows.append(shown))
		var text := var_to_str(empty[key])
		p.emit_changed(key, empty[key])
		await tests.frames(4)
		saved(key, text)
		await shortcut(false)
		saved(key, "")
		await shortcut(true)
		saved(key, text)
		tests.check(await revert(property(key)), "revert " + key)
		saved(key, "")
		tests.check(arrows == [true, false, true, false], key + " arrows " + str(arrows))
		node.set(key, 8 if key != "title" else "x")
		node.set(key, null)
		saved(key, "null" if key == "maybe" else "")
	if node.get("maybe") == null:
		await inspect(node)
		await revert(property("maybe"))
	node.set("level", 7)
	node.set("level", null)
	tests.check(node.get("level") == 3, "withdraw to default")
	node.set("opt", null)
	saved("opt", "null")
	node.set("opt", 4)
	saved("opt", "")
	property("hit/at").emit_changed("hit/at", Vector2i(4, 5))
	await tests.frames(4)
	saved("hit/at", "Vector2i(4, 5)")
	var data := FileAccess.get_file_as_string(MAIN).split("\n", false)
	tests.check(data.size() == 5, "only one leaf is stored %s" % [data])
	await reload_script(node)
	await native_key()
	EditorInterface.open_scene_from_path(CHILD)
	await tests.frames(6)
	var child := EditorInterface.get_edited_scene_root()
	await inspect(child)
	for key in ["hit/damage", "hit/at"]:
		var old = child.get(key)
		child.set(key, null)
		tests.check(child.get(key) == old, "clearing immediately restores the base " + key)
		property(key).emit_changed(key, 0 if key == "hit/damage" else Vector2i(1, 2))
		await tests.frames(4)
		saved(key, "0" if key == "hit/damage" else "Vector2i(1, 2)", CHILD)
		tests.check(await revert(property(key)) and child.get(key) == old, "inherit " + key)
		saved(key, "", CHILD)
	var copy := child.duplicate()
	tests.check(copy.get("hit/damage") == 21 and copy.get("hit/at") == Vector2i(8, 9), "a copy keeps what clearing brought back")
	copy.free()
	var alone := child.duplicate()
	alone.scene_file_path = "" # As making an instance local does (editor/docks/scene_tree_dock.cpp:1421-1443).
	var local := PackedScene.new()
	tests.check(local.pack(alone) == OK, "pack the instance made local")
	alone.free()
	alone = local.instantiate()
	tests.check(alone.get("hit/damage") == 21 and alone.get("hit/at") == Vector2i(8, 9), "and so does an instance made local")
	alone.free()
	child.set("hit/at", "x")
	tests.check(child.get("hit/at") == Vector2i(8, 9), "a value that does not fit changes nothing")
	child.set("hit/at", Vector2i(1, 2))
	saved("hit/at", "Vector2i(1, 2)", CHILD)
	var reopened = ResourceLoader.load(MAIN, "", ResourceLoader.CACHE_MODE_IGNORE).instantiate()
	tests.check(reopened.get("hit/at") == Vector2i(4, 5) and reopened.get("hit/damage") == 0, "the edited leaf reopens alone")
	reopened.free()
	await resources()
	var pending := Node.new()
	pending.set_script(load("res://incomplete.pet"))
	tests.check(await wait_for(func(): return pending.get("aim/at") == Vector2i(2, 3)), "field defaults before required fields arrive")
	stored(pending, {"required": null, "aim/count": 0, "aim/names": Array([], TYPE_STRING, "", null)}, "")
	for row in pending.get_property_list():
		if row.name == "required" or row.name.begins_with("aim/"):
			tests.check(not row.usage & PROPERTY_USAGE_STORAGE, row.name + " was never filled")
	pending.free()
	await several(child)
	await below_root()
	await inputs()


func resources() -> void:
	var item := load(ITEM)
	await inspect(item)
	tests.check(await wait_for(func(): return property("hit/damage") != null), "resource has leaves")
	tests.check(item.get("hit/damage") == 6, "resource field default")
	for key in ["hp", "title", "maybe"]:
		saved(key, "", ITEM, item)
		property(key).emit_changed(key, {"hp": 0, "title": "", "maybe": null}[key])
		await tests.frames(4)
		saved(key, {"hp": "0", "title": '""', "maybe": "null"}[key], ITEM, item)
		await shortcut(false)
		saved(key, "", ITEM, item)
		await shortcut(true)
		saved(key, {"hp": "0", "title": '""', "maybe": "null"}[key], ITEM, item)
		tests.check(await revert(property(key)), "revert resource " + key)
		saved(key, "", ITEM, item)
	item.set("hit/damage", 12)
	item.parts[0].set("hit/at", Vector2i(5, 6))
	item.parts[0].set("opt", null)
	saved("hit/damage", "12", ITEM, item)
	var copy := ResourceLoader.load(ITEM, "", ResourceLoader.CACHE_MODE_IGNORE)
	tests.check(copy.get("hit/damage") == 12 and copy.parts[0].get("hit/at") == Vector2i(5, 6) and copy.parts[0].opt == null, "resource and its array reload")


func replace(script: Script, text: String) -> void:
	script.source_code = text
	tests.check(ResourceSaver.save(script) == OK, "save " + script.resource_path)


func reload_script(node: Node) -> void:
	var script: Script = node.get_script().get_base_script()
	var text := script.source_code
	node.set("move_level", 19)
	replace(script, text.replace("move_level", "move_rank").replace("1.5", "2.5"))
	tests.check(await wait_for(func(): return property("move_rank") != null and property("move_level") == null), "edited base changes derived inspector")
	tests.check(node.get("move_speed") == 2.5 and node.get("hit/at") == Vector2i(4, 5), "base default changes and edited leaf stays")
	saved("move_level", "19")
	saved("move_rank", "")
	replace(script, text + "\nvar broken: int = (\n")
	tests.check(await wait_for(func(): return property("move_rank") == null), "broken base")
	saved("move_level", "19")
	saved("hit/at", "Vector2i(4, 5)")
	replace(script, text)
	tests.check(await wait_for(func(): return property("move_level") != null), "the base is repaired")
	tests.check(node.get("move_level") == 19 and node.get("move_speed") == 1.5, "stored and default values recover")
	node.set("move_level", null)
	saved("move_level", "")


func native_key() -> void:
	var button := Button.new()
	var script := load("res://button.pet")
	button.set_script(script)
	tests.check(await wait_for(func(): return not script.get_script_property_list().is_empty()), "button script is known")
	button.text = "native"
	var count := 0
	for row in button.get_property_list():
		if row.name == "text":
			count += 1
	var scene := PackedScene.new()
	var path := "user://button.tscn"
	tests.check(count == 1 and scene.pack(button) == OK and ResourceSaver.save(scene, path) == OK and 'text = "native"' in FileAccess.get_file_as_string(path), "Button keeps its own text")
	button.free()


func check_links(when: String, cache := ResourceLoader.CACHE_MODE_REUSE) -> Node:
	var obj: Node = ResourceLoader.load("res://links.tscn", "", cache).instantiate()
	var scene := PackedScene.new()
	var path := "user://links.tscn"
	tests.check(scene.pack(obj) == OK and ResourceSaver.save(scene, path) == OK, "save " + when)
	var text := FileAccess.get_file_as_string(path)
	var names := text.get_slice("node_paths=PackedStringArray(", 1).get_slice(")", 0)
	tests.check('"nodes"' in names and '"by_name"' in names and '"by_node"' in names and '"paths"' not in names, "node_paths " + when)
	tests.check('nodes = [NodePath("A")]' in text and '"a": NodePath("A")' in text and 'NodePath("A"): "a"' in text, "paths " + when)
	return obj


func check_deep(deep: Node, target: String) -> void:
	tests.check(deep.get("by_name") == {"a": deep.get_node("../A")} and deep.get("bag/by_name") == {"b": deep.get_node(target)}, "node references on a child of " + deep.get_parent().name)
	tests.check(deep.get("level") == 7 and deep.get("tag") == "base" and deep.get("rolled") == 9, "last accepted values on " + deep.get_parent().name)


func below_root() -> void:
	for path in [DERIVED, OUTER]:
		EditorInterface.open_scene_from_path(path)
		await tests.frames(8)
		var relative := "Deep" if path == DERIVED else "Links/Deep"
		var deep := EditorInterface.get_edited_scene_root().get_node(relative)
		var target := "B" if path == DERIVED else "../A"
		check_deep(deep, target)
		await inspect(deep)
		property("level").emit_changed("level", 3)
		await tests.frames(4)
		saved("level", "3", path)
		var text := FileAccess.get_file_as_string(path)
		tests.check("tag =" not in text and "rolled =" not in text and "\nby_name =" not in text and ("bag/by_name =" in text) == (path == OUTER), "only overrides saved in " + path)
		EditorInterface.reload_scene_from_path(path)
		await tests.frames(8)
		deep = EditorInterface.get_edited_scene_root().get_node(relative)
		tests.check(deep.get("level") == 3, "script default survives reopening " + path)
		deep.set("level", null)
		check_deep(deep, target)
		saved("level", "", path)
		if path == OUTER:
			await inspect(deep)
			EditorInterface.get_inspector().expand_revertable()
			await tests.frames(3)
			tests.check(await revert(property("bag/by_name")), "revert inherited node dictionary")
			check_deep(deep, "B")
			saved("bag/by_name", "", path)
			var root := EditorInterface.get_edited_scene_root()
			var added: Node = load(NESTED).instantiate(PackedScene.GEN_EDIT_STATE_INSTANCE)
			root.add_child(added)
			added.owner = root
			root.set_editable_instance(added, true)
			var fresh := added.get_node("Deep")
			fresh.set("level", 3)
			saved("level", "3", path)
			fresh.set("level", null)
			check_deep(fresh, "B")
			saved("level", "", path)
	EditorInterface.open_scene_from_path(NESTED)
	await tests.frames(8)
	var deep := EditorInterface.get_edited_scene_root().get_node("Deep")
	await inspect(deep)
	tests.check(await revert(property("rolled")), "revert stored 9")
	property("rolled").emit_changed("rolled", 5)
	await tests.frames(4)
	await shortcut(false)
	tests.check(deep.get("rolled") == 9, "one undo restores the value before the merged edits")
	saved("rolled", "9", NESTED)
	for path in [NESTED, DERIVED]:
		var reopened: Node = ResourceLoader.load(path, "", ResourceLoader.CACHE_MODE_IGNORE).instantiate()
		check_deep(reopened.get_node("Deep"), "B")
		reopened.free()


func several(root: Node) -> void:
	var selection := EditorInterface.get_selection()
	selection.clear()
	var nodes := []
	for i in 2:
		var n := Node.new()
		n.name = "Extra%d" % i
		n.set_script(root.get_script())
		root.add_child(n)
		n.owner = root
		selection.add_node(n)
		nodes.append(n)
	await tests.frames(15)
	var p := property("hp")
	tests.check(p != null and p.get_edited_object().is_class("MultiNodeEdit"), "two selected nodes")
	if p:
		p.emit_changed("hp", 0)
		await tests.frames(4)
		for step in ["fill", "undo", "redo"]:
			if step != "fill":
				await shortcut(step == "redo")
			EditorInterface.save_scene()
			var count := FileAccess.get_file_as_string(CHILD).count("hp = 0")
			tests.check(count == (0 if step == "undo" else 2), "two nodes %s stores %d rows" % [step, count])
	selection.clear()
	for n in nodes:
		n.free()
	EditorInterface.save_scene()


func inputs() -> void:
	var links: Script = load("res://links.pet")
	tests.check(await wait_for(func(): return not links.get_script_property_list().is_empty()), "links checked")
	var source := links.source_code
	replace(links, source + "\nvar bad = (\n")
	tests.check(await wait_for(func(): return links.get_script_property_list().is_empty()), "links has a syntax error")
	check_links("with errors").free()
	replace(links, source)
	var waiting := Node.new()
	waiting.set_script(load("res://waits.pet"))
	EditorInterface.open_scene_from_path("res://titled.tscn")
	await tests.frames(8)
	var root := EditorInterface.get_edited_scene_root()
	await inspect(root)
	var before := PetExecTest.check_project()
	tests.check("waits.pet" in before and "titled.pet" in before, "both missing dependencies are reported")
	tests.check("links.tscn" not in before, "serialized dictionary labels come from the export")
	var title := Node.new()
	title.name = "Title"
	root.add_child(title)
	title.owner = root
	EditorInterface.save_scene()
	tests.check(await wait_for(func(): return property("hp") != null), "saving the scene supplies Title")
	DirAccess.copy_absolute("res://box.tscn", "res://arrived.tscn")
	var system := EditorInterface.get_resource_filesystem()
	system.scan()
	tests.check(await wait_for(func(): return waiting.get("part") is PackedScene), "a new scene supplies preload")
	waiting.free()
	var script: Script = root.get_script()
	root.set("hp", 8)
	DirAccess.rename_absolute("res://titled.pet", "res://moved.pet")
	script.resource_path = "res://moved.pet"
	system.update_file("res://titled.pet")
	system.update_file("res://moved.pet")
	system.scan()
	tests.check(await wait_for(func():
		var rows := script.get_script_property_list()
		return not rows.is_empty() and rows[0].name == "moved.pet" and property("hp") != null
	), "moved resource still shows its members")
	saved("hp", "8", "res://titled.tscn")
