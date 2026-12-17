@tool
extends EditorPlugin

# Editor-side checks, run with:
#   godot --headless -e --path . -- --editor-checks
# or one of them alone, as --editor-checks=_check_scene. In the editor,
# scripts without @tool get placeholder instances, which show and store the
# exported properties.

const ErrorLog := preload("res://error_log.gd")

var failures := 0
var current := "" # The check that runs.
# Godot tells which scenes and scripts have unsaved changes from 4.7
# (BACKLOG.md), and binds what the checks of refactorings and quick fixes
# close and save tabs with. Before, those checks are left out.
var godot_4_7: bool = Engine.get_version_info().minor >= 7
var errors := ErrorLog.new()


func _enter_tree() -> void:
	for arg in OS.get_cmdline_user_args():
		if arg == "--editor-checks" or arg.begins_with("--editor-checks="):
			_run.call_deferred(arg.trim_prefix("--editor-checks").trim_prefix("="))


func _check(condition: bool, what: String) -> void:
	if condition:
		print("editor check: ok: ", what)
	else:
		failures += 1
		printerr("editor check: FAILED in %s: %s" % [current, what])


# The errors reported since the last call are exactly `expected`.
func _check_errors(expected: Array[String], what: String) -> void:
	var mismatch := errors.compare(expected, "editor check")
	_check(mismatch.is_empty(), what if mismatch.is_empty() else "%s: %s" % [what, mismatch])


# Runs every check, or the one named `only`.
func _run(only: String) -> void:
	while EditorInterface.get_resource_filesystem().is_scanning():
		await get_tree().process_frame
	OS.add_logger(errors)

	var checks: Array[Callable] = [_check_scene, _check_tool, _check_static_first_use, _check_new_script, _check_reread_file, _check_header, _check_global_bases, _check_placeholder_fallback, _check_constant_defaults, _check_declared_preloads, _check_other_defaults, _check_struct_exports, _check_stored_exports, _check_scene_exports, _check_named_members, _check_inheritance_recovery, _check_instanced_scene_change, _check_instanced_unique, _check_shared_load, _check_scene_marks, _check_lookup, _check_completion]
	checks.append(_check_highlighting)
	checks.append_array([_check_members_overview, _check_documentation, _check_script_dialog, _check_autoload_by_uid, _check_rename_reloads, _check_rename_undo_moved])
	if godot_4_7:
		checks.append_array([_check_tool_save, _check_static_save, _check_tool_reloads, _check_signal_callback, _check_rename, _check_rename_tab_history, _check_rename_open_scenes, _check_rename_transaction, _check_rename_loaded, _check_rename_unsaveable, _check_rename_hidden_apply, _check_rename_unseen, _check_embedded_scene, _check_quick_fixes, _check_unsaved_texts, _check_stale_reference, _check_shown_again, _check_node_moves, _check_unsaved_export])
		# Headless Godot through 4.6 take F2 in a GDScript tab elsewhere, also when
		# the plugin leaves it, and no script editor of theirs renames on F2.
		checks.append(_check_other_scripts_keys)
		# Godot 4.8 binds Alt+Enter, the quick fix's key, to ui_toggle_fullscreen.
		if InputMap.has_action("ui_toggle_fullscreen"):
			checks.append(_check_quick_fix_fullscreen)
	elif only.is_empty():
		print("editor check: the refactorings and quick fixes are left out, as they need Godot 4.7")
	if not only.is_empty():
		checks = checks.filter(func(check: Callable) -> bool: return check.get_method() == only)
		if checks.is_empty():
			_check(false, "there is a check named %s for this version of Godot" % only)

	for check in checks:
		current = check.get_method()
		# Each starts as it would alone. The script editor takes the focus, and
		# lays out its text, only while its screen shows.
		EditorInterface.set_main_screen_editor("Script")
		await check.call()
	print("editor check: %d failure(s)" % failures)
	get_tree().quit(1 if failures > 0 else 0)


func _check_scene() -> void:
	var scene: PackedScene = load("res://main.tscn")
	var root := scene.instantiate(PackedScene.GEN_EDIT_STATE_INSTANCE)
	_check(root.get_script() != null, "the scene's node keeps its .pet script")
	_check(root.get("message") == "from the scene", "the placeholder holds the value saved in the scene")
	var names := root.get_property_list().map(func(p): return p.name)
	_check("message" in names, "the inspector sees the property")

	root.set("message", "edited")
	var text := _pack_to_text(root)
	_check(text.contains("script = ExtResource("), "the saved scene references the script")
	_check(text.contains("message = \"edited\""), "an edited value is saved")

	root.set("message", "hello")
	text = _pack_to_text(root)
	_check(not text.contains("message ="), "a default value is not saved")
	root.free()


# Spec §12.6: a node whose script has @tool runs in the editor, with the code
# of its base, which has none; a node whose script has none, also a subclass
# of the tool class, gets a placeholder. Tool code reads and writes a
# placeholder's @export members, and calling its methods is a program error,
# logged once. new() and static variables work as in the game. Saving a change
# of function bodies keeps the instance; a change of members turns it into a
# placeholder that keeps the stored values.
func _check_tool() -> void:
	var base_path := "res://editor_tool_base.pet"
	var tool_path := "res://editor_tool_node.pet"
	var child_path := "res://editor_tool_child.pet"
	var scene_path := "res://editor_tool_scene.tscn"
	_write(base_path, "extends Node\n\npub static var made := str(42).to_int()\n@export pub var label := \"base\"\n@export pub var count := 3\n@export pub var pos := Vector2(1, 2)\n@export pub var list := PackedInt32Array([1, 2])\npub var trace := \"\"\n\nfunc _ready() -> void:\n\ttrace += \"base_ready;\"\n\npub func bump() -> int:\n\tmade += 1\n\treturn made\n\npub static func doubled(x: int) -> int:\n\treturn x * 2\n")
	var tool_text := "@tool\nextends \"editor_tool_base.pet\"\n\nconst Base = preload(\"editor_tool_base.pet\")\n\npub var frames := 0\n@export pub var size: int = 1:\n\tset(value):\n\t\tsize = value\n\t\ttrace += \"size=\" + str(value) + \";\"\n@export_tool_button(\"Grow\") pub var grow := enlarge\n\nfunc _ready() -> void:\n\tsuper._ready()\n\ttrace += \"tool_ready;\"\n\nfunc _process(_delta: float) -> void:\n\tframes += 1\n\npub func enlarge() -> void:\n\tsize += 1\n\npub func read_label(other: Base) -> String:\n\treturn other.label\n\npub func write_label(other: Base, text: String) -> void:\n\tother.label = text\n\npub func change(other: Base) -> int:\n\tother.count += 1\n\tother.pos.x = 5.0\n\tother.label += \"!\"\n\tother.list[0] = 4\n\tother.list.append(9)\n\tvar total := other.list[1] + int(other.pos.y)\n\tfor each in other.list:\n\t\ttotal += each\n\treturn total\n\npub func poke(other: Base) -> int:\n\treturn other.bump()\n\npub func made_here() -> int:\n\tvar fresh := Base.new()\n\tvar count := fresh.bump()\n\tfresh.free()\n\treturn count + Base.doubled(100)\n"
	_write(tool_path, tool_text)
	_write(child_path, "extends \"editor_tool_node.pet\"\n")
	_write(scene_path, '[gd_scene format=3]\n\n[ext_resource type="Script" path="%s" id="1"]\n[ext_resource type="Script" path="%s" id="2"]\n[ext_resource type="Script" path="%s" id="3"]\n\n[node name="Root" type="Node"]\nscript = ExtResource("1")\nsize = 5\n\n[node name="Plain" type="Node" parent="."]\nscript = ExtResource("2")\nlabel = "from the scene"\n\n[node name="Child" type="Node" parent="."]\nscript = ExtResource("3")\n' % [tool_path, base_path, child_path])
	var root := (load(scene_path) as PackedScene).instantiate(PackedScene.GEN_EDIT_STATE_INSTANCE)
	add_child(root)
	await get_tree().process_frame
	await get_tree().process_frame
	var plain := root.get_node("Plain")
	var child := root.get_node("Child")
	_check(root.get("trace") == "size=5;base_ready;tool_ready;", "a tool node runs its setter and _ready() in the editor, and the code of a base without @tool: %s" % root.get("trace"))
	_check(root.get("frames") > 0, "a tool node's _process() runs in the editor")
	_check(child.get("trace") == "" and child.get("frames") == 0 and child.get("size") == 1, "a subclass without @tool gets a placeholder")
	_check(root.call("read_label", plain) == "from the scene", "tool code reads a placeholder's @export member as the scene set it")
	root.call("write_label", plain, "written")
	_check(plain.get("label") == "written", "tool code writes a placeholder's @export member")
	var total: int = root.call("change", plain)
	_check(total == 19 and plain.get("count") == 4 and plain.get("pos") == Vector2(5, 2) and plain.get("label") == "written!" and plain.get("list") == PackedInt32Array([4, 2, 9]), "tool code reads and changes a placeholder's @export members in place, as reading, changing and writing back: %s %s %s %s %s" % [total, plain.get("count"), plain.get("pos"), plain.get("label"), plain.get("list")])
	_check_errors([], "a placeholder's @export members are read and written without errors")
	root.call("poke", plain)
	root.call("poke", plain)
	_check_errors(["editor_tool_node.pet:41: bump() cannot be used: res://editor_tool_base.pet has no @tool, so it does not run in the editor.\n    at res://editor_tool_node.pet:41 in poke()"], "calling a placeholder's method is a program error that names its script and @tool, with the call stack, logged once")
	_check(root.call("made_here") == 243 and root.call("bump") == 44 and load(base_path).get("made") == 44, "new(), static functions and static variables work in the editor without @tool, the variables initialized when first used")

	var grow: Dictionary = root.get_property_list().filter(func(p): return p.name == "grow")[0]
	_check(grow.hint == PROPERTY_HINT_TOOL_BUTTON and grow.hint_string == "Grow" and grow.usage & PROPERTY_USAGE_EDITOR and not grow.usage & PROPERTY_USAGE_STORAGE, "a tool button is shown and not stored: %s" % grow)
	EditorInterface.inspect_object(root)
	await get_tree().process_frame
	var buttons := EditorInterface.get_inspector().find_children("*", "Button", true, false).filter(func(b): return b.text == "Grow")
	_check(buttons.size() == 1, "the inspector shows the tool button")
	if buttons.size() == 1:
		buttons[0].pressed.emit()
	_check(root.get("size") == 6, "pressing the tool button calls the member's value")
	EditorInterface.get_inspector().edit(null)

	var script: Script = root.get_script()
	script.source_code = tool_text.replace("size += 1", "size += 10")
	ResourceSaver.save(script, tool_path)
	root.call("enlarge")
	_check(root.get("size") == 16 and root.get("trace").begins_with("size=5;base_ready;tool_ready;"), "saving a change of function bodies runs the new code and keeps the state")
	script.source_code = tool_text.replace("pub var frames := 0\n", "pub var frames := 0\npub var extra := 1\n")
	ResourceSaver.save(script, tool_path)
	var frames: int = root.get("frames")
	await get_tree().process_frame
	await get_tree().process_frame
	_check(root.get("frames") == frames and root.get("size") == 16 and root.get("extra") == 1, "saving a change of members turns the instance into a placeholder that keeps its stored values")
	_check_errors([], "the change reports no errors")
	root.free()
	for path in [base_path, tool_path, child_path]:
		for file in [path, path + ".uid", path.replace("res://", "res://.godot/petrichor/").replace(".pet", ".petc")]:
			DirAccess.remove_absolute(file)
	DirAccess.remove_absolute(scene_path)


# Spec §12.6: in the editor a class's static initialization runs when the class
# is first used, also without @tool: by a static function's call through its
# name, inherited too, by new() from this language or GDScript, by a static
# variable's read through its name, inherited too, or by the engine making an
# instance of it for a node, but not a placeholder. Its file's classes
# initialize as the file's load runs them in the game: a base's file first,
# then the class, then its inner classes each in its turn, also when an inner
# class is used first or a class before it makes or calls one. Each runs once.
func _check_static_first_use() -> void:
	var prefix := "res://editor_first_use_"
	var logged := "const Log = preload(\"editor_first_use_log.pet\")\n\n"
	var scripts := {
		"log": "pub static var entries: Array[String] = []\n",
		"plain": logged + "static func _static_init() -> void:\n\tLog.entries.append(\"plain\")\n\n\npub static func ping() -> int:\n\treturn 1\n",
		"called": logged + "pub static var count := 1\n\n\nstatic func _static_init() -> void:\n\tLog.entries.append(\"called\")\n\n\npub static func ping() -> int:\n\treturn 2\n",
		"made": logged + "static func _static_init() -> void:\n\tLog.entries.append(\"made\")\n",
		"made_gd": logged + "static func _static_init() -> void:\n\tLog.entries.append(\"made by GDScript\")\n",
		"base": logged + "pub static var shared := 3\n\n\nstatic func _static_init() -> void:\n\tLog.entries.append(\"base\")\n\n\nclass BaseInner:\n\tstatic func _static_init() -> void:\n\t\tLog.entries.append(\"base inner\")\n",
		"sub": "extends \"editor_first_use_base.pet\"\n\nconst SubLog = preload(\"editor_first_use_log.pet\")\n\n\nstatic func _static_init() -> void:\n\tSubLog.entries.append(\"sub\")\n",
		"base2": logged + "static func _static_init() -> void:\n\tLog.entries.append(\"base2\")\n\n\npub static func ping() -> int:\n\treturn 4\n",
		"sub2": "extends \"editor_first_use_base2.pet\"\n\nconst SubLog = preload(\"editor_first_use_log.pet\")\n\n\nstatic func _static_init() -> void:\n\tSubLog.entries.append(\"sub2\")\n",
		"outer": logged + "pub static var x := 5\n\n\nstatic func _static_init() -> void:\n\tLog.entries.append(\"outer\")\n\n\nclass First:\n\tstatic func _static_init() -> void:\n\t\tLog.entries.append(\"first\")\n\n\nclass Second:\n\tstatic func _static_init() -> void:\n\t\tLog.entries.append(\"second\")\n",
		"nest": logged + "static func _static_init() -> void:\n\tLog.entries.append(\"nest\")\n\n\npub class Inner:\n\tstatic func _static_init() -> void:\n\t\tLog.entries.append(\"nest inner\")\n\n\n\tpub static func ping() -> int:\n\t\treturn 6\n",
		"turns": logged + "static func _static_init() -> void:\n\tLog.entries.append(\"turns\")\n\tInner.new()\n\tInner.ping()\n\tLog.entries.append(\"turns done\")\n\n\npub static func go() -> void:\n\tpass\n\n\nclass Inner:\n\tstatic func _static_init() -> void:\n\t\tLog.entries.append(\"inner\")\n\t\tLater.ping()\n\t\tLog.entries.append(\"inner done\")\n\n\n\tpub static func ping() -> void:\n\t\tpass\n\n\nclass Later:\n\tstatic func _static_init() -> void:\n\t\tLog.entries.append(\"later\")\n\n\n\tpub static func ping() -> void:\n\t\tpass\n",
		"tool": "@tool\nextends Node\n\n" + logged + "static func _static_init() -> void:\n\tLog.entries.append(\"tool\")\n",
		"placeholder": "extends Node\n\n" + logged + "static func _static_init() -> void:\n\tLog.entries.append(\"placeholder\")\n",
		"driver": "const Plain = preload(\"editor_first_use_plain.pet\")\nconst Called = preload(\"editor_first_use_called.pet\")\nconst Made = preload(\"editor_first_use_made.pet\")\nconst Sub = preload(\"editor_first_use_sub.pet\")\nconst Sub2 = preload(\"editor_first_use_sub2.pet\")\nconst Outer = preload(\"editor_first_use_outer.pet\")\nconst Nest = preload(\"editor_first_use_nest.pet\")\nconst Turns = preload(\"editor_first_use_turns.pet\")\n\n\npub func plain() -> int:\n\treturn Plain.ping()\n\n\npub func called() -> int:\n\treturn Called.ping()\n\n\npub func made() -> RefCounted:\n\treturn Made.new()\n\n\npub func through_sub() -> int:\n\treturn Sub.shared\n\n\npub func through_sub2() -> int:\n\treturn Sub2.ping()\n\n\npub func outer() -> int:\n\treturn Outer.x\n\n\npub func nested() -> int:\n\treturn Nest.Inner.ping()\n\n\npub func turns() -> void:\n\tTurns.go()\n",
	}
	for name in scripts:
		_write(prefix + name + ".pet", scripts[name])
	var scene_path := prefix + "scene.tscn"
	_write(scene_path, '[gd_scene format=3]\n\n[ext_resource type="Script" path="%stool.pet" id="1"]\n[ext_resource type="Script" path="%splaceholder.pet" id="2"]\n\n[node name="Root" type="Node"]\nscript = ExtResource("1")\n\n[node name="Plain" type="Node" parent="."]\nscript = ExtResource("2")\n' % [prefix, prefix])
	var log_script: Script = load(prefix + "log.pet")
	var driver: RefCounted = load(prefix + "driver.pet").new()
	# What was logged since `before` entries.
	var since := func(before: int) -> Array:
		return log_script.get("entries").slice(before)
	# What the driver's method logs.
	var logs := func(method: String) -> Array:
		var before: int = log_script.get("entries").size()
		driver.call(method)
		return since.call(before)

	var plain: Array = logs.call("plain")
	_check(plain == ["plain"], "a static function's call runs the static initialization of a class without static variables: %s" % [plain])
	var called: Array = logs.call("called")
	_check(called == ["called"], "a static function's call runs it, though the function uses no static variable: %s" % [called])
	var made: Array = logs.call("made")
	var mark: int = log_script.get("entries").size()
	load(prefix + "made_gd.pet").new()
	var made_gd: Array = since.call(mark)
	_check(made == ["made"] and made_gd == ["made by GDScript"], "new() runs it, from this language and from GDScript: %s %s" % [made, made_gd])
	var through_sub: Array = logs.call("through_sub")
	_check(through_sub == ["base", "base inner", "sub"], "a static variable's read through a subclass's name runs the subclass's, after its base's file's: %s" % [through_sub])
	var through_sub2: Array = logs.call("through_sub2")
	_check(through_sub2 == ["base2", "sub2"], "a static function's call through a subclass's name runs the subclass's, after its base's: %s" % [through_sub2])
	var outer: Array = logs.call("outer")
	_check(outer == ["outer", "first", "second"], "a class's inner classes initialize after it, in order: %s" % [outer])
	var nested: Array = logs.call("nested")
	_check(nested == ["nest", "nest inner"], "using an inner class first initializes the class around it first: %s" % [nested])
	var turns: Array = logs.call("turns")
	_check(turns == ["turns", "turns done", "inner", "inner done", "later"], "an inner class waits its turn, though a class of its file before it makes or calls it first, as in the game: %s" % [turns])
	mark = log_script.get("entries").size()
	var root := (load(scene_path) as PackedScene).instantiate(PackedScene.GEN_EDIT_STATE_INSTANCE)
	var engine_made: Array = since.call(mark)
	_check(engine_made == ["tool"], "the engine making a tool script's instance for a node runs it, and a placeholder does not: %s" % [engine_made])
	root.free()
	mark = log_script.get("entries").size()
	for method in ["plain", "called", "made", "through_sub", "through_sub2", "outer", "nested", "turns"]:
		driver.call(method)
	load(prefix + "made_gd.pet").new()
	var again: Array = since.call(mark)
	_check(again.is_empty(), "each runs once: %s" % [again])
	_check_errors([], "the static initializations report no errors")
	driver = null
	for name in scripts:
		for file in [prefix + name + ".pet", prefix + name + ".pet.uid", (prefix + name + ".petc").replace("res://", "res://.godot/petrichor/")]:
			DirAccess.remove_absolute(file)
	DirAccess.remove_absolute(scene_path)


# Spec §12.6, through the script editor's save: two open scenes run one tool
# script. A change of function bodies runs the new code in both, with their
# state; a change of members turns both into placeholders, whose @export
# members tool code reads and writes. Reopening one scene runs the new
# version there, and a later change of bodies leaves the other a placeholder.
# A scene not opened is not written. Each save is followed by a reload of the
# script, as the language's reload of a tool script makes one. Godot binds
# save_all_scripts() from 4.7.
func _check_tool_save() -> void:
	var tool_path := "res://editor_save_tool.pet"
	var caller_path := "res://editor_save_caller.pet"
	var scenes := ["res://editor_save_a.tscn", "res://editor_save_b.tscn", "res://editor_save_other.tscn"]
	_write(tool_path, "@tool\nextends Node\n\n@export pub var size: int = 1\npub var calls := 0\n\npub func step() -> int:\n\tcalls += 1\n\treturn size + 1\n")
	_write(caller_path, "extends Node\n\nconst Tool = preload(\"editor_save_tool.pet\")\n\npub func poke(other: Tool) -> int:\n\treturn other.step()\n\npub func read(other: Tool) -> int:\n\treturn other.size\n\npub func write(other: Tool, value: int) -> void:\n\tother.size = value\n")
	for i in scenes.size():
		_write(scenes[i], '[gd_scene format=3]\n\n[ext_resource type="Script" path="%s" id="1"]\n\n[node name="Root" type="Node"]\nscript = ExtResource("1")\nsize = %d\n' % [tool_path, [7, 9, 3][i]])
	var other_bytes := FileAccess.get_file_as_bytes(scenes[2])
	EditorInterface.open_scene_from_path(scenes[0])
	var a := EditorInterface.get_edited_scene_root()
	EditorInterface.open_scene_from_path(scenes[1])
	var b := EditorInterface.get_edited_scene_root()
	var first := [a.call("step"), b.call("step")]
	_check(first == [8, 10], "two open scenes run the tool script: %s, %s %s" % [first, a.scene_file_path, b.scene_file_path])
	var script: Script = load(tool_path)
	EditorInterface.edit_script(script)
	var code: CodeEdit = EditorInterface.get_script_editor().get_current_editor().get_base_editor()

	code.set_line(Array(code.text.split("\n")).find("\treturn size + 1"), "\treturn size + 100")
	_check(_save_tab(tool_path, code) and script.reload(true) == OK, "the tab's text is saved")
	_check(a.call("step") == 107 and b.call("step") == 109 and a.get("calls") == 2 and b.get("calls") == 2, "a saved change of function bodies runs the new code in both scenes, with their state and exports")

	code.insert_text("pub var extra := 1\n", Array(code.text.split("\n")).find("pub var calls := 0") + 1, 0)
	_check(_save_tab(tool_path, code) and script.reload(true) == OK, "the tab's text with a new member is saved")
	var caller: Node = load(caller_path).new()
	_check(caller.read(a) == 7 and caller.read(b) == 9 and a.get("extra") == 1, "a saved change of members turns both into placeholders that keep their exports")
	caller.write(a, 8)
	_check(a.get("size") == 8, "tool code writes a retired instance's @export member")
	_check(caller.poke(a) == 0 and caller.poke(b) == 0, "calling a retired instance's method gives nothing")
	var retired := "step() cannot be used: res://editor_save_tool.pet changed more than function bodies since this object ran it; reopen its scene to run the new version.\n    at res://editor_save_caller.pet:6 in poke()"
	_check_errors(["editor_save_caller.pet:6: " + retired], "and is a program error that names the script, logged once for its place")

	EditorInterface.open_scene_from_path(scenes[0])
	EditorInterface.reload_scene_from_path(scenes[0])
	a = EditorInterface.get_edited_scene_root()
	_check(a.call("step") == 107 and a.get("extra") == 1 and caller.poke(b) == 0, "a reopened scene runs the new version, and the other stays a placeholder")
	code.set_line(Array(code.text.split("\n")).find("\treturn size + 100"), "\treturn size + 1000")
	_check(_save_tab(tool_path, code) and script.reload(true) == OK, "the tab's text is saved again")
	_check(a.call("step") == 1007 and caller.poke(b) == 0 and b.get("size") == 9, "a later change of bodies runs in the reopened scene, and leaves the other a placeholder")
	_check_errors([], "the error is not logged again until the script that holds its place reloads")
	_check(FileAccess.get_file_as_bytes(scenes[2]) == other_bytes, "a scene that was not opened is not written")

	var inner_path := "res://editor_save_inner.pet"
	_write(inner_path, "@tool\nextends Node\n\npub class InnerBase:\n\textends RefCounted\n\tpub var v := 10\n\npub class InnerChild:\n\textends InnerBase\n\tpub func read() -> int:\n\t\treturn v + 1\n")
	var inner_script: Script = load(inner_path)
	EditorInterface.edit_script(inner_script)
	var inner_code: CodeEdit = EditorInterface.get_script_editor().get_current_editor().get_base_editor()
	var child = inner_script.get("InnerChild").new()
	_check(child.call("read") == 11, "an inner class runs with its in-file base initializer")
	inner_code.set_line(Array(inner_code.text.split("\n")).find("\t\treturn v + 1"), "\t\treturn v + 2")
	_check(_save_tab(inner_path, inner_code) and inner_script.reload(true) == OK and child.call("read") == 12, "a body-only change reloads an inner class extending an in-file base")
	inner_code.set_line(Array(inner_code.text.split("\n")).find("\tpub var v := 10"), "\tpub var v := 20")
	_check(_save_tab(inner_path, inner_code) and inner_script.reload(true) == OK, "an in-file base initializer change saves")
	var fresh_child = inner_script.get("InnerChild").new()
	_check(child.get("v") == 20 and fresh_child.call("read") == 22, "changing an in-file base initializer retires live derived inner instances: %s %s" % [child.get("v"), fresh_child.call("read")])

	caller.free()
	EditorInterface.close_scene()
	EditorInterface.open_scene_from_path(scenes[1])
	EditorInterface.close_scene()
	for path in [tool_path, caller_path, inner_path]:
		for file in [path, path + ".uid", path.replace("res://", "res://.godot/petrichor/").replace(".pet", ".petc")]:
			DirAccess.remove_absolute(file)
	for scene in scenes:
		DirAccess.remove_absolute(scene)


# Spec §12.6 under 40 saves of one tool script through the script editor, in
# turn adding a member, changing function bodies, removing the member, changing
# a static variable's initializer and changing _static_init(). Each round makes
# an instance of the version it runs, and takes method values, lambdas and a
# suspended coroutine from the instances that run, and a static method value
# and a lambda without self from the class. After a change of members every
# instance becomes a placeholder that keeps its @export member, the method
# values and lambdas made before are a program error and the coroutine never
# resumes; after a change of bodies the instances run the new code with their
# state, method values the new code, lambdas and the coroutine the code that
# made them. The static
# variables start again after a change of members, initializers or
# _static_init(), and keep their values after one of bodies alone, as a
# constant keeps its container. Godot binds save_all_scripts() from 4.7.
func _check_tool_reloads() -> void:
	var tool_path := "res://editor_reload_tool.pet"
	var caller_path := "res://editor_reload_caller.pet"
	var begun := Time.get_ticks_msec()
	_write(tool_path, _reload_text(0, false, 0, 0))
	_write(caller_path, "extends RefCounted\n\nconst Tool = preload(\"editor_reload_tool.pet\")\n\npub func poke(other: Tool) -> int:\n\treturn other.step()\n\npub func invoke(f: Callable) -> Variant:\n\treturn f.call()\n\npub func same() -> bool:\n\treturn Tool.same()\n\npub func made() -> Array:\n\treturn [Tool.static_value(), Tool.plain_lambda()]\n")
	var script: Script = load(tool_path)
	EditorInterface.edit_script(script)
	var code: CodeEdit = EditorInterface.get_script_editor().get_current_editor().get_base_editor()
	var caller: RefCounted = load(caller_path).new()
	var hub := Node.new()
	add_child(hub)
	var running: Array = [] # Instances of the version that runs.
	var retired: Array = []
	var made: Array = [] # [callable, owner, 0 a method value, 1 a lambda, 2 a static method value, 3 a lambda without self]
	var log := []
	var version := 0
	var member := false
	var init := 0
	var setup := 0
	var steps := 0 # Calls of step() since the static variables started.
	for round_index in 40:
		var fresh = script.new()
		fresh.set("size", round_index + 1)
		fresh.set_meta("size", round_index + 1)
		running.append(fresh)
		_check(fresh.call("step") == (round_index + 1) * 1000 + version, "round %d: a new instance runs the latest version" % round_index)
		steps += 1
		made.clear()
		for node in running:
			made.append([node.call("method"), node, 0])
			made.append([node.call("lambda"), node, 1])
		var without_self: Array = caller.made()
		made.append([without_self[0], null, 2])
		made.append([without_self[1], null, 3])
		var states := running.map(func(node) -> int: return node.get("state"))
		fresh.call("wait", hub, log)
		var kind := round_index % 5
		var structural := kind == 0 or kind == 2
		var before := version
		version += 1
		member = member != structural
		init += 10 if kind == 3 else 0
		setup += 1 if kind == 4 else 0
		code.text = _reload_text(version, member, init, setup)
		_check(_save_tab(tool_path, code) and script.reload(true) == OK, "round %d: the tab's text is saved" % round_index)
		if kind != 1:
			steps = 0
		var ok := true
		if structural:
			retired.append_array(running)
			running.clear()
			for entry in made:
				ok = ok and caller.invoke(entry[0]) == null
		else:
			for i in running.size():
				ok = ok and caller.poke(running[i]) == running[i].get("size") * 1000 + version and running[i].get("state") == states[i] + 1
			for entry in made:
				var expected: int = [entry[1].get("size") * 1000 + version if entry[1] else 0, entry[1].get("state") + before if entry[1] else 0, 500 + version, 700 + before][entry[2]]
				ok = ok and caller.invoke(entry[0]) == expected
			steps += running.size() * 2
		for node in retired:
			ok = ok and caller.poke(node) == 0 and node.get("size") == node.get_meta("size")
		_check(ok, "round %d: %s" % [round_index, "every instance is a placeholder that keeps its @export member, and calling its methods, the method values and the lambdas made before fails" if structural else "the running instances run the new code with their state, method values the new code and lambdas the old, and the placeholders stay"])
		if round_index == 0:
			var why := "res://editor_reload_tool.pet changed more than function bodies since this object ran it; reopen its scene to run the new version."
			var since := "The function value cannot be called: res://editor_reload_tool.pet changed more than function bodies since it was made.\n    at res://editor_reload_caller.pet:9 in invoke()"
			_check_errors(["editor_reload_caller.pet:9: The function value cannot be called: %s\n    at res://editor_reload_caller.pet:9 in invoke()" % why, "editor_reload_caller.pet:9: " + since, "editor_reload_caller.pet:6: step() cannot be used: %s\n    at res://editor_reload_caller.pet:6 in poke()" % why], "a placeholder's methods, and the method values and lambdas made before, also without self, are program errors, each logged once for its place")
		var logged := log.size()
		hub.add_child(Node.new())
		_check(log.size() == logged + (0 if structural else 1) and (structural or log.back() == (round_index + 1) * 1000 + before), "round %d: a suspended coroutine %s" % [round_index, "never resumes on a placeholder" if structural else "resumes with the code that started it"])
		# Adding or removing an instance member restarts them too, though they
		# did not change (spec §12.6).
		var statics := [script.get("count"), script.get("started"), caller.same()]
		_check(statics == [init + steps, setup, true], "round %d: the static variables %s, and a constant keeps its container: %s" % [round_index, "keep their values" if kind == 1 else "start again", statics])
		for child in hub.get_children():
			child.free()
	_check_errors([], "the rounds report nothing else")
	print("editor check: 40 saves in %d ms" % (Time.get_ticks_msec() - begun))
	for node in retired + running:
		node.free()
	hub.free()
	for path in [tool_path, caller_path]:
		for file in [path, path + ".uid", path.replace("res://", "res://.godot/petrichor/").replace(".pet", ".petc")]:
			DirAccess.remove_absolute(file)


func _check_static_save() -> void:
	var path := "res://editor_static_save.pet"
	var caller_path := "res://editor_static_caller.pet"
	var text := "pub static var count := 1\n\npub static func stamp() -> int:\n\treturn 1\n"
	_write(path, text)
	_write(caller_path, 'const Target = preload("editor_static_save.pet")\n\npub func keep() -> Callable:\n\tTarget.count = 9\n\treturn Target.stamp\n')
	var script: Script = load(path)
	var caller: RefCounted = load(caller_path).new()
	var stamp: Callable = caller.keep()
	_check(script.get("count") == 9 and stamp.call() == 1, "another class changed the static and kept the original method")
	EditorInterface.edit_script(script)
	var code: CodeEdit = EditorInterface.get_script_editor().get_current_editor().get_base_editor()
	code.text = text.replace("return 1", "return 2")
	_listed_errors(code)
	_check(script.source_code == code.text and FileAccess.get_file_as_string(path) == text, "the editor validated the unsaved body")
	_check(_save_tab(path, code), "the editor saved the new body")
	_check(script.get("count") == 9, "a declaration refresh and body-only save preserve the static without an instance")
	_check(stamp.is_valid() and stamp.call() == 2, "the existing static method value runs the saved body")
	EditorInterface.get_script_editor().close_file(path)
	for file in [path, caller_path]:
		DirAccess.remove_absolute(file)
		DirAccess.remove_absolute(file + ".uid")


func _reload_text(version: int, member: bool, init: int, setup: int) -> String:
	var text := "@tool\nextends Node\n\nconst L := [1]\npub static var count := %d\npub static var started := 0\nstatic var kept: Array = L\n\nstatic func _static_init() -> void:\n\tstarted = %d\n\npub static func same() -> bool:\n\treturn is_same(kept, L)\n\npub static func helper() -> int:\n\treturn 500 + %d\n\npub static func static_value() -> Callable:\n\treturn helper\n\npub static func plain_lambda() -> Callable:\n\treturn func() -> int: return 700 + %d\n\n@export pub var size: int = 1\npub var state := 0\n" % [init, setup, version, version]
	if member:
		text += "var extra := 0\n"
	return text + "\npub func step() -> int:\n\tstate += 1\n\tcount += 1\n\treturn size * 1000 + %d\n\npub func method() -> Callable:\n\treturn step\n\npub func lambda() -> Callable:\n\treturn func() -> int: return state + %d\n\npub async func wait(hub: Node, log: Array) -> void:\n\tawait hub.child_entered_tree\n\tlog.append(size * 1000 + %d)\n" % [version, version, version]


# Saves the tab's script as the editor does, and whether the file then holds
# its text.
func _save_tab(path: String, code: CodeEdit) -> bool:
	EditorInterface.get_script_editor().save_all_scripts()
	return FileAccess.get_file_as_string(path) == code.text


func _pack_to_text(root: Node) -> String:
	var packed := PackedScene.new()
	packed.pack(root)
	var path := "user://editor_check.tscn"
	ResourceSaver.save(packed, path)
	return FileAccess.get_file_as_string(path)


func _check_new_script() -> void:
	var script: Script = ClassDB.instantiate("PetScript")
	script.source_code = "extends Node2D\n@export pub var message: String = \"hello\"\n"
	script.reload()
	_check(script.get_instance_base_type() == &"Node2D", "a new script reads its base class")

	var path := "user://editor_check.pet"
	_check(ResourceSaver.save(script, path) == OK, "the saver writes .pet")
	_check(FileAccess.get_file_as_string(path) == script.source_code, "the saved file is the source")
	var loaded: Script = ResourceLoader.load(path, "", ResourceLoader.CACHE_MODE_IGNORE)
	_check(loaded != null and loaded.get_instance_base_type() == &"Node2D", "the loader reads .pet")

	var node := Node2D.new()
	node.set_script(loaded)
	_check(node.get_script() == loaded, "a script can be attached in the editor")
	_check(node.get("message") == "hello", "a new placeholder starts with the default value")
	node.free()

	# Under res://, saving also writes the bytecode that the game reads and
	# reloads.
	var saved := "res://editor_check_saved.pet"
	var bytecode := "res://.godot/petrichor/editor_check_saved.petc"
	DirAccess.remove_absolute(bytecode)
	ResourceSaver.save(script, saved)
	_check(FileAccess.get_file_as_bytes(bytecode).slice(0, 4).get_string_from_ascii() == "PETC", "saving under res:// writes the bytecode")
	script.source_code += "@export pub var count: int = 3\n"
	ResourceSaver.save(script, saved)
	_check(script.get_script_property_list().any(func(p): return p.name == "count"), "a saved script takes the class compiled from what was saved")
	for file in [saved, saved + ".uid", bytecode]:
		DirAccess.remove_absolute(file)


# A loaded script without a tab reads its file again as the editor reloads it
# after the file changed, as after a pull (editor/editor_node.cpp:1291-1323,
# 9568; ed1daf0), so that a scene read again keeps a new export's value.
func _check_reread_file() -> void:
	var path := "res://editor_check_reread.pet"
	_write(path, "extends Node\n")
	var script: Script = load(path)
	var text := "extends Node\n@export pub var armor: int = 0\n"
	_write(path, text)
	EditorInterface.get_resource_filesystem().resources_reload.emit(PackedStringArray([path]))
	_check(script.source_code == text and script.get_script_property_list().any(func(p): return p.name == "armor"), "a loaded script without a tab takes its changed file as it reloads")
	for file in [path, path + ".uid"]:
		DirAccess.remove_absolute(file)


# The global class list gives a class the one it names as its base, as for
# GDScript, so that the inspector offers a subclass for an exported resource
# of its base's type; through an inner class, the engine class it extends.
func _check_global_bases() -> void:
	var bases := {
		"res://editor_check_weapon.pet": "class_name EditorCheckWeapon extends Resource\n",
		"res://editor_check_holder.pet": "class_name EditorCheckHolder extends Node\n\npub class Inner extends Node2D:\n\tpass\n",
	}
	var subclasses := {
		"res://editor_check_sword.pet": "class_name EditorCheckSword extends EditorCheckWeapon\n",
		"res://editor_check_inner_child.pet": "class_name EditorCheckInnerChild extends EditorCheckHolder.Inner\n",
	}
	for files in [bases, subclasses]:
		for path in files:
			_write(path, files[path])
			EditorInterface.get_resource_filesystem().update_file(path)
		await get_tree().process_frame
	var listed := {}
	for entry in ProjectSettings.get_global_class_list():
		listed[String(entry["class"])] = String(entry["base"])
	_check(listed.get("EditorCheckSword") == "EditorCheckWeapon", "a global class's base is the class it names")
	_check(listed.get("EditorCheckInnerChild") == "Node2D", "through an inner class, a global class's base is the engine class that one extends")
	for files in [subclasses, bases]:
		for path in files:
			DirAccess.remove_absolute(path)
			DirAccess.remove_absolute(path + ".uid")
			EditorInterface.get_resource_filesystem().update_file(path)


# The editor learns a script's global class from its header (spec §2.1), also
# while the script cannot be compiled.
func _check_header() -> void:
	var script: Script = ClassDB.instantiate("PetScript")
	script.source_code = "# A comment.\n\"\"\"\nA comment in a string, \"class_name Wrong\".\nclass_name Wrong\n\"\"\"\n@tool\n@icon(\"res://icon#1.svg\") class_name HeaderCheck\nextends Node2D implements Combat.Damageable\nvar x := \n"
	script.reload()
	_check(script.get_global_name() == &"HeaderCheck" and script.get_instance_base_type() == &"Node2D", "the header is read past class annotations, their arguments and comments")
	_check_errors(["Expected an expression, found line break."], "the script reports only its syntax error")


# While a script has errors, a scene that uses it keeps its exported values,
# whether the script broke after the scene was opened or before; saving the
# scene then loses none (as for GDScript). Its defaults and signals are those
# it last compiled with, so saving stores no default and keeps a connection.
func _check_placeholder_fallback() -> void:
	var script_path := "res://editor_check_fallback.pet"
	var scene_path := "res://editor_check_fallback.tscn"
	var valid := "extends Node\n@export pub var speed: int = 1\n@export pub var pace: int = 3\npub signal hit\n"
	var broken := valid + "@export pub var extra: int = 2\n\nfunc f() -> int:\n\treturn missing\n"
	_write(script_path, valid)
	_write(scene_path, '[gd_scene format=3]\n\n[ext_resource type="Script" path="%s" id="1"]\n\n[node name="Root" type="Node"]\nscript = ExtResource("1")\nspeed = 7\nextra = 9\n\n[node name="Other" type="Node" parent="."]\n\n[connection signal="hit" from="." to="Other" method="queue_free"]\n' % script_path)

	var packed := ResourceLoader.load(scene_path, "", ResourceLoader.CACHE_MODE_IGNORE_DEEP) as PackedScene
	var root := packed.instantiate(PackedScene.GEN_EDIT_STATE_INSTANCE)
	var script: Script = root.get_script()
	script.source_code = broken
	script.reload()
	var text := _pack_to_text(root)
	_check(root.get("speed") == 7 and text.contains("speed = 7"), "a placeholder keeps its values once its script has errors")
	_check(not text.contains("pace") and text.contains("[connection signal=\"hit\""), "saving it stores no default and keeps a connection to its signal: " + text.c_escape())
	_check_errors(["editor_check_fallback.pet:8: Identifier \"missing\" is not declared in the current scope."], "the script reports its error")
	root.free()
	root = packed.instantiate(PackedScene.GEN_EDIT_STATE_INSTANCE)
	_check(root.get("extra") == 9 and _pack_to_text(root).contains("extra = 9"), "a scene instanced after its script broke keeps a value the script it had did not take")
	root.free()

	_write(script_path, "extends Node\n@export pub var speed: int = \n")
	packed = ResourceLoader.load(scene_path, "", ResourceLoader.CACHE_MODE_IGNORE_DEEP) as PackedScene
	_check_errors([], "a scene read for its structure reports none of its script's errors")
	root = packed.instantiate(PackedScene.GEN_EDIT_STATE_INSTANCE)
	_check(root.get("speed") == 7 and _pack_to_text(root).contains("speed = 7"), "a scene whose script has errors keeps its values")
	_check_errors(["editor_check_fallback.pet:2: Expected an expression, found line break."], "the script loaded with the scene reports its error")
	root.free()
	for file in [script_path, script_path + ".uid", scene_path]:
		DirAccess.remove_absolute(file)


# A constant initializer, such as a constructor or an array of constants, is
# the default value the inspector shows and the scene leaves out, as in
# GDScript; an array is typed as the member.
func _check_constant_defaults() -> void:
	var script_path := "res://editor_check_defaults.pet"
	var scene_path := "res://editor_check_defaults.tscn"
	_write(script_path, "extends Node\n@export pub var offset := Vector2(400.0, 0.0)\n@export pub var tint := Color(\"000000b0\")\n@export pub var up: Vector3 = Vector3.UP\n@export pub var placed := Transform2D(0.5, Vector2(-1, 2))\n@export pub var items: Array[float] = [1, 2.5]\n@export pub var checks: Array[LanguageCheck] = []\n")
	_write(scene_path, '[gd_scene format=3]\n\n[ext_resource type="Script" path="%s" id="1"]\n\n[node name="Root" type="Node"]\nscript = ExtResource("1")\n' % script_path)
	var root := (ResourceLoader.load(scene_path, "", ResourceLoader.CACHE_MODE_IGNORE_DEEP) as PackedScene).instantiate(PackedScene.GEN_EDIT_STATE_INSTANCE)
	var expected := { "offset": Vector2(400, 0), "tint": Color("000000b0"), "up": Vector3.UP, "placed": Transform2D(0.5, Vector2(-1, 2)), "items": [1.0, 2.5], "checks": [] }
	_check(expected.keys().all(func(name): return root.get(name) == expected[name]), "a placeholder shows constant initializers")
	var checks = root.get("checks")
	_check(checks is Array and checks.get_typed_script() == load("res://language/language_check.pet") and root.get("items").get_typed_builtin() == TYPE_FLOAT, "an array default is typed as the member")
	var text := _pack_to_text(root)
	_check(expected.keys().all(func(name): return not text.contains(name + " =")), "values equal to constant defaults are not saved")
	root.set("offset", Vector2(1, 2))
	_check(_pack_to_text(root).contains("offset = Vector2(1, 2)"), "a value other than its constant default is saved")
	root.free()
	for file in [script_path, script_path + ".uid", scene_path]:
		DirAccess.remove_absolute(file)


# The editor compiles a script for its declarations, which loads no resource;
# a pub constant that preloads one is computed as it is read, as GDScript's is.
func _check_declared_preloads() -> void:
	var script_path := "res://editor_check_preloads.pet"
	var resource_path := "res://editor_check_preloaded.tres"
	_write(resource_path, "[gd_resource type=\"Resource\" format=3]\n\n[resource]\n")
	_write(script_path, "extends Node\npub const ONE = preload(\"%s\")\npub const BOTH = [preload(\"%s\"), 1]\n" % [resource_path, resource_path])
	var script: Script = ResourceLoader.load(script_path, "", ResourceLoader.CACHE_MODE_IGNORE)
	script.get_script_property_list()
	_check(not ResourceLoader.has_cached(resource_path), "a script compiled for its declarations loads no resource")
	var constants := script.get_script_constant_map()
	_check(constants.get("ONE") is Resource and constants.get("BOTH") == [constants.get("ONE"), 1], "its constants map holds what its constants preload: %s" % [constants])
	for file in [script_path, script_path + ".uid", resource_path]:
		DirAccess.remove_absolute(file)


# Every export has a default, as in GDScript (modules/gdscript/gdscript.cpp:557-563):
# without an initializer its type's (spec §4.3), and None where code computes
# the value or the scene must assign it, so that the inspector can set them and
# the scene stores only what was set.
func _check_other_defaults() -> void:
	var script_path := "res://editor_check_other_defaults.pet"
	var scene_path := "res://editor_check_other_defaults.tscn"
	_write(script_path, "extends Node\n@export pub var count: int\n@export pub var checks: Array[LanguageCheck]\n@export pub var computed := Vector2(1.0, 2.0) * 2.0\n@export pub var target: Node\n")
	_write(scene_path, '[gd_scene format=3]\n\n[ext_resource type="Script" path="%s" id="1"]\n\n[node name="Root" type="Node"]\nscript = ExtResource("1")\n\n[node name="Child" type="Node" parent="."]\n' % script_path)
	var root := (ResourceLoader.load(scene_path, "", ResourceLoader.CACHE_MODE_IGNORE_DEEP) as PackedScene).instantiate(PackedScene.GEN_EDIT_STATE_INSTANCE)
	var names := ["count", "checks", "computed", "target"]
	var checks = root.get("checks")
	_check(root.get("count") == 0 and checks is Array and checks.get_typed_script() == load("res://language/language_check.pet"), "a placeholder shows an export without an initializer at its type's default")
	var text := _pack_to_text(root)
	_check(names.all(func(name): return not text.contains(name + " =")), "a scene stores no export that was not set")
	root.set("count", 5)
	root.set("computed", Vector2(7, 7))
	root.set("target", root.get_node("Child"))
	text = _pack_to_text(root)
	_check(text.contains("count = 5") and text.contains("computed = Vector2(7, 7)") and text.contains("target = NodePath(\"Child\")"), "the exports that were set are stored")
	root.free()
	for file in [script_path, script_path + ".uid", scene_path]:
		DirAccess.remove_absolute(file)


# Spec §7.1: $X of an instanced scene has the class of that scene's root, and
# a node from a base scene the class it has there. When only the instanced or
# the base scene changes, the next analysis in the same editor sees the
# change, though the scene that uses it did not change.
func _check_instanced_scene_change() -> void:
	var inner := "res://editor_check_inner.tscn"
	var base := "res://editor_check_base.tscn"
	var outer := "res://editor_check_outer.pet"
	var derived := "res://editor_check_derived.pet"
	_write(inner, '[gd_scene format=3]\n\n[node name="Inner" type="Node3D"]\n')
	_write(base, '[gd_scene format=3]\n\n[node name="Base" type="Node"]\n\n[node name="X" type="Node3D" parent="."]\n')
	for path in [outer, derived]:
		_write(path, "extends Node\n\nfunc f() -> Vector3:\n\treturn $X.position\n")
	_write(outer.get_basename() + ".tscn", '[gd_scene format=3]\n\n[ext_resource type="Script" path="%s" id="1"]\n[ext_resource type="PackedScene" path="%s" id="2"]\n\n[node name="Outer" type="Node"]\nscript = ExtResource("1")\n\n[node name="X" parent="." instance=ExtResource("2")]\n' % [outer, inner])
	_write(derived.get_basename() + ".tscn", '[gd_scene format=3]\n\n[ext_resource type="Script" path="%s" id="1"]\n[ext_resource type="PackedScene" path="%s" id="2"]\n\n[node name="Derived" instance=ExtResource("2")]\nscript = ExtResource("1")\n' % [derived, base])
	var scripts := {}
	for path in [outer, derived]:
		scripts[path] = ResourceLoader.load(path, "", ResourceLoader.CACHE_MODE_IGNORE)
	_check(_compiles(scripts[outer], outer), "$X of an instanced scene has the class of its root")
	_check(_compiles(scripts[derived], derived), "$X of a base scene's node has the class it has there")

	var written := maxi(FileAccess.get_modified_time(inner), FileAccess.get_modified_time(base))
	await _write_after(inner, '[gd_scene format=3]\n\n[node name="Inner" type="Node2D"]\n', written)
	await _write_after(base, '[gd_scene format=3]\n\n[node name="Base" type="Node"]\n\n[node name="X" type="Node2D" parent="."]\n', written)
	_scanned()
	_check(not _compiles(scripts[outer], outer), "a change to the instanced scene alone reaches the next analysis ($X.position is now a Vector2)")
	_check(not _compiles(scripts[derived], derived), "a change to the base scene alone reaches the next analysis")
	for path in [outer, derived]:
		for file in [path, path + ".uid", path.get_basename() + ".tscn", "res://.godot/petrichor/%s.petc" % path.get_file().get_basename()]:
			DirAccess.remove_absolute(file)
	for file in [inner, base]:
		DirAccess.remove_absolute(file)


# Spec §7.1: %X reaches the root of an instanced scene that its own scene marks
# unique, which the engine registers with the owner it gets there
# (scene/resources/packed_scene.cpp:556-573; ed1daf0), as starship-olympics
# instances its Counter as %Clock (godot4/arena/Arena.tscn).
func _check_instanced_unique() -> void:
	var counter := "res://editor_check_unique_counter.tscn"
	var arena := "res://editor_check_arena.pet"
	_write(counter, '[gd_scene format=3]\n\n[node name="Counter" type="Label"]\nunique_name_in_owner = true\n')
	_write(arena, "extends Node\n\nfunc f() -> void:\n\t%Clock.text = \"0\"\n")
	_write(arena.get_basename() + ".tscn", '[gd_scene format=3]\n\n[ext_resource type="Script" path="%s" id="1"]\n[ext_resource type="PackedScene" path="%s" id="2"]\n\n[node name="Arena" type="Node"]\nscript = ExtResource("1")\n\n[node name="HUD" type="Control" parent="."]\n\n[node name="Clock" parent="HUD" instance=ExtResource("2")]\n' % [arena, counter])
	_check(_compiles(ResourceLoader.load(arena, "", ResourceLoader.CACHE_MODE_IGNORE), arena), "%X reaches the root of an instanced scene that its own scene marks unique")
	for file in [arena, arena + ".uid", arena.get_basename() + ".tscn", counter, "res://.godot/petrichor/editor_check_arena.petc"]:
		DirAccess.remove_absolute(file)


# A pass loads a file that two scenes placing a script share once, and lets it
# go as it ends, so that the next pass loads it anew.
func _check_shared_load() -> void:
	var counter := "res://editor_check_counter.gd"
	var shared := "res://editor_check_shared.tres"
	var user := "res://editor_check_user.pet"
	var scenes := ["res://editor_check_shared_a.tscn", "res://editor_check_shared_b.tscn"]
	_write(counter, "@tool\nextends Resource\n\n\nfunc _init() -> void:\n\tEngine.set_meta(&\"editor_check_loads\", Engine.get_meta(&\"editor_check_loads\", 0) + 1)\n")
	_write(shared, '[gd_resource type="Resource" format=3]\n\n[ext_resource type="Script" path="%s" id="1"]\n\n[resource]\nscript = ExtResource("1")\n' % counter)
	var scene := '[gd_scene format=3]\n\n[ext_resource type="Resource" path="%s" id="1"]\n[ext_resource type="Script" path="%s" id="2"]\n\n[node name="Root" type="Node"]\nscript = ExtResource("2")\nmetadata/shared = ExtResource("1")\n' % [shared, user]
	for path in scenes:
		_write(path, scene)
	_write(user, "extends Node\n")
	_scanned()
	var script: Script = ResourceLoader.load(user, "", ResourceLoader.CACHE_MODE_IGNORE)
	_compiles(script, user)
	_check(Engine.get_meta(&"editor_check_loads", 0) == 1, "a pass loads a file that two scenes share once")
	_write(scenes[0], scene + '\n[node name="Child" type="Node" parent="."]\n')
	_scanned()
	_compiles(script, user)
	_check(Engine.get_meta(&"editor_check_loads", 0) == 2, "the next pass reads a changed scene and loads what it shares anew")
	Engine.remove_meta(&"editor_check_loads")
	for file in [counter, shared, user, user + ".uid", "res://.godot/petrichor/editor_check_user.petc"] + scenes:
		DirAccess.remove_absolute(file)


# Whether saving the script compiles it, which writes its bytecode.
func _compiles(script: Script, path: String) -> bool:
	var bytecode := "res://.godot/petrichor/%s.petc" % path.get_file().get_basename()
	DirAccess.remove_absolute(bytecode)
	ResourceSaver.save(script, path)
	return FileAccess.file_exists(bytecode)


# The editor learns of files changed outside it at its next scan, as when its
# window takes the focus (editor/editor_node.cpp:1048-1058; ed1daf0).
func _scanned() -> void:
	EditorInterface.get_resource_filesystem().filesystem_changed.emit()


func _write(path: String, text: String) -> void:
	var file := FileAccess.open(path, FileAccess.WRITE)
	file.store_string(text)
	file.close()


# Writes the file so that its modification time is later than `after`. The
# times count whole seconds, and Linux stamps a file from a clock that is up to
# a timer tick behind the one read here.
func _write_after(path: String, text: String, after: int) -> void:
	while int(Time.get_unix_time_from_system()) <= after:
		await get_tree().process_frame
	_write(path, text)
	while FileAccess.get_modified_time(path) <= after:
		await get_tree().process_frame
		_write(path, text)


# Spec §7.5, §13.2: an error in how a scene uses a script is marked on the node
# that has it, in the scene dock, and goes once the scene is fixed, before it
# is saved.
func _check_scene_marks() -> void:
	var scene_path := "res://editor_marks.tscn"
	var script_path := "res://editor_marks.pet"
	_write(script_path, "extends Node\n\nfunc show_label():\n\t$Label.text = \"shown\"\n")
	_write(scene_path, '[gd_scene format=3]\n\n[ext_resource type="Script" path="%s" id="1"]\n\n[node name="Marks" type="Node"]\nscript = ExtResource("1")\n' % script_path)
	EditorInterface.open_scene_from_path(scene_path)
	await get_tree().process_frame
	var root := EditorInterface.get_edited_scene_root()
	if root == null or root.name != &"Marks":
		_check(false, "the scene with a missing node opens")
		return
	var mark := 'has no node at "Label"'
	var warnings := "\n".join(root.call("_get_configuration_warnings"))
	_check(warnings.contains(mark) and not warnings.contains(scene_path), "the node whose script uses $Label is marked, without the scene's own path")
	await get_tree().process_frame
	_check(_dock_tooltips(root).contains(mark), "the scene dock shows the mark")

	# Sooner than the editor's pause.
	var plugin: Node = get_tree().root.find_children("*", "PetEditorPlugin", true, false)[0]
	var marks: Timer = plugin.get_children().filter(func(c): return c is Timer)[0]
	marks.wait_time = 0.05
	var label := Label.new()
	label.name = "Label"
	var undo_redo := get_undo_redo()
	undo_redo.create_action("Add Label")
	undo_redo.add_do_method(root, "add_child", label)
	undo_redo.add_do_property(label, "owner", root)
	undo_redo.add_do_reference(label)
	undo_redo.add_undo_method(root, "remove_child", label)
	undo_redo.commit_action()
	await marks.timeout
	if godot_4_7:
		_check(root.call("_get_configuration_warnings").is_empty(), "the mark goes once the scene has the node, before it is saved")

	# Saved within the second the scene was written, which its modification
	# time does not tell apart.
	EditorInterface.save_scene()
	await get_tree().process_frame
	# Headless, the scene's thumbnail has no texture
	# (servers/rendering/dummy/storage/texture_storage.h:108-111; ed1daf0).
	_check_errors(['Parameter "t" is null.'], "saving the scene reports only its missing thumbnail")
	_check(root.call("_get_configuration_warnings").is_empty() and not _dock_tooltips(root).contains(mark), "the scene dock no longer shows it once the scene is saved")

	EditorInterface.close_scene()
	for file in [scene_path, script_path, script_path + ".uid", "res://.godot/petrichor/editor_marks.petc"]:
		DirAccess.remove_absolute(file)


# The errors marked on the root of a scene loaded anew (spec §13.2).
func _scene_marks(path: String) -> String:
	var root := (ResourceLoader.load(path, "", ResourceLoader.CACHE_MODE_IGNORE_DEEP) as PackedScene).instantiate(PackedScene.GEN_EDIT_STATE_INSTANCE)
	var marks := "\n".join(root.call("_get_configuration_warnings"))
	root.free()
	return marks


# The tooltips of the buttons on the node's item in the scene dock.
func _dock_tooltips(node: Node) -> String:
	var dock: Node = EditorInterface.get_base_control().find_children("*", "SceneTreeDock", true, false)[0]
	var tree: Tree = dock.get_tree_editor().find_children("*", "Tree", true, false)[0]
	var item := _find_item(tree.get_root(), node)
	_check(item != null, "the scene dock has an item for the node")
	var tooltips := PackedStringArray()
	for i in item.get_button_count(0) if item else 0:
		tooltips.append(item.get_button_tooltip_text(0, i))
	return "\n".join(tooltips)


# Spec §13.2: Ctrl+click on a name goes to its declaration, which the script
# editor asks the language for (editor/script/script_text_editor.cpp:1190-1291).
func _check_lookup() -> void:
	var hit_path := "res://editor_lookup_hit.pet"
	var base_gd := "res://editor_lookup_base.gd"
	var child_gd := "res://editor_lookup_child.gd"
	var script_path := "res://editor_lookup.pet"
	_write(hit_path, "extends RefCounted\n\npub var damage := 1\n")
	_write(base_gd, "extends RefCounted\n\nconst LIMIT := 5\nvar speed := 2.0\n")
	_write(child_gd, "extends \"res://editor_lookup_base.gd\"\n")
	_write(script_path, "extends Node\n\nconst Hit = preload(\"editor_lookup_hit.pet\")\nconst Child = preload(\"editor_lookup_child.gd\")\n\nfunc f(hit: Hit, child: Child) -> float:\n\treturn hit.damage + child.speed + Child.LIMIT\n")
	var script: Script = load(script_path)
	var script_editor := EditorInterface.get_script_editor()
	var click := func(symbol: String) -> CodeEdit:
		EditorInterface.edit_script(script)
		var code: CodeEdit = script_editor.get_current_editor().get_base_editor()
		code.symbol_lookup.emit(symbol, 6, code.get_line(6).find(symbol))
		return script_editor.get_current_editor().get_base_editor()
	var reached := click.call("damage")
	_check(script_editor.get_current_script().resource_path == hit_path and reached.get_caret_line() == 2, "Ctrl+click on a member goes to its declaration in its file")
	reached = click.call("speed")
	_check(script_editor.get_current_script().resource_path == base_gd and reached.get_caret_line() == 3, "Ctrl+click on an inherited GDScript member goes to the base script")
	reached = click.call("LIMIT")
	_check(script_editor.get_current_script().resource_path == base_gd and reached.get_caret_line() == 2, "Ctrl+click on an inherited GDScript constant goes to the base script")
	reached = click.call("hit")
	_check(script_editor.get_current_script() == script and reached.get_caret_line() == 5, "Ctrl+click on a parameter goes to its declaration")
	EditorInterface.edit_script(load(hit_path))
	var hit_code: CodeEdit = script_editor.get_current_editor().get_base_editor()
	hit_code.insert_text("# Moved down.\n", 0, 0)
	reached = click.call("damage")
	_check(reached == hit_code and reached.get_caret_line() == 3, "Ctrl+click goes to the declaration's line in its unsaved text")
	hit_code.undo()
	_check_errors([], "looking up reports nothing")
	for path in [hit_path, base_gd, child_gd, script_path]:
		for file in [path, path + ".uid", path.replace("res://", "res://.godot/petrichor/").replace(".pet", ".petc")]:
			DirAccess.remove_absolute(file)
	_scanned()


# Spec §13.2: completion offers what checks at the cursor, which the script
# editor asks the language for (editor/gui/code_editor.cpp:1028-1055).
func _check_completion() -> void:
	var hit_path := "res://editor_complete_hit.pet"
	var script_path := "res://editor_complete.pet"
	_write(hit_path, "extends RefCounted\n\npub var damage := 1\nvar hidden := 2\n\npub func strike(times: int) -> void:\n\tpass\n")
	_write(script_path, "extends Node\n\nconst Hit = preload(\"editor_complete_hit.pet\")\n\nfunc f(hit: Hit) -> void:\n\tprint(hit.damage)\n\tvar r := load(\"res://\")\n\tprint(Input.is_action_pressed(\"ui_\"))\n")
	EditorInterface.edit_script(load(script_path))
	var code: CodeEdit = EditorInterface.get_script_editor().get_current_editor().get_base_editor()
	var offered := _complete(code, 5, code.get_line(5).find("damage"))
	var shown: bool = offered.has("damage") and offered.damage.kind == CodeEdit.KIND_MEMBER and offered.has("strike(…)") and offered["strike(…)"].insert_text == "strike(" and not offered.has("hidden")
	_check(shown, "completion offers the pub members of a value's class" + ("" if shown else ": " + str(offered.keys())))
	# In a string, which the editor quotes.
	offered = _complete(code, 6, code.get_line(6).find("res://") + 6)
	var listed: bool = offered.has("\"res://main.tscn\"") and offered["\"res://main.tscn\""].kind == CodeEdit.KIND_FILE_PATH
	_check(listed, "completion offers the project's files for a path" + ("" if listed else ": " + str(offered.keys())))
	offered = _complete(code, 7, code.get_line(7).find("ui_") + 3)
	_check(offered.has("\"ui_accept\""), "completion offers the input actions for an action" + ("" if offered.has("\"ui_accept\"") else ": " + str(offered.keys())))
	code.cancel_code_completion()
	_check_errors([], "completing reports nothing")
	for path in [hit_path, script_path]:
		for file in [path, path + ".uid", path.replace("res://", "res://.godot/petrichor/").replace(".pet", ".petc")]:
			DirAccess.remove_absolute(file)
	_scanned()


# The script editor colors a script by the lexer's tokens, in the colors of the
# settings GDScript's highlighter reads. Columns count characters, not bytes,
# and a string goes on to the next line, in triple quotes or not.
func _check_highlighting() -> void:
	var path := "res://editor_highlight.pet"
	_write(path, "extends Node\n\n@export pub var speed := 1.0\nvar title := \"雨后\" + str(1)\nvar poem := \"\"\"雨\n后\"\"\" + \"!\"\nvar verse := \"晴\n天\" + \"!\"\n")
	EditorInterface.edit_script(load(path))
	var code: CodeEdit = EditorInterface.get_script_editor().get_current_editor().get_base_editor()
	var shown := func(line: int, column: int, setting: String) -> bool:
		var colors: Dictionary = code.syntax_highlighter.get_line_syntax_highlighting(line)
		var found := Color()
		for from: int in colors:
			if from <= column:
				found = colors[from].color
		return found == EditorInterface.get_editor_settings().get_setting("text_editor/theme/highlighting/" + setting)
	_check(shown.call(2, 1, "gdscript/annotation_color") and shown.call(2, 8, "keyword_color"), "the script editor colors annotations and keywords")
	_check(shown.call(3, 18, "symbol_color") and shown.call(3, 20, "gdscript/global_function_color"), "the script editor colors by characters after Chinese text")
	_check(shown.call(5, 0, "string_color") and shown.call(5, 5, "symbol_color"), "the script editor colors a string in triple quotes over its lines")
	_check(shown.call(7, 0, "string_color") and shown.call(7, 3, "symbol_color"), "the script editor colors a string in double quotes over its lines (spec §2.2)")
	_check_errors([], "highlighting reports nothing")
	for file in [path, path + ".uid", path.replace("res://", "res://.godot/petrichor/").replace(".pet", ".petc")]:
		DirAccess.remove_absolute(file)


# The script editor's method list shows the functions of a script and of its
# inner classes, each going to its line, as the language lists them
# (editor/script/script_editor_plugin.cpp:1762-1800; ed1daf0). Godot 4.8
# shows them in a tree, an inner class's under its name.
func _check_members_overview() -> void:
	var path := "res://editor_members.pet"
	_write(path, "extends Node\n\nfunc f() -> void:\n\tpass\n\nclass Inner:\n\tfunc g() -> void:\n\t\tpass\n")
	EditorInterface.edit_script(load(path))
	await get_tree().process_frame
	var listed := {}
	for list: ItemList in EditorInterface.get_script_editor().find_children("*", "ItemList", true, false):
		for i in list.item_count:
			listed[list.get_item_text(i)] = list.get_item_metadata(i)
	for tree: Tree in EditorInterface.get_script_editor().find_children("*", "Tree", true, false):
		var items: Array[TreeItem] = []
		if tree.is_visible_in_tree() and tree.get_root():
			items.append(tree.get_root())
		while not items.is_empty():
			var item: TreeItem = items.pop_back()
			var parent := item.get_parent()
			listed[(parent.get_text(0) + "." if parent and parent.get_parent() else "") + item.get_text(0)] = item.get_metadata(0)
			items.append_array(item.get_children())
	var shown: bool = listed.get("f") == 2 and listed.get("Inner.g") == 6
	_check(shown, "the method list shows a script's functions at their lines" + ("" if shown else ": " + str(listed)))
	for file in [path, path + ".uid", path.replace("res://", "res://.godot/petrichor/").replace(".pet", ".petc")]:
		DirAccess.remove_absolute(file)


# The options completion offers at a line and column, by what they show. A
# list of paths open still would keep the editor from asking again
# (scene/gui/code_edit.cpp:2417-2438).
func _complete(code: CodeEdit, line: int, column: int) -> Dictionary:
	code.cancel_code_completion()
	code.set_caret_line(line)
	code.set_caret_column(column)
	code.request_code_completion(true)
	var offered := {}
	for option in code.get_code_completion_options():
		offered[option.display_text] = option
	return offered


# Spec §13.2: hover and the help show a class's declarations, also those
# without pub, and their ## comments (§2.2), from the documentation it gives
# the editor, which the script editor takes on saving
# (editor/script/script_editor_plugin.cpp:3449-3456).
func _check_documentation() -> void:
	var path := "res://editor_doc.pet"
	_write(path, "## Waits for its target.\nextends Node\n\n## The node it [b]follows[/b].\npub var target: Node3D?\nvar hidden := 1\n\npub async func wait(seconds: float = 1.0) -> int:\n\treturn 1\n")
	var script: Script = load(path)
	var script_editor := EditorInterface.get_script_editor()
	script_editor.update_docs_from_script(script)
	script_editor.goto_help("class_name:\"editor_doc.pet\"")
	await get_tree().process_frame
	var pages := script_editor.find_children("*", "EditorHelp", true, false)
	var text: String = pages[-1].find_children("*", "RichTextLabel", true, false)[0].get_parsed_text().replace(char(0xA0), " ") if pages else ""
	var shown := ["Waits for its target.", "Node3D?", "The node it follows.", "hidden", "seconds: float = 1.0", "async"].all(func(part): return text.contains(part))
	_check(shown, "the help of a class shows its members as declared, with their comments" + ("" if shown else ": " + text))
	_check_errors([], "documenting reports nothing")
	for file in [path, path + ".uid"]:
		DirAccess.remove_absolute(file)


# A user attaches a new script to a node through the scene dock's dialog, and
# picks this language (editor/docks/scene_tree_dock.cpp:2680-2713, 4331-4363;
# editor/script/script_create_dialog.cpp:186-196, 368-401, 416-437; ed1daf0).
func _check_script_dialog() -> void:
	var scene_path := "res://editor_dialog.tscn"
	var script_path := "res://player.pet"
	_write(scene_path, '[gd_scene format=3]\n\n[node name="Dialog" type="Node"]\n\n[node name="Player" type="Node2D" parent="."]\n')
	EditorInterface.open_scene_from_path(scene_path)
	await get_tree().process_frame
	var player := EditorInterface.get_edited_scene_root().get_node("Player")
	EditorInterface.get_selection().clear()
	EditorInterface.get_selection().add_node(player)
	await get_tree().process_frame
	var dock: Node = EditorInterface.get_base_control().find_children("*", "SceneTreeDock", true, false)[0]
	var attach: Button = dock.find_children("*", "Button", true, false).filter(func(b): return b.tooltip_text == "Attach a new or existing script to the selected node.")[0]
	attach.pressed.emit()
	var dialog := get_script_create_dialog()
	var languages: OptionButton = dialog.find_children("*", "OptionButton", true, false)[0]
	var language := range(languages.item_count).filter(func(i): return languages.get_item_text(i) == "Petrichor")
	_check(attach.visible and dialog.visible and language.size() == 1, "Attach Script offers this language")
	languages.select(language[0])
	languages.item_selected.emit(language[0])
	await get_tree().process_frame
	var path: LineEdit = dialog.find_children("*", "LineEdit", true, false).filter(func(e): return e.text.begins_with("res://"))[0]
	_check(path.text == script_path and not dialog.get_ok_button().disabled, "the dialog proposes a .pet file named after the node, which it accepts")
	var templates: OptionButton = dialog.find_children("*", "OptionButton", true, false)[1]
	var empty_template := "Empty" if templates.disabled else "Object: Empty"
	_check(templates.get_item_text(templates.selected) == empty_template, "the dialog offers the empty template")
	dialog.get_ok_button().pressed.emit()
	var script: Script = load(script_path)
	_check(FileAccess.get_file_as_string(script_path) == "extends Node2D\n" and script.get_class() == "PetScript" and player.get_script() == script, "the file has the language's template, loads as its script, and the node has it")
	EditorInterface.close_scene()
	for file in [scene_path, script_path, script_path + ".uid", "res://.godot/petrichor/player.petc"]:
		DirAccess.remove_absolute(file)


# Spec §10.5: connecting a signal to a method the script lacks has the script
# editor write the method at its end, pub as a connected method must be, with
# the signal's arguments as the dialog gives them, and save it. One it has is
# left alone (editor/scene/connections_dialog.cpp:1018-1090,
# editor/script/script_editor_plugin.cpp:2663-2700; ed1daf0).
func _check_signal_callback() -> void:
	var path := "res://editor_callback.pet"
	_write(path, "extends Node2D\n\n\npub func _on_hit() -> void:\n\tpass\n")
	var node := Node2D.new()
	node.set_script(load(path))
	# The tabs of the files that the checks before removed, which saving the
	# script reloads (editor/script/script_editor_plugin.cpp:803-845, 2420-2424).
	var script_editor := EditorInterface.get_script_editor()
	for open: Script in script_editor.get_open_scripts():
		if not FileAccess.file_exists(open.resource_path):
			script_editor.close_file(open.resource_path)
	var editor_node := EditorInterface.get_base_control().get_parent()
	editor_node.emit_signal("script_add_function_request", node, "_on_hit", PackedStringArray())
	editor_node.emit_signal("script_add_function_request", node, "_on_body_entered", PackedStringArray(["body: Node2D", "source:Area2D", "extra_arg_0: int"]))
	var text := FileAccess.get_file_as_string(path)
	_check(text == "extends Node2D\n\n\npub func _on_hit() -> void:\n\tpass\n\n\npub func _on_body_entered(body: Node2D, source: Area2D, extra_arg_0: int) -> void:\n\tpass\n" and _compiles(load(path), path), "the method connected is written pub, typed, once" + ("" if text.contains("_on_body_entered") else ": " + text))
	node.free()
	EditorInterface.get_script_editor().close_file(path)
	for file in [path, path + ".uid", "res://.godot/petrichor/editor_callback.petc"]:
		DirAccess.remove_absolute(file)


# Spec §11.1: an autoload's name has the class of its scene's root. The editor
# adds an autoload by its uid (editor/settings/editor_autoload_settings.cpp:787;
# ed1daf0).
func _check_autoload_by_uid() -> void:
	var path := "res://editor_autoload.pet"
	_write(path, "extends Node\n\nfunc f() -> String:\n\treturn EditorAutoload.greet()\n")
	ProjectSettings.set_setting("autoload/EditorAutoload", "*" + ResourceUID.id_to_text(ResourceLoader.get_resource_uid("res://main.tscn")))
	_check(_compiles(ResourceLoader.load(path, "", ResourceLoader.CACHE_MODE_IGNORE), path), "an autoload added by its uid has the class of its scene's root")
	ProjectSettings.set_setting("autoload/EditorAutoload", null)
	for file in [path, path + ".uid", "res://.godot/petrichor/editor_autoload.petc"]:
		DirAccess.remove_absolute(file)


# Spec §13.3 in the editor. A rename that cannot be made
# changes nothing. A local renamed in one script is one step of that script's
# undo, unsaved. A member's rename reads the open scene's unsaved change,
# which it saves before rewriting the scene, and writes every script it
# changes: a closed one byte for byte, which a loaded one takes at once, and
# an open one as one step of its tab, whose history stays, with an unsaved
# change it had. The tabs are saved, and the script editor does not take
# their files as changed elsewhere. Ctrl+Z in the script, with the rename's
# edit last there, undoes it everywhere, and Ctrl+Shift+Z redoes it, the files
# following. An undo or redo that would be refused is not made, and no history
# moves.
func _check_rename() -> void:
	var dir := "res://editor_rename"
	var unit := dir + "/unit.pet"
	var user := dir + "/user.pet"
	var side := dir + "/side.pet"
	var scene := dir + "/unit.tscn"
	DirAccess.make_dir_absolute(dir)
	_write(unit, "extends Node\n\n@export pub var stride := 1\nvar health := 3\n\nfunc twice() -> int:\n\tvar count := stride\n\treturn count * 2\n")
	var user_text := "﻿extends Node\r\n\r\nconst Unit = preload(\"unit.pet\")\r\n\r\nfunc f(unit: Unit) -> int:\r\n\treturn unit.stride\r\n"
	FileAccess.open(user, FileAccess.WRITE).store_buffer(user_text.to_utf8_buffer())
	_write(side, "extends Node\n\nconst Unit = preload(\"unit.pet\")\n\nfunc g(unit: Unit) -> int:\n\treturn unit.stride\n")
	_write(scene, '[gd_scene format=3]\n\n[ext_resource type="Script" path="%s" id="1"]\n\n[node name="Unit" type="Node"]\nscript = ExtResource("1")\nstride = 5\n' % unit)
	EditorInterface.open_scene_from_path(scene)
	var root := EditorInterface.get_edited_scene_root()
	var undo_redo := get_undo_redo()
	undo_redo.create_action("Set stride")
	undo_redo.add_do_property(root, "stride", 7)
	undo_redo.add_undo_property(root, "stride", 5)
	undo_redo.commit_action()
	var script_editor := EditorInterface.get_script_editor()
	EditorInterface.edit_script(load(unit))
	var code: CodeEdit = script_editor.get_current_editor().get_base_editor()
	var text := code.text
	var scene_text := FileAccess.get_file_as_string(scene)
	var global := undo_redo.get_history_undo_redo(EditorUndoRedoManager.GLOBAL_HISTORY)
	var actions := global.get_history_count()

	_rename(code, 2, 17, "health")
	var refused := _references_tree().get_root().get_child(0).get_text(0) if _references_tree().get_root().get_child_count() > 0 else ""
	_check(refused.begins_with(unit) and code.text == text and FileAccess.get_file_as_string(scene) == scene_text and EditorInterface.call("get_unsaved_scenes").has(scene), "a rename that cannot be made shows why and changes nothing: " + refused)

	_rename(code, 6, 7, "total")
	_check(code.text == text.replace("count", "total") and global.get_history_count() == actions and FileAccess.get_file_as_string(unit) == text and script_editor.call("get_unsaved_files").has(unit), "a local is renamed in its script, outside the editor's history, unsaved")
	code.undo()
	_check(code.text == text, "one undo in the script restores it")

	# An edit saved before the rename, and one unsaved in another tab.
	code.insert_text("# Kept.\n", code.get_line_count() - 1, 0)
	script_editor.save_all_scripts()
	var kept := code.text
	EditorInterface.edit_script(load(side))
	var side_code: CodeEdit = script_editor.get_current_editor().get_base_editor()
	side_code.insert_text("# Unsaved.\n", side_code.get_line_count() - 1, 0)
	var side_kept := side_code.text
	EditorInterface.edit_script(load(unit))
	var loaded_user := load(user)
	# Written in a later second than the tabs' files, so that the script
	# editor would tell them apart (editor/script/script_editor_plugin.cpp:826-829; ed1daf0).
	while int(Time.get_unix_time_from_system()) <= FileAccess.get_modified_time(unit):
		await get_tree().process_frame
	_rename(code, 2, 17, "pace")
	var apply: Button = _references_tree().get_parent().find_children("*", "Button", true, false).filter(func(b): return b.text == "Apply")[0]
	apply.pressed.emit()
	var renamed := kept.replace("stride", "pace")
	var side_renamed := side_kept.replace("stride", "pace")
	var user_renamed := user_text.replace("stride", "pace").to_utf8_buffer()
	_check(code.text == renamed and side_code.text == side_renamed and FileAccess.get_file_as_string(scene).contains("\npace = 7\n") and not EditorInterface.call("get_unsaved_scenes").has(scene), "a member is renamed in the open scripts and in the open scene, with its unsaved change")
	var unsaved: PackedStringArray = script_editor.call("get_unsaved_files")
	_check(FileAccess.get_file_as_string(unit) == renamed and FileAccess.get_file_as_string(side) == side_renamed and FileAccess.get_file_as_bytes(user) == user_renamed and not unsaved.has(unit) and not unsaved.has(side), "the scripts are written, a closed one with its byte order mark and line breaks, and the tabs are saved: %s" % [unsaved])
	_check(loaded_user.source_code.contains("unit.pace"), "a loaded script takes its new text")
	var bytecode := "res://.godot/petrichor/" + user.trim_prefix("res://") + "c"
	_check(FileAccess.file_exists(bytecode) and FileAccess.get_modified_time(bytecode) >= FileAccess.get_modified_time(user), "and its bytecode is written, which a game reads")
	# The tabs of the files that the checks before removed, which it would
	# reload too.
	for open: Script in script_editor.get_open_scripts():
		if not FileAccess.file_exists(open.resource_path):
			script_editor.close_file(open.resource_path)
	var version := code.get_version()
	script_editor.reload_open_files()
	_check(code.get_version() == version and side_code.text == side_renamed, "the script editor does not take a file written as changed elsewhere")
	# Closing another scene adds no step to the histories.
	var other := dir + "/other.tscn"
	_write(other, '[gd_scene format=3]\n\n[node name="Other" type="Node"]\n')
	EditorInterface.open_scene_from_path(other)
	EditorInterface.close_scene()
	await get_tree().process_frame
	EditorInterface.edit_script(load(unit))
	await _press(code, "ui_undo")
	_check(code.text == kept and side_code.text == side_kept and FileAccess.get_file_as_string(scene).contains("\nstride = 7\n"), "Ctrl+Z in the script, with the rename's edit last there, restores the scripts and the scene")
	_check(FileAccess.get_file_as_string(unit) == kept and FileAccess.get_file_as_string(side) == side_kept and FileAccess.get_file_as_bytes(user) == user_text.to_utf8_buffer() and loaded_user.source_code.contains("unit.stride"), "and the files")
	await _press(code, "ui_redo")
	_check(code.text == renamed and FileAccess.get_file_as_string(unit) == renamed and FileAccess.get_file_as_string(side) == side_renamed and FileAccess.get_file_as_bytes(user) == user_renamed and FileAccess.get_file_as_string(scene).contains("\npace = 7\n"), "Ctrl+Shift+Z there renames them again, in the files too")

	await _press(code, "ui_undo")
	EditorInterface.edit_script(load(user))
	var user_code: CodeEdit = script_editor.get_current_editor().get_base_editor()
	var listed := []
	for names: ItemList in script_editor.find_children("*", "ItemList", true, false):
		listed.append_array(range(names.item_count).map(func(i): return names.get_item_text(i)))
	_check(user_code.text == user_text.replace("\r", "").trim_prefix("﻿") and listed.has("user.pet"), "a closed script opened shows its file, saved: %s" % [listed])
	var unrenamed := FileAccess.get_file_as_string(scene)
	_write(scene, unrenamed + "pace = 1\n")
	_scanned()
	var at := global.get_current_action()
	await _press(user_code, "ui_redo")
	_check(global.get_current_action() == at and code.text == kept and user_code.text.contains("unit.stride"), "a redo that would be refused is not made, and the history stays")
	_write(scene, unrenamed)
	_scanned()
	await _press(user_code, "ui_redo")
	_check(code.text == renamed and user_code.text.contains("unit.pace") and FileAccess.get_file_as_bytes(user) == ("﻿" + user_code.text).to_utf8_buffer(), "with the scene fixed, it is made, and the tab written as the editor saves it, with the byte order mark")
	while code.has_undo():
		code.undo()
	_check(code.text == text, "the open script's own history is kept through it, the edit before the rename too")
	_check_errors([], "renaming reports nothing")

	EditorInterface.close_scene()
	for file in [unit, user, side]:
		script_editor.close_file(file)
	for file in DirAccess.get_files_at(dir):
		DirAccess.remove_absolute(dir.path_join(file))
	DirAccess.remove_absolute(dir)


# Architecture §2.3: undoing a rename takes its edit off each tab whose last
# change it is. Ctrl+Z there then undoes the tab's own edit before it, and
# Ctrl+Shift+Z redoes the rename in every file, until the tab has a new edit.
func _check_rename_tab_history() -> void:
	var dir := "res://editor_rename_tabs"
	var weapon := dir + "/weapon.pet"
	var player := dir + "/player.pet"
	DirAccess.make_dir_absolute(dir)
	var weapon_text := "extends Node\n\npub var jitter := 1.0\n"
	var player_text := "extends Node\n\nconst Weapon = preload(\"weapon.pet\")\n\nfunc aim(weapon: Weapon) -> float:\n\treturn weapon.jitter\n"
	_write(weapon, weapon_text)
	_write(player, player_text)
	var script_editor := EditorInterface.get_script_editor()
	EditorInterface.edit_script(load(player))
	var player_code: CodeEdit = script_editor.get_current_editor().get_base_editor()
	EditorInterface.edit_script(load(weapon))
	var weapon_code: CodeEdit = script_editor.get_current_editor().get_base_editor()
	var noted := "# note\n" + player_text
	var files := func() -> Array: return [FileAccess.get_file_as_string(weapon), FileAccess.get_file_as_string(player)]
	var unsaved := func() -> Array: return [weapon, player].filter(func(path): return script_editor.call("get_unsaved_files").has(path))
	# This file has the name in its texts, which the rename previews as candidates.
	var rename := func() -> void:
		_rename(weapon_code, 2, 9, "aim_jitter")
		for apply: Button in _references_tree().get_parent().find_children("*", "Button", true, false).filter(func(b): return b.text == "Apply" and b.is_visible_in_tree()):
			apply.pressed.emit()

	player_code.insert_text("# note\n", 0, 0)
	rename.call()
	await _press(weapon_code, "ui_undo")
	_check(weapon_code.text == weapon_text and player_code.text == noted and files.call() == [weapon_text, noted] and unsaved.call().is_empty(), "Ctrl+Z in the declaring tab undoes a rename everywhere, the other tab's unsaved edit written")
	EditorInterface.edit_script(load(player))
	await _press(player_code, "ui_undo")
	_check(player_code.text == player_text and weapon_code.text == weapon_text and unsaved.call() == [player] and files.call() == [weapon_text, noted], "Ctrl+Z then in the other tab undoes its own edit before the rename, unsaved, and leaves the files")
	await _press(player_code, "ui_redo")
	_check(player_code.text == noted and unsaved.call().is_empty(), "Ctrl+Shift+Z there redoes its own edit")

	EditorInterface.edit_script(load(weapon))
	rename.call()
	await _press(weapon_code, "ui_undo")
	await _press(weapon_code, "ui_redo")
	_check(weapon_code.text == weapon_text.replace("jitter", "aim_jitter") and player_code.text == noted.replace("jitter", "aim_jitter") and files.call() == [weapon_code.text, player_code.text] and unsaved.call().is_empty(), "Ctrl+Shift+Z in a tab that the undo took the rename's edit off redoes it in every file, and the tabs are saved")
	await _press(weapon_code, "ui_undo")
	EditorInterface.edit_script(load(player))
	await _press(player_code, "ui_undo")
	_check(player_code.text == player_text and weapon_code.text == weapon_text and files.call() == [weapon_text, noted], "after a redo and an undo, Ctrl+Z in the other tab undoes its own edit too")

	EditorInterface.edit_script(load(weapon))
	rename.call()
	await _press(weapon_code, "ui_undo")
	weapon_code.insert_text("#", 3, 0)
	await _press(weapon_code, "ui_undo")
	await _press(weapon_code, "ui_redo")
	_check(weapon_code.text == weapon_text + "#" and player_code.text == player_text and files.call() == [weapon_text, player_text], "once the tab has a new edit, undone, Ctrl+Shift+Z redoes that edit and no rename")

	rename.call()
	player_code.insert_text("#", player_code.get_line_count() - 1, 0)
	await _press(weapon_code, "ui_undo")
	EditorInterface.edit_script(load(player))
	await _press(player_code, "ui_undo")
	await _press(player_code, "ui_redo")
	_check(player_code.text == player_text + "#" and files.call() == [weapon_text + "#", player_text + "#"] and unsaved.call().is_empty(), "in a tab edited after the rename, Ctrl+Z and then Ctrl+Shift+Z leave it as undoing the rename did, and the files too")
	_check_errors([], "the tabs' histories report nothing")

	for file in [weapon, player]:
		script_editor.close_file(file)
	for file in DirAccess.get_files_at(dir):
		DirAccess.remove_absolute(dir.path_join(file))
	DirAccess.remove_absolute(dir)


# Architecture §6.4: a scene that a scene file embeds is read as a scene of its
# own, so a rename finds the value it stores, and refuses, naming where the
# file holds that scene.
func _check_embedded_scene() -> void:
	var dir := "res://editor_embedded"
	var bomb := dir + "/bomb.pet"
	var spawner := dir + "/spawner.pet"
	var level := dir + "/level.tscn"
	DirAccess.make_dir_absolute(dir)
	_write(bomb, "extends Node2D\n\n@export pub var timer := 3.0\n")
	_write(spawner, "extends Node\n\n@export pub var bomb: PackedScene[Node2D]\n")
	var inner := Node2D.new()
	inner.name = "Bomb"
	inner.set_script(load(bomb))
	inner.set("timer", 1.0)
	var outer := Node.new()
	outer.name = "Level"
	outer.set_script(load(spawner))
	var packed := PackedScene.new()
	packed.pack(inner)
	outer.set("bomb", packed)
	var saved := PackedScene.new()
	saved.pack(outer)
	ResourceSaver.save(saved, level)
	inner.free()
	outer.free()
	EditorInterface.get_resource_filesystem().update_file(level)
	await get_tree().process_frame
	EditorInterface.edit_script(load(bomb))
	var code: CodeEdit = EditorInterface.get_script_editor().get_current_editor().get_base_editor()
	_rename(code, 2, 17, "fuse")
	var refused := _references_tree().get_root().get_child(0).get_text(0) if _references_tree().get_root().get_child_count() > 0 else ""
	_check(refused.begins_with(level + ": It is stored in the scene embedded in \"bomb\" of the root,") and code.text.contains("timer"), "a rename refuses a value that an embedded scene stores, naming the file, the node and the property: " + refused)
	_check_errors([], "an embedded scene reports nothing")
	EditorInterface.get_script_editor().close_file(bomb)
	for file in DirAccess.get_files_at(dir):
		DirAccess.remove_absolute(dir.path_join(file))
	DirAccess.remove_absolute(dir)
	_scanned()


# Architecture §2.3: before a rename rewrites a scene, an open scene that
# instances it is saved, and after, reloaded, so that it shows the scene as
# rewritten. The tab shown before shows again, a new scene without a path too.
# The rewritten scene is cached, and the saved scene has a node selected.
func _check_rename_open_scenes() -> void:
	var dir := "res://editor_rename_open"
	var unit := dir + "/unit.pet"
	var scene := dir + "/unit.tscn"
	var holder := dir + "/holder.tscn"
	DirAccess.make_dir_absolute(dir)
	_write(unit, "extends Node\n\n@export pub var stride := 1\n")
	_write(scene, '[gd_scene format=3]\n\n[ext_resource type="Script" path="%s" id="1"]\n\n[node name="Unit" type="Node"]\nscript = ExtResource("1")\nstride = 5\n' % unit)
	_write(holder, '[gd_scene format=3]\n\n[ext_resource type="PackedScene" path="%s" id="1"]\n\n[node name="Holder" type="Node"]\n\n[node name="Unit" parent="." instance=ExtResource("1")]\n' % scene)
	for file in [scene, holder]:
		EditorInterface.get_resource_filesystem().update_file(file)
	await get_tree().process_frame
	var _held: PackedScene = load(scene)
	EditorInterface.open_scene_from_path(holder)
	var holder_root := EditorInterface.get_edited_scene_root()
	var holder_id := holder_root.get_instance_id()
	var undo_redo := get_undo_redo()
	undo_redo.create_action("Describe holder")
	undo_redo.add_do_property(holder_root, "editor_description", "Kept")
	undo_redo.add_undo_property(holder_root, "editor_description", "")
	undo_redo.commit_action()
	EditorInterface.get_selection().add_node(holder_root.get_node("Unit"))
	await get_tree().process_frame
	var tabs: Node = EditorInterface.get_base_control().find_children("*", "EditorSceneTabs", true, false)[0]
	tabs.find_children("*", "TabBar", true, false)[0].find_children("*", "Button", false, false)[0].pressed.emit()
	await get_tree().process_frame
	EditorInterface.get_base_control().find_children("*", "Button", true, false).filter(func(b): return b.text == "2D Scene" and b.is_visible_in_tree())[0].pressed.emit()
	var unnamed := EditorInterface.get_edited_scene_root()
	await get_tree().process_frame
	EditorInterface.edit_script(load(unit))
	var code: CodeEdit = EditorInterface.get_script_editor().get_current_editor().get_base_editor()
	_rename(code, 2, 17, "pace")
	var apply: Button = _references_tree().get_parent().find_children("*", "Button", true, false).filter(func(b): return b.text == "Apply")[0]
	apply.pressed.emit()
	await get_tree().process_frame
	await get_tree().process_frame
	var holders: Array = EditorInterface.call("get_open_scene_roots").filter(func(r): return r.scene_file_path == holder)
	_check(FileAccess.get_file_as_string(scene).contains("\npace = 5\n") and not EditorInterface.call("get_unsaved_scenes").has(holder) and FileAccess.get_file_as_string(holder).contains("Kept") and holders.size() == 1 and holders[0].get_instance_id() != holder_id, "an open scene instancing a rewritten one is saved first and reloaded")
	_check(unnamed.scene_file_path.is_empty() and EditorInterface.get_edited_scene_root() == unnamed, "the tab shown before, a scene without a path, shows again")
	var instance := (load(scene) as PackedScene).instantiate(PackedScene.GEN_EDIT_STATE_INSTANCE)
	unnamed.add_child(instance)
	instance.owner = unnamed
	var renamed := code.text
	_rename(code, 2, 17, "stride")
	var refused := _references_tree().get_root().get_child(0).get_text(0) if _references_tree().get_root().get_child_count() > 0 else ""
	_check(refused.begins_with(unit + ": An open scene that has no file yet") and code.text == renamed, "a rename is refused while a scene without a file places the script: " + refused)
	instance.free()
	EditorInterface.close_scene()
	EditorInterface.open_scene_from_path(holder)
	EditorInterface.close_scene()
	code.undo()
	EditorInterface.get_script_editor().close_file(unit)
	for file in DirAccess.get_files_at(dir):
		DirAccess.remove_absolute(dir.path_join(file))
	DirAccess.remove_absolute(dir)
	_scanned()


# Architecture §2.3: a rename reloads each open scene that shows a scene it
# rewrote, also where Godot before 4.7 takes one reload a call (engine facts),
# and the tab shown before shows again, also where it is the last tab, which
# Godot before 4.7 leaves for the scene it reloaded.
func _check_rename_reloads() -> void:
	var dir := "res://editor_rename_reloads"
	var unit := dir + "/unit.pet"
	var scene := dir + "/unit.tscn"
	var holder := dir + "/holder.tscn"
	DirAccess.make_dir_absolute(dir)
	_write(unit, "extends Node\n\n@export pub var stride := 1\n")
	_write(scene, '[gd_scene format=3]\n\n[ext_resource type="Script" path="%s" id="1"]\n\n[node name="Unit" type="Node"]\nscript = ExtResource("1")\nstride = 5\n' % unit)
	_write(holder, '[gd_scene format=3]\n\n[ext_resource type="PackedScene" path="%s" id="1"]\n\n[node name="Holder" type="Node"]\n\n[node name="Unit" parent="." instance=ExtResource("1")]\n' % scene)
	for file in [scene, holder]:
		EditorInterface.get_resource_filesystem().update_file(file)
	await get_tree().process_frame
	for open in [scene, holder]:
		EditorInterface.open_scene_from_path(open)
		await get_tree().process_frame
	var plugin: Node = get_tree().root.find_children("*", "PetEditorPlugin", true, false)[0]
	plugin.call("_rename_declaration", 0, unit, "stride", "pace", [], [unit, scene], false, true)
	# Saving first changes tabs once a frame, and the scenes reload once a frame.
	for i in 10:
		await get_tree().process_frame
	var current := EditorInterface.get_edited_scene_root().scene_file_path
	_check(current == holder, "the tab shown before the rename, the last, shows after it: %s" % current)
	var shown := []
	for open in [holder, scene]:
		EditorInterface.open_scene_from_path(open)
		await get_tree().process_frame
		var root := EditorInterface.get_edited_scene_root()
		shown.append((root.get_node("Unit") if open == holder else root).get("pace"))
		EditorInterface.close_scene()
		await get_tree().process_frame
	_check(shown == [5, 5], "a rename reloads each open scene showing a scene it rewrote: %s" % [shown])
	for file in DirAccess.get_files_at(dir):
		DirAccess.remove_absolute(dir.path_join(file))
	DirAccess.remove_absolute(dir)
	_scanned()


# Architecture §2.3: undoing a rename that changed a script and a scene, once
# the open scene, saved first, no longer stores the value, would change the
# script alone, so it changes nothing and says why.
func _check_rename_undo_moved() -> void:
	var dir := "res://editor_undo_moved"
	var unit := dir + "/unit.pet"
	var scene := dir + "/unit.tscn"
	DirAccess.make_dir_absolute(dir)
	_write(unit, "extends Node\n\n@export pub var pace := 1\n")
	_write(scene, '[gd_scene format=3]\n\n[ext_resource type="Script" path="%s" id="1"]\n\n[node name="Unit" type="Node"]\nscript = ExtResource("1")\npace = 5\n' % unit)
	EditorInterface.get_resource_filesystem().update_file(scene)
	await get_tree().process_frame
	EditorInterface.open_scene_from_path(scene)
	await get_tree().process_frame
	var root := EditorInterface.get_edited_scene_root()
	get_undo_redo().create_action("Default pace")
	get_undo_redo().add_do_property(root, "pace", 1)
	get_undo_redo().add_undo_property(root, "pace", 5)
	get_undo_redo().commit_action()
	var plugin: Node = get_tree().root.find_children("*", "PetEditorPlugin", true, false)[0]
	plugin.call("_rename_declaration", 0, unit, "pace", "stride", [], [unit, scene], true, true)
	for i in 10:
		await get_tree().process_frame
	var told := _toasts().filter(func(t): return t.begins_with("Cannot rename it to \"stride\""))
	_check(FileAccess.get_file_as_string(unit).contains("var pace") and told == ["Cannot rename it to \"stride\": it would change %s, where it changed %s, %s." % [unit, unit, scene]], "an undo that would change fewer files than the rename did changes nothing, and says so: %s" % [told])
	EditorInterface.close_scene()
	await get_tree().process_frame
	for file in DirAccess.get_files_at(dir):
		DirAccess.remove_absolute(dir.path_join(file))
	DirAccess.remove_absolute(dir)
	_scanned()


# Architecture §2.3: a refactoring does not save a tab over its file changed
# on disk since the editor last read or wrote it. It changes nothing, and with
# unsaved changes in the tab, tells the file as a conflict (§6.5).
func _check_rename_unseen() -> void:
	var dir := "res://editor_unseen"
	var unit := dir + "/unit.pet"
	var user := dir + "/user.pet"
	DirAccess.make_dir_absolute(dir)
	_write(unit, "extends Node\n\npub var stride := 1\n")
	var user_text := "extends Node\n\nconst Unit = preload(\"unit.pet\")\n\nfunc f(unit: Unit) -> int:\n\treturn unit.stride\n"
	_write(user, user_text)
	EditorInterface.edit_script(load(unit))
	var code: CodeEdit = EditorInterface.get_script_editor().get_current_editor().get_base_editor()
	code.insert_text("# Unsaved.\n", code.get_line_count() - 1, 0)
	var text := code.text
	var changed := "# Changed elsewhere.\n" + FileAccess.get_file_as_string(unit)
	_write(unit, changed)
	_rename(code, 2, 9, "pace")
	var apply: Button = _references_tree().get_parent().find_children("*", "Button", true, false).filter(func(b): return b.text == "Apply")[0]
	apply.pressed.emit()
	await get_tree().process_frame
	var told := _toasts().filter(func(t): return t.contains(unit))
	_check(code.text == text and FileAccess.get_file_as_string(unit) == changed and FileAccess.get_file_as_string(user) == user_text and told == ["Godot has unsaved changes to %s, which changed on disk. Nothing was changed." % unit], "a rename does not save a tab over a change on disk it has not seen, and says so: %s" % [told])
	_check_errors([], "it reports nothing else")
	EditorInterface.get_script_editor().close_file(unit)
	for file in DirAccess.get_files_at(dir):
		DirAccess.remove_absolute(dir.path_join(file))
	DirAccess.remove_absolute(dir)
	_scanned()


func _toasts() -> Array:
	return EditorInterface.get_editor_toaster().find_children("*", "Label", true, false).map(func(l): return l.text)


# Architecture §2.3: an open scene showing the renamed one, which cannot be
# saved first, as a read-only file, stops the rename, which then changes
# nothing; the scene keeps its unsaved change.
func _check_rename_unsaveable() -> void:
	var dir := "res://editor_rename_unsaveable"
	var unit := dir + "/unit.pet"
	var scene := dir + "/unit.tscn"
	var holder := dir + "/holder.tscn"
	DirAccess.make_dir_absolute(dir)
	_write(unit, "extends Node\n\n@export pub var stride := 1\n")
	_write(scene, '[gd_scene format=3]\n\n[ext_resource type="Script" path="%s" id="1"]\n\n[node name="Unit" type="Node"]\nscript = ExtResource("1")\nstride = 5\n' % unit)
	_write(holder, '[gd_scene format=3]\n\n[ext_resource type="PackedScene" path="%s" id="1"]\n\n[node name="Holder" type="Node"]\n\n[node name="Unit" parent="." instance=ExtResource("1")]\n' % scene)
	for file in [scene, holder]:
		EditorInterface.get_resource_filesystem().update_file(file)
	# update_file() does nothing while the editor scans (editor/file_system/editor_file_system.cpp:1886-1891, 2410-2414; ed1daf0).
	_scanned()
	await get_tree().process_frame
	EditorInterface.open_scene_from_path(holder)
	var holder_root := EditorInterface.get_edited_scene_root()
	var undo_redo := get_undo_redo()
	undo_redo.create_action("Describe holder")
	undo_redo.add_do_property(holder_root, "editor_description", "Kept")
	undo_redo.add_undo_property(holder_root, "editor_description", "")
	undo_redo.commit_action()
	var mode := FileAccess.get_unix_permissions(holder)
	FileAccess.set_unix_permissions(holder, FileAccess.UNIX_READ_OWNER)
	FileAccess.set_read_only_attribute(holder, true)
	OS.set_use_file_access_save_and_swap(false)
	var scene_text := FileAccess.get_file_as_string(scene)
	EditorInterface.edit_script(load(unit))
	var code: CodeEdit = EditorInterface.get_script_editor().get_current_editor().get_base_editor()
	var text := code.text
	_rename(code, 2, 17, "pace")
	var apply: Button = _references_tree().get_parent().find_children("*", "Button", true, false).filter(func(b): return b.text == "Apply")[0]
	apply.pressed.emit()
	await get_tree().process_frame
	await get_tree().process_frame
	_check(code.text == text and FileAccess.get_file_as_string(scene) == scene_text and EditorInterface.call("get_unsaved_scenes").has(holder) and EditorInterface.get_edited_scene_root() == holder_root and holder_root.editor_description == "Kept", "a rename that cannot save an open scene first changes nothing, and the scene keeps its change")
	_check_errors(["Cannot save file '%s'." % holder], "it reports the scene")
	# The editor's dialog that the scene was not saved, which takes the focus.
	for dialog: AcceptDialog in get_tree().root.find_children("*", "AcceptDialog", true, false):
		if dialog.visible:
			dialog.hide()
	OS.set_use_file_access_save_and_swap(true)
	FileAccess.set_read_only_attribute(holder, false)
	FileAccess.set_unix_permissions(holder, mode)
	undo_redo.get_history_undo_redo(undo_redo.get_object_history_id(holder_root)).undo()
	EditorInterface.close_scene()
	EditorInterface.get_script_editor().close_file(unit)
	for file in DirAccess.get_files_at(dir):
		DirAccess.remove_absolute(dir.path_join(file))
	DirAccess.remove_absolute(dir)
	_scanned()


# Apply, pressed while the panel shows a rename refused after a preview,
# changes nothing: its check boxes are the preview's, not the refused rename's.
func _check_rename_hidden_apply() -> void:
	var dir := "res://editor_rename_hidden"
	var unit := dir + "/unit.pet"
	var scene := dir + "/unit.tscn"
	DirAccess.make_dir_absolute(dir)
	_write(unit, "extends Node\n\n@export pub var stride := 1\n")
	_write(scene, '[gd_scene format=3]\n\n[ext_resource type="Script" path="%s" id="1"]\n\n[node name="Unit" type="Node"]\nscript = ExtResource("1")\nstride = 5\n' % unit)
	_scanned()
	await get_tree().process_frame
	EditorInterface.edit_script(load(unit))
	var code: CodeEdit = EditorInterface.get_script_editor().get_current_editor().get_base_editor()
	var text := code.text
	var scene_text := FileAccess.get_file_as_string(scene)
	_rename(code, 2, 17, "pace")
	var apply: Button = _references_tree().get_parent().find_children("*", "Button", true, false).filter(func(b): return b.text == "Apply")[0]
	var previewed := apply.is_visible_in_tree()
	_rename(code, 2, 17, "1pace")
	apply.pressed.emit()
	await get_tree().process_frame
	_check(previewed and not apply.is_visible_in_tree() and code.text == text and FileAccess.get_file_as_string(scene) == scene_text, "Apply pressed while a refused rename shows changes nothing")
	_check_errors([], "it reports nothing")
	EditorInterface.get_script_editor().close_file(unit)
	for file in DirAccess.get_files_at(dir):
		DirAccess.remove_absolute(dir.path_join(file))
	DirAccess.remove_absolute(dir)
	_scanned()

# The warnings the engine reports while it is added.
class WarningLog extends Logger:
	var warnings: Array[String] = []

	func _log_error(_function: String, _file: String, _line: int, code: String, rationale: String, _editor_notify: bool, error_type: int, _script_backtraces: Array[ScriptBacktrace]) -> void:
		if error_type == ERROR_TYPE_WARNING:
			warnings.append(code if rationale.is_empty() else rationale)


# Architecture §2.3: a rename reads a loaded resource that stores the member
# again against the scripts' new texts, so that Ctrl+S keeps the value.
# Finding references after it lists what it changed, so it warns of nothing.
# The resource, edited, is saved first, which moves its lines; the rename still
# applies at once.
func _check_rename_loaded() -> void:
	var dir := "res://editor_rename_loaded"
	var weapon := dir + "/weapon.pet"
	var user := dir + "/user.pet"
	var blaster := dir + "/blaster.tres"
	var scene := dir + "/arena.tscn"
	DirAccess.make_dir_absolute(dir)
	_write(weapon, "extends Resource\n\n@export pub var spread := 0.0\n")
	_write(user, "extends Node\n\nconst Weapon = preload(\"weapon.pet\")\n\n@export pub var weapon: Weapon\n\n\nfunc aim() -> float:\n\treturn weapon.spread\n")
	_write(blaster, '[gd_resource type="Resource" format=3]\n\n[ext_resource type="Script" path="%s" id="1"]\n\n[resource]\n\nscript = ExtResource("1")\nspread = 1.0\n' % weapon)
	_write(scene, '[gd_scene format=3]\n\n[ext_resource type="Script" path="%s" id="1"]\n[ext_resource type="Resource" path="%s" id="2"]\n\n[node name="Arena" type="Node"]\nscript = ExtResource("1")\nweapon = ExtResource("2")\n' % [user, blaster])
	for file in [weapon, user, blaster, scene]:
		EditorInterface.get_resource_filesystem().update_file(file)
	await get_tree().process_frame
	EditorInterface.open_scene_from_path(scene)
	var edited: Resource = load(blaster)
	edited.set("spread", 2.0)
	EditorInterface.call("set_object_edited", edited, true)
	EditorInterface.edit_script(load(user))
	var code: CodeEdit = EditorInterface.get_script_editor().get_current_editor().get_base_editor()
	var log := WarningLog.new()
	OS.add_logger(log)
	_rename(code, 8, 16, "shot_spread")
	var apply: Button = _references_tree().get_parent().find_children("*", "Button", true, false).filter(func(b): return b.text == "Apply")[0]
	apply.pressed.emit()
	await get_tree().process_frame
	OS.remove_logger(log)
	_check(log.warnings.is_empty(), "a rename warns of nothing when it changed what finding references lists after it: %s" % [log.warnings])
	var value = load(blaster).get("shot_spread")
	EditorInterface.save_scene()
	_check(value == 2.0 and FileAccess.get_file_as_string(blaster).contains("\nshot_spread = 2.0\n") and FileAccess.get_file_as_string(weapon).contains("shot_spread"), "a loaded resource holds its value under the new name, which saving keeps: %s %s" % [value, FileAccess.get_file_as_string(blaster).c_escape()])
	EditorInterface.close_scene()
	EditorInterface.get_script_editor().close_file(user)
	for file in DirAccess.get_files_at(dir):
		DirAccess.remove_absolute(dir.path_join(file))
	DirAccess.remove_absolute(dir)
	_scanned()


# Architecture §2.3: a refactoring writes the files it changes all or none.
# One that cannot be written, after the scripts in the order of paths, leaves
# the others as they were, and the tab. Saved safely, as the editor saves by
# default, the write would fail only after a second of retries.
func _check_rename_transaction() -> void:
	var dir := "res://editor_transaction"
	var unit := dir + "/unit.pet"
	var user := dir + "/user.pet"
	var scenes := [dir + "/a.tscn", dir + "/z.tscn"]
	DirAccess.make_dir_absolute(dir)
	_write(unit, "extends Node\n\n@export pub var stride := 1\n")
	var user_text := "extends Node\n\nconst Unit = preload(\"unit.pet\")\n\nfunc f(unit: Unit) -> int:\n\treturn unit.stride\n"
	_write(user, user_text)
	for scene in scenes:
		_write(scene, '[gd_scene format=3]\n\n[ext_resource type="Script" path="%s" id="1"]\n\n[node name="Unit" type="Node"]\nscript = ExtResource("1")\nstride = 5\n' % unit)
		EditorInterface.get_resource_filesystem().update_file(scene)
	await get_tree().process_frame
	var scene_text := FileAccess.get_file_as_string(scenes[0])
	# Linux has no read-only attribute, and Windows no permissions, so the file
	# loses both (drivers/unix/file_access_unix.cpp:488-506,
	# drivers/windows/file_access_windows.cpp:529-535; ed1daf0). The mode of
	# a file with the attribute cannot change on macOS.
	var mode := FileAccess.get_unix_permissions(scenes[1])
	FileAccess.set_unix_permissions(scenes[1], FileAccess.UNIX_READ_OWNER)
	FileAccess.set_read_only_attribute(scenes[1], true)
	OS.set_use_file_access_save_and_swap(false)
	EditorInterface.edit_script(load(unit))
	var code: CodeEdit = EditorInterface.get_script_editor().get_current_editor().get_base_editor()
	var text := code.text
	_rename(code, 2, 17, "pace")
	var apply: Button = _references_tree().get_parent().find_children("*", "Button", true, false).filter(func(b): return b.text == "Apply")[0]
	apply.pressed.emit()
	var unchanged := FileAccess.get_file_as_string(scenes[0]) == scene_text and FileAccess.get_file_as_string(unit) == text and FileAccess.get_file_as_string(user) == user_text
	_check(unchanged and code.text == text and not EditorInterface.get_script_editor().call("get_unsaved_files").has(unit), "a rename that cannot write one file changes no file and no tab")
	_check_errors(["Cannot write %s." % scenes[1]], "it reports the file")
	OS.set_use_file_access_save_and_swap(true)
	FileAccess.set_read_only_attribute(scenes[1], false)
	FileAccess.set_unix_permissions(scenes[1], mode)
	EditorInterface.get_script_editor().close_file(unit)
	for file in DirAccess.get_files_at(dir):
		DirAccess.remove_absolute(dir.path_join(file))
	DirAccess.remove_absolute(dir)
	_scanned()


# Spec §13.2 in the editor. Alt+Enter lists the fixes of
# the caret's line. A fix in the script is one step of its undo, and so is
# fixing all of a kind, which leaves the other kinds. A fix that changes
# another script, closed, writes it, found again where it is now, and keeps
# the tab. Opened, that script shows it, and Ctrl+Z there undoes it, in its
# tab alone.
func _check_quick_fixes() -> void:
	var dir := "res://editor_fixes"
	var target := dir + "/target.pet"
	var user := dir + "/user.pet"
	DirAccess.make_dir_absolute(dir)
	var target_text := "extends Node\n\nvar speed := 1.0\n"
	_write(target, target_text)
	_write(user, "extends Node\n\nconst Target = preload(\"target.pet\")\n\nfunc f(t: Target, hp: int, tag: String) -> bool:\n\tprint(t != null)\n\tif hp:\n\t\treturn not tag\n\treturn t.speed > 0.0\n")
	EditorInterface.edit_script(load(user))
	var code: CodeEdit = EditorInterface.get_script_editor().get_current_editor().get_base_editor()
	var text := code.text
	var fixed := text.replace("if hp:", "if hp != 0:")

	var list := _quick_fixes(code, 6)
	_choose(list, 0)
	_check(code.text == fixed, "the first fix listed is that of the error at the caret")
	code.undo()
	_check(code.text == text, "one undo in the script restores it")

	list = _quick_fixes(code, 6)
	_choose(list, list.item_count - 1)
	_check(code.text == fixed.replace("not tag", "tag == \"\""), "fixing all of a kind applies its fixes in the script and no others")
	code.undo()
	_check(code.text == text, "one undo restores it")

	# The analysis keeps the check of user.pet while the declarations of
	# target.pet stay the same, though they move.
	var moved := target_text.replace("\n\n", "\n\n# Moved down.\n")
	_write(target, moved)
	list = _quick_fixes(code, 8)
	_check(list.item_count == 1, "a kind with one fix in the script has no item to fix all")
	_choose(list, 0)
	var made_pub := moved.replace("var", "pub var")
	_check(FileAccess.get_file_as_string(target) == made_pub and code.text == text and EditorInterface.get_script_editor().get_current_editor().get_base_editor() == code, "a fix in another script writes it where its text is now, and keeps the tab")
	EditorInterface.edit_script(load(target))
	var target_code: CodeEdit = EditorInterface.get_script_editor().get_current_editor().get_base_editor()
	_check(target_code.text == made_pub, "opened, that script shows the fix")
	await _press(target_code, "ui_undo")
	_check(target_code.text == moved and FileAccess.get_file_as_string(target) == made_pub, "Ctrl+Z in that script undoes it, which changes that script alone")

	# A hint has its fix too (spec §7.3).
	var hinted := dir + "/hinted.pet"
	_write(hinted, "extends Node\n\nfunc f() -> Node:\n\treturn $\"/root/Registered\"\n")
	EditorInterface.edit_script(load(hinted))
	var hinted_code: CodeEdit = EditorInterface.get_script_editor().get_current_editor().get_base_editor()
	list = _quick_fixes(hinted_code, 3)
	var listed := list.get_item_text(0) if list.item_count == 1 else str(list.item_count)
	_choose(list, 0)
	_check(listed == "Write Registered" and hinted_code.text == "extends Node\n\nfunc f() -> Node:\n\treturn Registered\n", "the hint on a literal path from the root to an autoload lists its fix, which writes the autoload's name: " + listed)
	_check_errors([], "quick fixes report nothing")

	for file in [user, target, hinted]:
		EditorInterface.get_script_editor().close_file(file)
	for file in DirAccess.get_files_at(dir):
		DirAccess.remove_absolute(dir.path_join(file))
	DirAccess.remove_absolute(dir)


# Architecture §2.1: every check in the editor reads the unsaved texts of the
# open scripts. The script editor shows a scene's error in a script at its
# line there, with its fix. A call to a function added
# to another open script has no error and no fix.
func _check_unsaved_texts() -> void:
	var dir := "res://editor_unsaved"
	var hud := dir + "/hud.pet"
	var target := dir + "/target.pet"
	var user := dir + "/user.pet"
	DirAccess.make_dir_absolute(dir)
	_write(hud, "extends Node\n\nfunc f() -> void:\n\tprint($Score)\n")
	_write(dir + "/menu.tscn", '[gd_scene format=3]\n\n[ext_resource type="Script" path="%s" id="1"]\n\n[node name="Menu" type="Node"]\nscript = ExtResource("1")\n\n[node name="Score" type="Label" parent="."]\n' % hud)
	_write(dir + "/main.tscn", '[gd_scene format=3]\n\n[ext_resource type="Script" path="%s" id="1"]\n\n[node name="Main" type="Node"]\n\n[node name="HUD" type="Node" parent="."]\nscript = ExtResource("1")\n' % hud)
	# Used, so that it must have the node (spec §7.2).
	_write(dir + "/game.pet", "extends Node\n\nconst MAIN = preload(\"main.tscn\")\n")
	_write(target, "extends Node\n")
	_write(user, "extends Node\n\nconst Target = preload(\"target.pet\")\n\nfunc f(t: Target) -> void:\n\tt.heal()\n")
	for scene in ["menu.tscn", "main.tscn"]:
		EditorInterface.get_resource_filesystem().update_file(dir.path_join(scene))
	await get_tree().process_frame
	var script_editor := EditorInterface.get_script_editor()
	EditorInterface.edit_script(load(hud))
	var code: CodeEdit = script_editor.get_current_editor().get_base_editor()
	code.insert_text("# Moved down.\n", 0, 0)
	var listed := _listed_errors(code)
	_check(RegEx.create_from_string("Line 5:\\s*res://editor_unsaved/main.tscn: HUD has no node").search(listed) != null, "a scene's error in a script is at its line in the unsaved text: " + listed)
	code.undo()
	var fixes := _quick_fixes(code, 3)
	_check(fixes.item_count == 1 and fixes.get_item_text(0) == 'Write get_node_or_null("Score")', "a scene's error in a script lists its fix there")
	fixes.hide()
	EditorInterface.edit_script(load(target))
	var other: CodeEdit = script_editor.get_current_editor().get_base_editor()
	other.insert_text("\npub func heal() -> void:\n\tpass\n", 1, 0)
	EditorInterface.edit_script(load(user))
	code = script_editor.get_current_editor().get_base_editor()
	listed = _listed_errors(code)
	_check(not listed.contains("heal") and _quick_fixes(code, 5).item_count == 0, "a call to a function added to another open script, unsaved, has no error and no fix: " + listed)
	other.undo()
	_check_errors([], "reading unsaved texts reports nothing")
	for file in [hud, target, user]:
		script_editor.close_file(file)
	for file in DirAccess.get_files_at(dir):
		DirAccess.remove_absolute(dir.path_join(file))
	DirAccess.remove_absolute(dir)
	_scanned()


# The errors and warnings the script editor lists once it checks the script.
func _listed_errors(code: CodeEdit) -> String:
	code.get_parent().emit_signal("validate_script")
	return _shown_errors()


# The errors and warnings the script editor lists for the current tab.
func _shown_errors() -> String:
	var listed := ""
	for label: RichTextLabel in EditorInterface.get_script_editor().get_current_editor().find_children("*", "RichTextLabel", true, false):
		listed += label.get_parsed_text() + "\n"
	return listed


# Spec §13.2: an entry of the References panel in a file changed since the
# search is found again, and choosing it goes to where it is now.
# Selecting it is what a click does
# (scene/gui/tree.cpp:3006-3074; ed1daf0).
func _check_stale_reference() -> void:
	var dir := "res://editor_stale"
	var target := dir + "/target.pet"
	var user := dir + "/user.pet"
	DirAccess.make_dir_absolute(dir)
	_write(target, "extends Node\n\npub func boost() -> void:\n\tpass\n")
	_write(user, "extends Node\n\nconst Target = preload(\"target.pet\")\n\nfunc f(t: Target) -> void:\n\tt.boost()\n")
	var script_editor := EditorInterface.get_script_editor()
	EditorInterface.set_main_screen_editor("Script")
	EditorInterface.edit_script(load(user))
	var code: CodeEdit = script_editor.get_current_editor().get_base_editor()
	code.set_caret_line(5)
	code.set_caret_column(4)
	code.grab_focus()
	var key := InputEventKey.new()
	key.keycode = KEY_F12
	key.shift_pressed = true
	key.alt_pressed = true
	key.pressed = true
	get_viewport().push_input(key)
	code.insert_text("\n\n", 5, 0)
	var call: TreeItem = null
	for file in _references_tree().get_root().get_children():
		if file.get_text(0) == user:
			call = file.get_child(0)
	_check(call != null, "the References panel lists the call")
	if call:
		_references_tree().set_selected(call, 0)
		_check(is_instance_valid(call), "the panel is not filled again while the Tree selects an item, which it walks after")
		await get_tree().process_frame
		_check(script_editor.get_current_editor().get_base_editor() == code and code.get_caret_line() == 7, "choosing a reference in a file changed since goes to where it is now")
	code.undo()
	_check_errors([], "finding a reference again reports nothing")
	for file in [target, user]:
		script_editor.close_file(file)
	for file in DirAccess.get_files_at(dir):
		DirAccess.remove_absolute(dir.path_join(file))
	DirAccess.remove_absolute(dir)
	_scanned()


# The shortcuts of this language leave the keys of another language's tab to
# the script editor, which renames on F2 from Godot 4.8. Last, as its rename
# panel stays open.
func _check_other_scripts_keys() -> void:
	var path := "res://editor_keys.gd"
	_write(path, "extends Node\n\n\nfunc f() -> void:\n\tf()\n")
	EditorInterface.edit_script(load(path))
	var code: CodeEdit = EditorInterface.get_script_editor().get_current_editor().get_base_editor()
	code.set_caret_line(4)
	code.set_caret_column(1)
	code.grab_focus()
	var panels := func() -> int: return EditorInterface.get_base_control().find_children("*", "FindInFilesResultsPanel", true, false).size()
	var before: int = panels.call()
	var key := InputEventKey.new()
	key.keycode = KEY_F2
	key.pressed = true
	get_viewport().push_input(key)
	if Engine.get_version_info().minor >= 8:
		_check(panels.call() == before + 1, "F2 in a GDScript tab renames with the script editor")
	else:
		_check(not get_viewport().is_input_handled(), "F2 in a GDScript tab is left to the script editor")


# Godot 4.8's built-in action ui_toggle_fullscreen takes Alt+Enter, the quick
# fix's key, at the root window before any plugin sees the key
# (docs/engine-facts.md). While a key of the quick fix goes to a tab of this
# language, the action lacks the events that match the key, and has them
# back, in their order, once the frame ends. A GDScript tab keeps them, as do
# the action's other keys and a key that the rebound quick fix does not take.
# Whether the editor's window then changes its mode needs a window, not this
# headless editor.
func _check_quick_fix_fullscreen() -> void:
	var action := "ui_toggle_fullscreen"
	var original := InputMap.action_get_events(action)
	var f11 := InputEventKey.new()
	f11.keycode = KEY_F11
	InputMap.action_add_event(action, f11)
	var quick_fix: Shortcut = EditorInterface.get_editor_settings().get_shortcut("petrichor/quick_fix")
	var bound := quick_fix.events
	var during := []
	var changed_during := [null]
	# The tab the key is for, and whether it had the focus as the key came.
	var target: Array[CodeEdit] = [null]
	var focused := []
	var record := func(event: InputEvent) -> void:
		if event is InputEventKey and event.pressed:
			during.append(PackedStringArray(InputMap.action_get_events(action).map(func(e: InputEvent) -> String: return e.as_text())))
			focused.append(target[0].has_focus())
			if changed_during[0] != null:
				InputMap.action_add_event(action, changed_during[0])
				changed_during[0] = null
	get_tree().root.window_input.connect(record)
	var listed := func() -> PackedStringArray:
		return PackedStringArray(InputMap.action_get_events(action).map(func(e: InputEvent) -> String: return e.as_text()))
	# Another check's panel can take the focus a frame after the tab shows.
	var press := func(code: CodeEdit, keycode: Key, alt: bool, shift: bool, ctrl: bool) -> void:
		code.grab_focus()
		await get_tree().process_frame
		code.grab_focus()
		target[0] = code
		during.clear()
		focused.clear()
		for pressed in [true, false]:
			var key := InputEventKey.new()
			key.keycode = keycode
			key.physical_keycode = keycode
			key.alt_pressed = alt
			key.shift_pressed = shift
			key.ctrl_pressed = ctrl
			key.pressed = pressed
			Input.parse_input_event(key)
		await get_tree().process_frame
		await get_tree().process_frame
		for list in get_tree().root.find_children("QuickFixes", "PopupMenu", true, false):
			list.hide()
	# The action's events as this platform binds them, with F11 after them:
	# macOS has Ctrl+Command+F before Alt+Enter, which it names Option+Enter
	# (core/input/input_map.cpp:890-897, core/os/keyboard.cpp:67-73; 6b1d992).
	var alt_enter := InputEventKey.new()
	alt_enter.keycode = KEY_ENTER
	alt_enter.alt_pressed = true
	var whole := PackedStringArray(original.map(func(e: InputEvent) -> String: return e.as_text()))
	whole.append(f11.as_text())
	var lacking := PackedStringArray(Array(whole).filter(func(text: String) -> bool: return text != alt_enter.as_text()))

	var pet_path := "res://editor_fullscreen.pet"
	var gd_path := "res://editor_fullscreen.gd"
	_write(pet_path, "extends Node


func f() -> void:
	pass
")
	_write(gd_path, "extends Node


func f() -> void:
	pass
")
	_check(listed.call() == whole and whole.has(alt_enter.as_text()), "the action has Alt+Enter and the F11 added to it: %s" % [listed.call()])
	EditorInterface.edit_script(load(pet_path))
	var pet_code: CodeEdit = EditorInterface.get_script_editor().get_current_editor().get_base_editor()
	await press.call(pet_code, KEY_ENTER, true, false, false)
	_check(focused == [true], "the tab has the focus as Alt+Enter comes: %s" % [focused])
	_check(during == [lacking], "while Alt+Enter goes to a tab of this language, the action lacks it and keeps its other events: %s" % [during])
	_check(listed.call() == whole, "after the frame the action has its events back, in their order: %s" % [listed.call()])
	await press.call(pet_code, KEY_F11, false, false, false)
	_check(during == [whole], "F11 in that tab leaves the action whole: %s" % [during])

	EditorInterface.edit_script(load(gd_path))
	var gd_code: CodeEdit = EditorInterface.get_script_editor().get_current_editor().get_base_editor()
	await press.call(gd_code, KEY_ENTER, true, false, false)
	_check(focused == [true] and during == [whole], "Alt+Enter in a GDScript tab, which has the focus, leaves the action whole: %s %s" % [focused, during])

	EditorInterface.edit_script(load(pet_path))
	var ctrl_enter := InputEventKey.new()
	ctrl_enter.keycode = KEY_ENTER
	ctrl_enter.ctrl_pressed = true
	quick_fix.events = [ctrl_enter]
	await press.call(pet_code, KEY_ENTER, true, false, false)
	_check(during == [whole], "with the quick fix bound to Ctrl+Enter, Alt+Enter leaves the action whole: %s" % [during])
	await press.call(pet_code, KEY_ENTER, false, false, true)
	_check(during == [whole], "and Ctrl+Enter, which Alt+Enter does not match, too: %s" % [during])
	var alt_shift_enter := InputEventKey.new()
	alt_shift_enter.keycode = KEY_ENTER
	alt_shift_enter.alt_pressed = true
	alt_shift_enter.shift_pressed = true
	quick_fix.events = [alt_shift_enter]
	await press.call(pet_code, KEY_ENTER, true, true, false)
	_check(during == [lacking], "with the quick fix bound to Alt+Shift+Enter, which Alt+Enter matches, the action lacks Alt+Enter while it goes to the tab: %s" % [during])
	quick_fix.events = bound

	var f12 := InputEventKey.new()
	f12.keycode = KEY_F12
	changed_during[0] = f12
	await press.call(pet_code, KEY_ENTER, true, false, false)
	_check(listed.call() == lacking + PackedStringArray([f12.as_text()]), "an action changed while Alt+Enter was out is left as changed: %s" % [listed.call()])

	get_tree().root.window_input.disconnect(record)
	InputMap.action_erase_events(action)
	for event in original:
		InputMap.action_add_event(action, event)
	for path in [pet_path, gd_path]:
		EditorInterface.get_script_editor().close_file(path)
		for file in [path, path + ".uid", "res://.godot/petrichor/editor_fullscreen.petc"]:
			DirAccess.remove_absolute(file)
	_scanned()


# A tab shown again checks its script again when the
# project changed while it was hidden, here by a scene edit on the 2D screen.
func _check_shown_again() -> void:
	var script_path := "res://editor_shown.pet"
	var scene_path := "res://editor_shown.tscn"
	_write(script_path, "extends Node\n\n@onready var label: Label = $Label\n")
	_write(scene_path, '[gd_scene format=3]\n\n[ext_resource type="Script" path="%s" id="1"]\n\n[node name="Shown" type="Node"]\nscript = ExtResource("1")\n' % script_path)
	EditorInterface.open_scene_from_path(scene_path)
	await get_tree().process_frame
	var root := EditorInterface.get_edited_scene_root()
	EditorInterface.set_main_screen_editor("Script")
	EditorInterface.edit_script(load(script_path))
	var code: CodeEdit = EditorInterface.get_script_editor().get_current_editor().get_base_editor()
	_check(_listed_errors(code).contains('has no node at "Label"'), "the tab lists the node that the scene lacks")
	EditorInterface.set_main_screen_editor("2D")
	var plugin: Node = get_tree().root.find_children("*", "PetEditorPlugin", true, false)[0]
	var marks: Timer = plugin.get_children().filter(func(c): return c is Timer)[0]
	marks.wait_time = 0.05
	var label := Label.new()
	label.name = "Label"
	var undo_redo := get_undo_redo()
	undo_redo.create_action("Add Label")
	undo_redo.add_do_method(root, "add_child", label)
	undo_redo.add_do_property(label, "owner", root)
	undo_redo.add_do_reference(label)
	undo_redo.add_undo_method(root, "remove_child", label)
	undo_redo.commit_action()
	await marks.timeout
	EditorInterface.set_main_screen_editor("Script")
	await get_tree().process_frame
	_check(not _shown_errors().contains('has no node at "Label"'), "shown again after the scene gained the node, the tab no longer lists it")
	undo_redo.get_history_undo_redo(undo_redo.get_object_history_id(root)).undo()
	EditorInterface.close_scene()
	EditorInterface.get_script_editor().close_file(script_path)
	for file in [script_path, script_path + ".uid", scene_path, "res://.godot/petrichor/editor_shown.petc"]:
		DirAccess.remove_absolute(file)
	_scanned()


# Spec §13.3: renaming or moving a node in the scene dock writes the paths to
# it anew in the scripts, as a refactoring changes them: in an open one's tab,
# and written when it changes more than that. The change joins the action's
# step in the scene's history, and the Output panel lists it. It undoes
# there, as the undo probe of 768bec5 did.
func _check_node_moves() -> void:
	var dir := "res://editor_moves"
	var root_script := dir + "/root.pet"
	var gun_script := dir + "/gun.pet"
	var scene := dir + "/moves.tscn"
	DirAccess.make_dir_absolute(dir)
	_write(root_script, "extends Node2D\n\n@onready var sprite: Node2D = $Sprite\n@onready var gun: Node2D = $Gun\n")
	var gun_text := "extends Node2D\n\n@onready var hud: Node = $\"../HUD\"\n"
	_write(gun_script, gun_text)
	_write(scene, '[gd_scene format=3]\n\n[ext_resource type="Script" path="%s" id="1"]\n[ext_resource type="Script" path="%s" id="2"]\n\n[node name="Moves" type="Node2D"]\nscript = ExtResource("1")\n\n[node name="Sprite" type="Node2D" parent="."]\n\n[node name="Hand" type="Node2D" parent="."]\n\n[node name="Gun" type="Node2D" parent="."]\nscript = ExtResource("2")\n\n[node name="HUD" type="Node" parent="."]\n' % [root_script, gun_script])
	_scanned()
	EditorInterface.open_scene_from_path(scene)
	await get_tree().process_frame
	var root := EditorInterface.get_edited_scene_root()
	EditorInterface.edit_script(load(root_script))
	var script_editor := EditorInterface.get_script_editor()
	var code: CodeEdit = script_editor.get_current_editor().get_base_editor()
	var text := code.text
	var renamed := text.replace("$Sprite", "$Body")
	var undo := get_undo_redo()
	var history := undo.get_history_undo_redo(undo.get_object_history_id(root))
	var printed := Printed.new()
	OS.add_logger(printed)
	var dock: Node = EditorInterface.get_base_control().find_children("*", "SceneTreeDock", true, false)[0]
	var scene_tree_editor: Node = dock.get_tree_editor()
	var tree: Tree = scene_tree_editor.find_children("*", "Tree", true, false)[0]

	# As typing a new name in the dock's tree does.
	var steps := history.get_history_count()
	tree.set_selected(_find_item(tree.get_root(), root.get_node("Sprite")), 0)
	tree.edit_selected(true)
	var line_edit: LineEdit = tree.find_children("*", "LineEdit", true, false)[0]
	line_edit.text = "Body"
	line_edit.text_submitted.emit("Body")
	await get_tree().process_frame
	_check(code.text == renamed and history.get_history_count() == steps + 1, "renaming a node renames it in the open script, in the rename's step")
	_check(printed.lines.has("%s:3 $Sprite → $Body" % root_script), "the Output panel lists the change: %s" % [printed.lines])
	await _scene_step(history.undo)
	_check(root.has_node("Sprite") and code.text == text, "one undo in the scene's history restores the node and the script")
	await _scene_step(history.redo)
	_check(root.has_node("Body") and code.text == renamed, "one redo renames both again")

	# As dropping the node on another in the dock does. The drop gives the
	# path to the parent in Godot 4.7, and the parent itself since 4.8
	# (editor/scene/scene_tree_editor.cpp:2146, ed1daf0; 2293, c51ff06e8).
	steps = history.get_history_count()
	EditorInterface.get_selection().clear()
	EditorInterface.get_selection().add_node(root.get_node("Gun"))
	var to_parent: Variant = root.get_node("Hand")
	if scene_tree_editor.get_signal_list().any(func(s): return s.name == "nodes_rearranged" and s.args[1].type == TYPE_NODE_PATH):
		to_parent = to_parent.get_path()
	scene_tree_editor.nodes_rearranged.emit([root.get_node("Gun").get_path()], to_parent, 0)
	await get_tree().process_frame
	_check(code.text == renamed.replace("$Gun", "$Hand/Gun") and history.get_history_count() == steps + 1, "moving a node writes the path to it anew, in the move's step")
	EditorInterface.edit_script(load(gun_script))
	var gun_code: CodeEdit = script_editor.get_current_editor().get_base_editor()
	_check(gun_code.text == gun_text.replace("../HUD", "../../HUD") and FileAccess.get_file_as_string(gun_script) == gun_code.text, "a closed script is written with the path from the node moved")
	await _scene_step(history.undo)
	_check(root.get_node("Gun").get_parent() == root and code.text == renamed and gun_code.text == gun_text, "one undo restores the node and both scripts")
	await _scene_step(history.undo)

	# As Reparent to New Node builds its step, which adds the parent; undoing
	# it removes the parent (editor/docks/scene_tree_dock.cpp:3223-3274; ed1daf0).
	var gun := root.get_node("Gun")
	var holder := Node2D.new()
	holder.name = "Holder"
	undo.create_action("Reparent to New Node", UndoRedo.MERGE_DISABLE, root)
	undo.add_do_method(root, "add_child", holder, true)
	undo.add_do_method(holder, "set_owner", root)
	undo.add_do_reference(holder)
	undo.add_do_method(root, "remove_child", gun)
	undo.add_do_method(holder, "add_child", gun, true)
	undo.add_do_method(gun, "set_owner", root)
	undo.add_undo_method(holder, "remove_child", gun)
	undo.add_undo_method(root, "add_child", gun, true)
	undo.add_undo_method(gun, "set_owner", root)
	undo.add_undo_method(root, "remove_child", holder)
	undo.commit_action()
	await get_tree().process_frame
	var held := text.replace("$Gun", "$Holder/Gun")
	_check(code.text == held and gun_code.text == gun_text.replace("../HUD", "../../HUD"), "reparenting to a new node writes the paths anew")
	await _scene_step(history.undo)
	_check(gun.get_parent() == root and code.text == text and gun_code.text == gun_text, "one undo removes the new parent and restores both scripts")
	await _scene_step(history.redo)
	_check(gun.get_parent() == holder and code.text == held, "one redo writes them anew again")
	await _scene_step(history.undo)
	OS.remove_logger(printed)
	_check_errors([], "moving nodes reports nothing")
	EditorInterface.close_scene()
	for file in [root_script, gun_script]:
		script_editor.close_file(file)
	for file in DirAccess.get_files_at(dir):
		DirAccess.remove_absolute(dir.path_join(file))
	DirAccess.remove_absolute(dir)
	_scanned()


# Undoes or redoes a step of the scene's own history, and signals it as the
# editor's undo does (editor/editor_undo_redo_manager.cpp:327, 380; ed1daf0).
# The Edit menu picks the global history or the scene's by timestamps in whole
# seconds, so it could take a global step of the same second (:509-538).
func _scene_step(step: Callable) -> void:
	step.call()
	get_undo_redo().version_changed.emit()
	await get_tree().process_frame


class Printed extends Logger:
	var lines: Array[String] = []

	func _log_message(message: String, _error: bool) -> void:
		lines.append(message.strip_edges(false, true))


# An export added in the script editor, unsaved, reaches the node's
# placeholder, as the script editor gives the script its text after a check
# that passes (editor/script/script_text_editor.cpp:874-878; ed1daf0).
func _check_unsaved_export() -> void:
	var path := "res://editor_unsaved_export.pet"
	var text := "extends Node\n\n@export pub var speed := 1.0\n"
	_write(path, text)
	var script: Script = load(path)
	var node := Node.new()
	node.set_script(script)
	EditorInterface.edit_script(script)
	var code: CodeEdit = EditorInterface.get_script_editor().get_current_editor().get_base_editor()
	code.insert_text("@export pub var armor := 2\n", code.get_line_count() - 1, 0)
	_listed_errors(code)
	var names := node.get_property_list().map(func(p): return p.name)
	_check(names.has("armor") and node.get("armor") == 2 and FileAccess.get_file_as_string(path) == text, "an unsaved export reaches the placeholder: %s" % [names])
	node.free()
	EditorInterface.get_script_editor().close_file(path)
	for file in [path, path + ".uid"]:
		DirAccess.remove_absolute(file)


# Opens the list of quick fixes at the line of the open script, as Alt+Enter
# does.
func _quick_fixes(code: CodeEdit, line: int) -> PopupMenu:
	code.set_caret_line(line)
	code.set_caret_column(4)
	code.grab_focus()
	var key := InputEventKey.new()
	key.keycode = KEY_ENTER
	key.alt_pressed = true
	key.pressed = true
	get_viewport().push_input(key)
	return get_tree().root.find_children("QuickFixes", "PopupMenu", true, false)[0]


# Chooses the item of the list as a click does, which also closes it.
func _choose(list: PopupMenu, index: int) -> void:
	list.id_pressed.emit(list.get_item_id(index))
	list.hide()


# Renames the name at the line and column of the open script, as F2 and
# entering the new name do.
func _rename(code: CodeEdit, line: int, column: int, name: String) -> void:
	code.set_caret_line(line)
	code.set_caret_column(column)
	code.grab_focus()
	var key := InputEventKey.new()
	key.keycode = KEY_F2
	key.pressed = true
	get_viewport().push_input(key)
	var plugin: Node = get_tree().root.find_children("*", "PetEditorPlugin", true, false)[0]
	var edit: LineEdit = plugin.find_children("*", "PopupPanel", false, false)[0].find_children("*", "LineEdit", true, false)[0]
	edit.text = name
	edit.text_submitted.emit(name)


# Presses the first key of the input action with the focus in the code editor,
# and waits for the frame to end.
func _press(code: CodeEdit, action: String) -> void:
	code.grab_focus()
	var key: InputEventKey = InputMap.action_get_events(action)[0].duplicate()
	key.pressed = true
	get_viewport().push_input(key)
	await get_tree().process_frame


func _references_tree() -> Tree:
	return EditorInterface.get_base_control().find_children("*", "PetReferences", true, false)[0].find_children("*", "Tree", true, false)[0]


# The dock's item for a node. The item names its node by a path: from the
# tree's root in Godot 4.7, and from the scene's root since 4.8
# (editor/scene/scene_tree_editor.cpp:520, 2039-2044; c51ff06e8).
func _find_item(item: TreeItem, node: Node) -> TreeItem:
	if EditorInterface.get_edited_scene_root().get_node_or_null(item.get_metadata(0)) == node:
		return item
	for child in item.get_children():
		var found := _find_item(child, node)
		if found:
			return found
	return null


# Script binds has_script_method() from Godot 4.7.
func _has_script_method(script: Script, method: StringName) -> bool:
	if script.has_method("has_script_method"):
		return script.call("has_script_method", method)
	return script.get_script_method_list().any(func(m): return m.name == method)


func _check_inheritance_recovery() -> void:
	var base_path := "res://editor_inherit_base.pet"
	var child_path := "res://editor_inherit_child.pet"
	var valid := "extends Node\n@export pub var speed: int = 1\npub func read() -> int:\n\treturn 1\n"
	_write(base_path, valid)
	_write(child_path, 'extends "editor_inherit_base.pet"\n@export pub var own: int = 2\npub func read() -> int:\n\treturn 7\n')
	var base: Script = load(base_path)
	var child: Script = load(child_path)
	_check(child.reload() == OK, "the derived script initially compiles")
	var node := Node.new()
	node.set_script(child)
	node.set("own", 9)
	base.source_code = valid.replace("-> int:", "-> String:").replace("return 1", 'return "bad"')
	_check(ResourceSaver.save(base, base_path) == OK, "saving a changed base recompiles its child")
	_check(not _has_script_method(child, "read"), "incompatible override invalidates the child")
	_check_errors(["editor_inherit_child.pet:3: The override's return type is neither its base return type nor narrower."], "the child reports the incompatible override")
	base.source_code = valid
	_check(ResourceSaver.save(base, base_path) == OK, "the repaired base saves")
	_check(_has_script_method(child, "read") and node.get("speed") == 1 and node.get("own") == 9, "repairing only the base recovers the failed child and its placeholder")
	_check_errors([], "recovering the child introduces no errors")
	node.free()
	for path in [base_path, child_path]:
		for file in [path, path + ".uid", path.replace("res://", "res://.godot/petrichor/").replace(".pet", ".petc")]:
			DirAccess.remove_absolute(file)


# Spec §4.3: the inspector edits an exported struct or enum with payloads as
# the Dictionary that encodes it (§10.1), with the engine's untyped editor,
# and takes its encoded initial value as the default.
func _check_struct_exports() -> void:
	var script_path := "res://editor_check_structs.pet"
	var scene_path := "res://editor_check_structs.tscn"
	_write(script_path, "extends Node\n\npub struct Hit:\n\tvar damage: int = 3\n\tvar crit := false\n\npub enum Order { WAIT, MOVE(target: Vector3) }\n\n@export pub var hit: Hit\n@export pub var order := Order.MOVE(target = Vector3(1, 2, 3))\n@export pub var rolled := Hit(damage = randi())\n")
	_write(scene_path, '[gd_scene format=3]\n\n[ext_resource type="Script" path="%s" id="1"]\n\n[node name="Root" type="Node"]\nscript = ExtResource("1")\n' % script_path)
	var root := (ResourceLoader.load(scene_path, "", ResourceLoader.CACHE_MODE_IGNORE_DEEP) as PackedScene).instantiate(PackedScene.GEN_EDIT_STATE_INSTANCE)
	_check(root.get("hit") == {"damage": 3, "crit": false} and root.get("order") == {"$variant": "MOVE", "target": Vector3(1, 2, 3)} and root.get("rolled") == null, "a placeholder shows the encoded initial value, and none that code computes")
	var hit: Dictionary = root.get_property_list().filter(func(p): return p.name == "hit")[0]
	var editor := EditorInspector.instantiate_property_editor(root, hit.type, hit.name, hit.hint, hit.hint_string, hit.usage)
	editor.set_object_and_property(root, &"hit")
	editor.update_property()
	var shown: String = editor.find_children("*", "Button", true, false)[0].text
	_check(hit.hint_string == "0:editor_check_structs.pet.Hit" and shown == "Dictionary (size 2)", "the hint string names the type, and the inspector edits the value as an untyped Dictionary: %s, %s" % [hit.hint_string, shown])
	editor.free()
	_check(not _pack_to_text(root).contains(" = {"), "a scene stores no value left at its default")
	root.set("hit", {"damage": 4})
	_check(_pack_to_text(root).contains('hit = {\n"damage": 4\n}'), "an edited value is stored as the Dictionary")
	root.free()
	for file in [script_path, script_path + ".uid", scene_path]:
		DirAccess.remove_absolute(file)


# Spec §4.3: the values that scenes store for an exported struct are checked
# by each scene's own check, which marks an error on the node; the script
# compiles. A scene that inherits another replaces the whole value.
func _check_stored_exports() -> void:
	var script_path := "res://editor_check_stored.pet"
	var base := "res://editor_check_stored_base.tscn"
	var derived := "res://editor_check_stored_derived.tscn"
	var inherit := '[gd_scene format=3]\n\n[ext_resource type="PackedScene" path="%s" id="1"]\n\n[node name="Base" instance=ExtResource("1")]\nhit = %s\n'
	_write(script_path, "extends Node\n\npub struct Hit:\n\tvar damage: int\n\tvar crit := false\n\n@export pub var hit := Hit(damage = 1)\n")
	_write(base, '[gd_scene format=3]\n\n[ext_resource type="Script" path="%s" id="1"]\n\n[node name="Base" type="Node"]\nscript = ExtResource("1")\nhit = {"crit": true, "damage": 5}\n' % script_path)
	_write(derived, inherit % [base, '{"crit": false}'])
	var script: Script = ResourceLoader.load(script_path, "", ResourceLoader.CACHE_MODE_IGNORE)
	_check(_compiles(script, script_path), "a script compiles whatever its scenes store")
	var warnings := _scene_marks(derived)
	_check(warnings.contains("the value stored for \"hit\" of . does not fit its type: res://editor_check_stored.pet.Hit.damage is missing."), "a scene that inherits another replaces the whole value, here without a field that has no default; the error is marked on the node of the scene that stores it: " + warnings)

	await _write_after(derived, inherit % [base, '{"damage": 7}'], FileAccess.get_modified_time(derived))
	# Saving tells the editor of a change once the frame ends
	# (editor/editor_node.cpp:7839-7841; ed1daf0).
	_compiles(script, script_path)
	await get_tree().process_frame
	warnings = _scene_marks(derived)
	_check(warnings.is_empty(), "a field left out that has a default decodes: " + warnings)
	for file in [script_path, script_path + ".uid", base, derived, "res://.godot/petrichor/editor_check_stored.petc"]:
		DirAccess.remove_absolute(file)


# Spec §7.5: an export that must be assigned gets its value from any scene the
# node is built from, here from the main scene, which changes the node inside
# the scene it instances. The scene dock marks a node without one, also deep
# in the scenes that the main scene instances.
func _check_scene_exports() -> void:
	var script_path := "res://editor_check_exports.pet"
	var inner := "res://editor_check_exports_inner.tscn"
	var level := "res://editor_check_exports_level.tscn"
	var game := "res://editor_check_exports_game.tscn"
	var instance := '[gd_scene format=3]\n\n[ext_resource type="PackedScene" path="%s" id="1"]\n\n[node name="%s" type="Node"]\n\n[node name="%s" parent="." instance=ExtResource("1")]\n'
	_write(script_path, "extends Node\n\n@export pub var target: Node\n")
	_write(inner, '[gd_scene format=3]\n\n[ext_resource type="Script" path="%s" id="1"]\n\n[node name="Inner" type="Node"]\nscript = ExtResource("1")\n' % script_path)
	_write(level, instance % [inner, "Level", "Far"])
	_write(game, instance % [level, "Game", "Level"] + '\n[node name="Far" parent="Level" node_paths=PackedStringArray("target")]\ntarget = NodePath("..")\n\n[node name="Other" parent="." instance=ExtResource("1")]\n')
	var main: String = ProjectSettings.get_setting("application/run/main_scene")
	ProjectSettings.set_setting("application/run/main_scene", game)
	var root := (ResourceLoader.load(game, "", ResourceLoader.CACHE_MODE_IGNORE_DEEP) as PackedScene).instantiate(PackedScene.GEN_EDIT_STATE_INSTANCE)
	var given := "\n".join(root.get_node("Level/Far").call("_get_configuration_warnings"))
	var lacking := "\n".join(root.get_node("Other/Far").call("_get_configuration_warnings"))
	root.free()
	ProjectSettings.set_setting("application/run/main_scene", main)
	_check(given.is_empty(), "a scene gives the value to a node of the scene it instances: " + given)
	_check(lacking == 'Other/Far has no value for "target", an export that must be assigned.', "the main scene's check marks a node deep in the scenes it instances: " + lacking)

	# Spec §7.4: a scene stored for an exported PackedScene[T] leaves to
	# instantiate() only what it asks for.
	var spawner_path := "res://editor_check_spawner.pet"
	var spawn := "res://editor_check_spawner.tscn"
	_write(spawner_path, "extends Node\n\n@export pub var wave: PackedScene[Node]\n")
	_write(spawn, '[gd_scene format=3]\n\n[ext_resource type="Script" path="%s" id="1"]\n[ext_resource type="PackedScene" path="%s" id="2"]\n\n[node name="Spawner" type="Node"]\nscript = ExtResource("1")\nwave = ExtResource("2")\n' % [spawner_path, inner])
	var marks := _scene_marks(spawn)
	_check(marks.contains('"wave" of . holds %s, which leaves "target" to instantiate()' % inner), "the scene stored for an export leaves its root's target to instantiate(): " + marks)
	for file in [script_path, script_path + ".uid", inner, level, game, spawner_path, spawner_path + ".uid", spawn]:
		DirAccess.remove_absolute(file)


# Spec §10.5: the members that a scene's animation tracks and synchronized
# properties name must be pub, as the engine finds them by name. The scene's
# check marks them on the node, and the script still compiles. A library
# stored apart names them too, and a change to it alone reaches the next
# analysis. An animation under a key `anims/` of 3.x names them too.
func _check_named_members() -> void:
	var script_path := "res://editor_check_named.pet"
	var scene_path := "res://editor_check_named.tscn"
	var library := "res://editor_check_named_library.tres"
	var track := 'tracks/0/type = "value"\ntracks/0/path = NodePath(".:%s")\ntracks/0/keys = {"times": PackedFloat32Array(0), "transitions": PackedFloat32Array(1), "update": 0, "values": [1.0]}\n'
	var stored_apart := '[gd_resource type="AnimationLibrary" format=3]\n\n[sub_resource type="Animation" id="1"]\n' + track + '\n[resource]\n_data = {&"blink": SubResource("1")}\n'
	_write(library, stored_apart % "speed")
	_write(script_path, "extends Node2D\n\nvar flash_amount := 0.0\nvar health := 3\nvar speed := 1.0\n\nfunc flash():\n\tpass\n")
	_write(scene_path, '[gd_scene format=3]\n\n[ext_resource type="Script" path="%s" id="1"]\n[ext_resource type="AnimationLibrary" path="%s" id="2"]\n\n[sub_resource type="Animation" id="3"]\n%stracks/1/type = "method"\ntracks/1/path = NodePath(".")\ntracks/1/keys = {"times": PackedFloat32Array(0), "transitions": PackedFloat32Array(1), "values": [{"args": [], "method": &"flash"}]}\n\n[sub_resource type="AnimationLibrary" id="4"]\n_data = {&"hit": SubResource("3")}\n\n[sub_resource type="SceneReplicationConfig" id="5"]\nproperties/0/path = NodePath(".:health")\nproperties/0/spawn = true\nproperties/0/replication_mode = 1\n\n[node name="Root" type="Node2D"]\nscript = ExtResource("1")\n\n[node name="AnimationPlayer" type="AnimationPlayer" parent="."]\nlibraries = {&"": SubResource("4"), &"extra": ExtResource("2")}\n\n[node name="MultiplayerSynchronizer" type="MultiplayerSynchronizer" parent="."]\nreplication_config = SubResource("5")\n\n[node name="Legacy" type="AnimationPlayer" parent="."]\nanims/old = SubResource("3")\n' % [script_path, library, track % "flash_amount"])
	var script: Script = ResourceLoader.load(script_path, "", ResourceLoader.CACHE_MODE_IGNORE)
	_check(_compiles(script, script_path), "a script compiles whatever its scenes name")
	var warnings := _scene_marks(scene_path)
	for named in ['the animation "hit" of AnimationPlayer animates "flash_amount" of the root', 'the animation "hit" of AnimationPlayer calls flash() on the root', 'the animation "extra/blink" of AnimationPlayer animates "speed" of the root', 'MultiplayerSynchronizer synchronizes "health" of the root', 'the animation "old" of Legacy animates "flash_amount" of the root']:
		_check(warnings.contains(named + ", which is not pub"), "the error is marked on the node: " + named)

	await _write_after(library, stored_apart % "flash_amount", FileAccess.get_modified_time(library))
	_write(script_path, "extends Node2D\n\npub var flash_amount := 0.0\npub var health := 3\nvar speed := 1.0\n\npub func flash():\n\tpass\n")
	script = ResourceLoader.load(script_path, "", ResourceLoader.CACHE_MODE_IGNORE)
	# Saving tells the editor of a change once the frame ends
	# (editor/editor_node.cpp:7839-7841; ed1daf0).
	_compiles(script, script_path)
	await get_tree().process_frame
	warnings = _scene_marks(scene_path)
	_check(warnings.is_empty(), "a change to the library alone reaches the next analysis: " + warnings)
	for file in [script_path, script_path + ".uid", scene_path, library, "res://.godot/petrichor/editor_check_named.petc"]:
		DirAccess.remove_absolute(file)
