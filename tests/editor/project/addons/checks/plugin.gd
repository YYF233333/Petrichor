@tool
extends EditorPlugin

# What somebody sees who writes .pet scripts in Godot (--checks), or the reports of a
# project (--reports). run.py starts it.

var failures := 0


func _enter_tree() -> void:
	if "--checks" in OS.get_cmdline_user_args():
		_run.call_deferred()
	elif "--reports" in OS.get_cmdline_user_args():
		_write_reports.call_deferred()
	elif "--inspector" in OS.get_cmdline_user_args():
		_inspector.call_deferred()


func _inspector() -> void:
	await scanned()
	await load("res://inspect.gd").new().run(self)
	print("%d failures" % failures)
	get_tree().quit(int(failures > 0))


func check(holds: bool, what: String) -> void:
	print("ok " if holds else "FAILED ", what)
	failures += int(not holds)


func scanned() -> void:
	while EditorInterface.get_resource_filesystem().is_scanning():
		await get_tree().process_frame


func _write_reports() -> void:
	await scanned()
	var begun := Time.get_ticks_usec()
	var reports := PetExecTest.check_project()
	print("checked in %.1f ms" % ((Time.get_ticks_usec() - begun) / 1000.0))
	var file := FileAccess.open("res://reports.txt", FileAccess.WRITE)
	file.store_string(reports)
	file.close()
	file = FileAccess.open("res://scenes.txt", FileAccess.WRITE)
	file.store_string("\n".join(PetExecTest.compare_scenes()))
	file.close()
	get_tree().quit()


func _run() -> void:
	await scanned()
	EditorInterface.set_main_screen_editor("Script")
	for test: Callable in [names, typing, other_files, colors, formatting, late, behind, other_script_changes, kept, open_scene, binary_scene, saving]:
		await test.call()
	print("%d failures" % failures)
	get_tree().quit(int(failures > 0))


# The code editor with the script in front.
func open(path: String) -> CodeEdit:
	EditorInterface.edit_script(load(path))
	await get_tree().process_frame
	return EditorInterface.get_script_editor().get_current_editor().get_base_editor()


# What the script editor says under the text: the first error, or nothing.
func message(code: CodeEdit) -> String:
	var texts: PackedStringArray
	for label: RichTextLabel in code.get_parent().find_children("*", "RichTextLabel", true, false):
		if label.visible and label.get_parsed_text():
			texts.append(label.get_parsed_text())
	return "; ".join(texts)


# The same once it has checked the text, as after a pause in typing.
func shown(code: CodeEdit) -> String:
	var begun := Time.get_ticks_usec()
	code.get_parent().emit_signal("validate_script")
	print("  checked in %.1f ms" % ((Time.get_ticks_usec() - begun) / 1000.0))
	# A check that takes longer is shown when it is done.
	for i in 30:
		await get_tree().process_frame
	return message(code)


func check_shown(code: CodeEdit, expected: String, what: String) -> void:
	var text := await shown(code)
	if expected:
		await check_comes(code, expected, what)
	else:
		check(text.is_empty(), "%s: %s" % [what, text])


# The error comes by itself, at a frame after the check in the background has ended. How many
# frames that takes depends on what else the machine does.
func check_comes(code: CodeEdit, error: String, what: String) -> void:
	var begun := Time.get_ticks_msec()
	while not message(code).contains(error) and Time.get_ticks_msec() - begun < 10000:
		await get_tree().process_frame
	check(message(code).contains(error), "%s: %s" % [what, message(code)])


func names() -> void:
	var found := {}
	for entry in ProjectSettings.get_global_class_list():
		found[str(entry.class)] = [str(entry.base), str(entry.language)]
	check(found.get("Enemy") == ["CharacterBody2D", "Petrichor"], "a class_name is known to the engine: %s" % [found])


func typing() -> void:
	var code := await open("res://player.pet")
	var text := code.text
	await check_shown(code, "", "a script without an error")
	code.text = text + "\nfunc broken(\n"
	await check_shown(code, "(10, 12)", "a syntax error stands at its line")
	code.text = text + "\nvar other: Enmy?\n"
	await check_shown(code, "Enmy", "a type that is not there")
	code.text = text + "\nvar other: Enemy?\nvar node: Node3D?\nvar sound := Audio\n"
	await check_shown(code, "", "types of the project and of the engine")
	code.text = text + "\nfunc coord() -> int:\n\treturn Legacy.position\n"
	await check_shown(code, 'Expected "int", found "Vector2"', "the native property of a GDScript autoload")
	var ranged := text + "\nconst LIMIT := 10\n@export_range(0, LIMIT) var shots := 1\n"
	code.text = ranged
	await check_shown(code, "", "a constant number as the end of a range")
	code.text = ranged.replace("LIMIT := 10", 'LIMIT := "high"')
	await check_shown(code, "@export_range", "a constant text there")
	code.text = ranged
	await check_shown(code, "", "the number again")
	code.text = text
	await check_shown(code, "", "the error is gone with the text")


func other_files() -> void:
	var enemy := await open("res://enemy.pet")
	var text := enemy.text
	enemy.text = text.replace("class_name Enemy", "class_name Foe")
	await check_shown(enemy, "", "another name for the class")
	var player := await open("res://player.pet")
	await check_shown(player, "Enemy", "the old name is not there any more, before the file is saved")
	enemy = await open("res://enemy.pet")
	enemy.text = text
	await check_shown(enemy, "", "the old name again")
	player = await open("res://player.pet")
	await check_shown(player, "", "which the other script finds")
	# A file that comes from outside.
	var file := FileAccess.open("res://shield.pet", FileAccess.WRITE)
	file.store_string("class_name Shield\nextends Node2D\n")
	file.close()
	EditorInterface.get_resource_filesystem().update_file("res://shield.pet")
	var before := player.text
	player.text = before + "\nvar shield: Shield?\n"
	await check_shown(player, "", "a class of a new file")
	player.text = before
	await shown(player)


func colors() -> void:
	var code := await open("res://enemy.pet")
	var setting := func(color: String) -> Color:
		return EditorInterface.get_editor_settings().get_setting("text_editor/theme/highlighting/" + color)
	var line: Dictionary = code.syntax_highlighter.get_line_syntax_highlighting(3)
	check(code.get_line(3) == "pub var health: int = 10", "the line is there: %s" % code.get_line(3))
	var expected := {0: "keyword_color", 4: "keyword_color", 14: "symbol_color", 16: "base_type_color", 20: "symbol_color", 22: "number_color"}
	for column: int in expected:
		check(line.has(column) and line[column].color == setting.call(expected[column]), "column %d has the %s" % [column, expected[column]])


# Through the menu that a click of the right button opens.
func formatting() -> void:
	var code := await open("res://enemy.pet")
	var text := code.text
	code.text = text.replace("health: int = 10", "health :int=10")
	var click := InputEventMouseButton.new()
	click.button_index = MOUSE_BUTTON_RIGHT
	click.pressed = true
	code.gui_input.emit(click)
	await get_tree().process_frame
	for menu: PopupMenu in EditorInterface.get_script_editor().get_current_editor().find_children("*", "PopupMenu", true, false):
		for i in menu.item_count:
			if menu.get_item_text(i) == "Format Script":
				menu.id_pressed.emit(menu.get_item_id(i))
				menu.hide()
	check(code.text == text, "the script is formatted: %s" % code.get_line(3))
	code.undo()
	check(code.text != text, "and one step takes it back")
	code.text = text
	await shown(code)


func frames(count: int) -> void:
	for i in count:
		await get_tree().process_frame


# A check that takes longer than the editor waits. The answer comes while somebody asks who
# shows no errors: the list of members, right after each validation
# (editor/script/script_text_editor.cpp:177; 6b1d992).
func late() -> void:
	var code := await open("res://enemy.pet")
	var text := code.text
	PetExecTest.hold_checks(true)
	code.text = text + "\nvar other: int = (\n"
	code.get_parent().emit_signal("validate_script")
	check(message(code).contains("never closed"), "what the parser finds does not wait: %s" % message(code))
	code.text = text + "\nvar other: Enmy?\n"
	var begun := Time.get_ticks_msec()
	code.get_parent().emit_signal("validate_script")
	var waited := Time.get_ticks_msec() - begun
	check(waited < 2000 and not message(code), "the editor goes on after %d ms, with nothing yet: %s" % [waited, message(code)])
	PetExecTest.hold_checks(false)
	EditorInterface.get_script_editor().get_current_editor().emit_signal("_validation_updated")
	await check_comes(code, "Enmy", "the error is shown by itself, though the list of members asked first")
	PetExecTest.hold_checks(true)
	code.text = text
	code.get_parent().emit_signal("validate_script")
	check(not message(code), "it goes with its text, before the check of the next one has ended: %s" % message(code))
	PetExecTest.hold_checks(false)
	await check_shown(code, "", "the text before")


# The answer comes while another script is in front.
func behind() -> void:
	var code := await open("res://enemy.pet")
	var text := code.text
	PetExecTest.hold_checks(true)
	code.text = text + "\nvar other: Enmy?\n"
	code.get_parent().emit_signal("validate_script")
	check(not message(code), "nothing yet: %s" % message(code))
	await open("res://player.pet")
	PetExecTest.hold_checks(false)
	await frames(10)
	check(EditorInterface.get_script_editor().get_current_script().resource_path == "res://player.pet", "another script is in front")
	await open("res://enemy.pet")
	await check_comes(code, "Enmy", "the error is shown when the script is in front again")
	code.text = text
	await check_shown(code, "", "the text before")


# Nobody asks for a validation here but the editor.
func other_script_changes() -> void:
	var player := await open("res://player.pet")
	await check_shown(player, "", "right before the change")
	var code := await open("res://enemy.pet")
	var text := code.text
	code.text = text.replace("class_name Enemy", "class_name Foe")
	code.get_parent().emit_signal("validate_script")
	await open("res://player.pet")
	await check_comes(player, 'no type "Enemy"', "a class that another script renamed is missed when the script is in front")
	await open("res://enemy.pet")
	code.text = text
	code.get_parent().emit_signal("validate_script")
	await open("res://player.pet")
	await frames(20)
	check(not message(player), "and found when it has its name again: %s" % message(player))


# A scene counts as it stands in the scene editor.
func open_scene() -> void:
	EditorInterface.open_scene_from_path("res://arena.tscn")
	await frames(10)
	var root := EditorInterface.get_edited_scene_root()
	EditorInterface.set_main_screen_editor("Script")
	var code := await open("res://arena.pet")
	await check_shown(code, "", "a node of the scene")
	var undo := get_undo_redo()
	undo.create_action("Rename Title")
	undo.add_do_property(root.get_node("Title"), "name", "Heading")
	undo.add_undo_property(root.get_node("Title"), "name", "Title")
	undo.commit_action()
	await check_comes(code, "Title", "the node has another name in the scene editor")
	check("res://arena.tscn" in EditorInterface.get_unsaved_scenes(), "which nobody has saved")
	undo.get_history_undo_redo(undo.get_object_history_id(root)).undo()
	undo.emit_signal("version_changed") # As the editor's own command does.
	await frames(20)
	check(not message(code), "and has its name again: %s" % message(code))


# The engine reads what is no text.
func binary_scene() -> void:
	var code := await open("res://gate.pet")
	for name: String in ["Window", "Door"]:
		var root := Node2D.new()
		root.set_script(load("res://gate.pet"))
		var child := Node2D.new()
		child.name = name
		root.add_child(child)
		child.owner = root
		var scene := PackedScene.new()
		check(scene.pack(root) == OK and ResourceSaver.save(scene, "res://gate.scn") == OK, "a scene with a %s is saved" % name)
		root.free()
		# The engine sees by the second whether a file has changed
		# (drivers/windows/file_access_windows.cpp:445-450; 6b1d992).
		await get_tree().create_timer(1.1).timeout
		EditorInterface.get_resource_filesystem().scan()
		await scanned()
		await frames(60)
		if name == "Window":
			await check_comes(code, "Door", "the script knows it")
		else:
			check(not message(code), "the script knows it: %s" % message(code))


# The lines of a scene or resource file, without the ids that the engine gives, in any order:
# it writes the properties of a script in an order of its own.
func lines_of(path: String) -> PackedStringArray:
	var ids := RegEx.create_from_string(' (uid|unique_id|load_steps)=("[^"]*"|[0-9]+)')
	var lines := ids.sub(FileAccess.get_file_as_string(path), "", true).split("\n", false)
	lines.sort()
	return lines


func check_kept(path: String, before: PackedStringArray, what: String) -> void:
	var after := lines_of(path)
	for line in before:
		check(before.count(line) == after.count(line), "%s keeps %s" % [what, line])
	for line in after:
		check(line in before, "%s gets no %s" % [what, line])


# What is stored for a script outlives the editor, whatever is wrong with the script.
func kept() -> void:
	var scene := lines_of("res://kept/kept.tscn")
	var resource := lines_of("res://kept/item.tres")
	EditorInterface.open_scene_from_path("res://kept/kept.tscn")
	await frames(10)
	check(EditorInterface.save_scene() == OK, "a scene is saved")
	check_kept("res://kept/kept.tscn", scene, "the scene")
	check(ResourceSaver.save(load("res://kept/item.tres"), "res://kept/item.tres") == OK, "a resource is saved")
	check_kept("res://kept/item.tres", resource, "the resource")
	# Now without its error.
	var code := await open("res://kept/no_syntax.pet")
	code.text = code.text.replace("= (", "= 1.0")
	await shown(code)
	EditorInterface.get_script_editor().save_all_scripts()
	await frames(30)
	check(EditorInterface.save_scene() == OK, "the scene is saved again")
	check_kept("res://kept/kept.tscn", scene, "after the repair of a script the scene")
	EditorInterface.set_main_screen_editor("Script")


func saving() -> void:
	var code := await open("res://player.pet")
	code.text += "\nvar shots: int = 0\n"
	await check_shown(code, "", "a new variable")
	EditorInterface.get_script_editor().save_all_scripts()
	check(FileAccess.get_file_as_string("res://player.pet") == code.text, "a script is saved as it stands in the editor")
