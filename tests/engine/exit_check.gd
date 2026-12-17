# Runs from an exported pack, in a project directory without sources:
#   godot --headless --path <dir> --script exit_check.gd -- <pack> <form or scene>
# A form runs exit_check.pet, which takes an engine object in that way, and
# quits with 3. A scene, as res://language/language.tscn, runs and quits.
extends SceneTree


func _init() -> void:
	var args := OS.get_cmdline_user_args()
	if not ProjectSettings.load_resource_pack(args[0], true):
		printerr("exit check: cannot mount ", args[0])
		quit(1)
		return
	if args[1].begins_with("res://"):
		change_scene_to_file.call_deferred(args[1])
		return
	print("exit check: ", args[1], " ", load("res://exit_check.pet").new().take(args[1]))
	quit(3)
