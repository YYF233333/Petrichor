@tool
extends EditorPlugin

# The editor plugin of check_late_restart (tests/engine/run.py). In each
# session of the editor, a second after its first scan has ended
# (sources_changed), it saves the project's settings and writes
# session-<n>.txt into LATE_PROBE_DIR, n counting the sessions there:
# Petrichor's restart dialog, and the autoload and the plugin that use a
# class of this language. The first session then presses the dialog's
# Restart, and the one the editor restarts into quits.

var dir := ""
var session := 1


func _enter_tree() -> void:
	dir = OS.get_environment("LATE_PROBE_DIR")
	# Not in the import of the held case.
	if dir.is_empty():
		return
	while FileAccess.file_exists("%s/session-%d.txt" % [dir, session]):
		session += 1
	EditorInterface.get_resource_filesystem().sources_changed.connect(_on_sources, CONNECT_ONE_SHOT)


func _on_sources(_exist: bool) -> void:
	await get_tree().create_timer(1.0).timeout
	ProjectSettings.save()
	var dialog: ConfirmationDialog = null
	for window in get_tree().root.find_children("PetrichorRestart", "ConfirmationDialog", true, false):
		if window.visible:
			dialog = window
	var g := get_tree().root.get_node_or_null("G")
	var lines := PackedStringArray([
		"pid: %d" % OS.get_process_id(),
		"dialog: %s" % ("%s | %s" % [dialog.get_ok_button().text, dialog.get_cancel_button().text] if dialog else "none"),
		"G: %s" % ("%s at %s" % [g.get_class(), g.get_path()] if g else "none"),
		"uses_pet enabled: %s" % EditorInterface.is_plugin_enabled("uses_pet"),
	])
	var path := "%s/session-%d.txt" % [dir, session]
	var file := FileAccess.open(path + ".tmp", FileAccess.WRITE)
	file.store_string("\n".join(lines) + "\n")
	file.close()
	DirAccess.rename_absolute(path + ".tmp", path)
	if not dialog or session > 1:
		get_tree().quit()
		return
	dialog.get_ok_button().pressed.emit()
