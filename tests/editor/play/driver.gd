extends Node

# Plays a game from its main scene, and ends it. `play` prints a PLAY line for each milestone and
# gives what went wrong, or an empty text. What depends on chance goes into a NOTE line.

const LIMIT := 1200

var passed := 0


func _ready() -> void:
	while scene() == null:
		await get_tree().process_frame
	var wrong = await play()
	if wrong != "":
		print("FAIL ", "an error ended it" if wrong == null else wrong)
	get_tree().quit(int(wrong != ""))


func _process(_delta: float) -> void:
	passed += 1
	if passed == LIMIT:
		print("FAIL not done after %d frames" % LIMIT)
		get_tree().quit(2)


func play():
	return "there is nothing to play"


func scene() -> Node:
	return get_tree().current_scene


func frames(count: int) -> void:
	for i in count:
		await get_tree().process_frame


func until(holds: Callable, limit: int) -> bool:
	for i in limit:
		if holds.call():
			return true
		await get_tree().process_frame
	return holds.call()


func click(path: String) -> String:
	var button = scene().get_node_or_null(path)
	if button == null or button.disabled:
		return "cannot press " + path
	button.pressed.emit()
	return ""


func left_button(pressed: bool) -> InputEventMouseButton:
	var event := InputEventMouseButton.new()
	event.button_index = MOUSE_BUTTON_LEFT
	event.pressed = pressed
	return event
