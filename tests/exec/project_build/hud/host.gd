extends Node

func _ready() -> void:
	var player := get_node("../Player")
	print(player.has_signal("revived"), " ", player.has_signal("internal"))
	for signal_info in player.get_signal_list():
		if signal_info.name == "health_updated":
			var params = signal_info.args
			print(params[0].name, " ", params[0].type == TYPE_INT, " ", params[1].name, " ", params[1].type == TYPE_STRING)
	var update: Signal = player.get("health_updated")
	update.emit(9, "potion")
	player.emit_signal("revived")
