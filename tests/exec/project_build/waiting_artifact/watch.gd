extends Node

func cached() -> bool:
	return ResourceLoader.has_cached("res://room.tscn")

func run(way: String) -> void:
	var x = load("res://.godot/petrichor/tool.petk").new()
	x.call("launch", self)
	print("asleep ", cached())
	if way == "resume":
		renamed.emit()
	elif way == "cancel":
		x.call("stop")
	x.free()

func _ready() -> void:
	for way in ["resume", "cancel", "free"]:
		run(way)
		print(way, " ", cached())
