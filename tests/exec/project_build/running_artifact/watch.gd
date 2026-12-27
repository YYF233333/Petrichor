extends Node

func run(way: String) -> void:
	var x = load("res://.godot/petrichor/tool.petk").new()
	if way == "go":
		x.call("go", x)
	else:
		x.call(way).call(x)
	x.free()

func run_late() -> void:
	var x = load("res://.godot/petrichor/tool.petk").new()
	var made: Callable = x.call("late")
	x.free()
	made.call()

func _ready() -> void:
	for way in ["go", "method", "closure"]:
		run(way)
	run_late()
