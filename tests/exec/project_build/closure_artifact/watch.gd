extends Node

var cb: Callable

func cached() -> bool:
	return ResourceLoader.has_cached("res://room.tscn")

func take(method: String) -> void:
	var x = load("res://.godot/petrichor/tool.petk").new()
	cb = x.call(method)
	print("before ", cached())
	x.free()

func check_held() -> void:
	print("valid ", cb.is_valid(), " cached ", cached())

func drop() -> void:
	cb = Callable()

func _ready() -> void:
	for method in ["maker", "starter"]:
		take(method)
		check_held()
		drop()
		print("after ", cached())
