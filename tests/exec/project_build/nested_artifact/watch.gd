extends Node

var cb: Callable

func cached() -> bool:
	return ResourceLoader.has_cached("res://room.tscn")

func take(method: String) -> void:
	var x = load("res://.godot/petrichor/tool.petk").new()
	cb = x.call(method)
	x.free()

func enter() -> void:
	cb = cb.call()

func tell() -> void:
	print(cached(), " ", cb.call())

func drop() -> void:
	cb = Callable()

func _ready() -> void:
	take("nested")
	enter()
	tell()
	drop()
	take("dispatched")
	tell()
	drop()
	print(cached())
