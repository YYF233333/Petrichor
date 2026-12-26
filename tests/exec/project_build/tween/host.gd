extends Node

var target: Callable

func clear_target() -> void:
	target = Callable()
	print("cleared")

func _ready() -> void:
	var actor := get_parent().get_child(0)
	var method: Callable = actor.method()
	print(method == actor.method())
	print(method.call("slot ", 3))
	target = actor.keep(self)
	target.call()
