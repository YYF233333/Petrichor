extends Node

func _ready() -> void:
	var tags = load("res://tags.pet").new()
	tags.alone()
	tags.inside()
	print("[", tags.broken(), "]")
	tags.ends()
	tags.free()
