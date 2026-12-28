extends Node


func _ready() -> void:
	add_child(load("res://play/%s.gd" % OS.get_cmdline_user_args()[0]).new())
