extends Node

func _ready():
	Engine.set_meta("kept", load("res://enemy.pet").new())
