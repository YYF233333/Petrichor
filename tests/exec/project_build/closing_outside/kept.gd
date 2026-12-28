extends Node

func _ready():
	Engine.set_meta("keeper", load("res://keeper.pet").new())
