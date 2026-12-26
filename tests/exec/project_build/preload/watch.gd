extends Node

func _ready():
	print(ResourceLoader.has_cached("res://room.tscn"))
	var building = load("res://building.pet")
	print(ResourceLoader.has_cached("res://room.tscn"))
	var other := PackedScene.new()
	other.take_over_path("res://room.tscn")
	var host = building.new()
	var room = host.room()
	print(room.name)
	room.free()
	host.free()
