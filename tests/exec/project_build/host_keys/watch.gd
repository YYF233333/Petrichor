extends Node

func _ready():
	var check = load("res://compare.pet").new()
	var x := [NAN]
	var y := [NAN]
	print(check.agrees({x: 1}, {y: 1}), " ", check.agrees({x: x}, {y: y}))
