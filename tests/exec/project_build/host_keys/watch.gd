extends Node

func _ready():
	var check = load("res://compare.pet").new()
	var a := {}
	var b := {}
	var c := {}
	a[a] = 1
	b[b] = 1
	c[c] = 2
	print(check.agrees(a, b), " ", check.agrees(a, c))
	a.clear()
	b.clear()
	c.clear()

	var x := [NAN]
	var y := [NAN]
	print(check.agrees({x: 1}, {y: 1}), " ", check.agrees({x: x}, {y: y}))
