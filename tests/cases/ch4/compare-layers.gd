# The programs of compare-layers.pet that GDScript has too, each behind the first line of its case. tests/cases/godot.py runs them.


#> 4.4.2h: plain dictionaries are equal if they have the same keys with equal values, in any order and from either side
func show() -> void:
	var a: Dictionary = {1: "x", 2: "y"}
	var turned: Dictionary = {2: "y", 1: "x"}
	print(a == turned, " ", turned == a)
	var other_value: Dictionary = {1: "x", 2: "z"}
	print(a == other_value, " ", other_value == a)
	var less: Dictionary = {1: "x"}
	print(a == less, " ", less == a)
	var other_key: Dictionary = {1: "x", 3: "y"}
	print(a == other_key, " ", other_key == a)


#> 4.4.2h 4.4.2b: keys and values of two kinds are two
func show() -> void:
	var a: Dictionary = {1: 2}
	var float_key: Dictionary = {1.0: 2}
	print(a == float_key, " ", float_key == a)
	var float_value: Dictionary = {1: 2.0}
	print(a == float_value, " ", float_value == a)


#> 4.4.4.1b: a plain dictionary keeps two dictionaries apart as keys if their entries stand in another order
func show() -> void:
	var both: Dictionary = {{"a": 1, "b": 2}: 1, {"b": 2, "a": 1}: 2}
	print(both)
