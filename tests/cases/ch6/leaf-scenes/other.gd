extends Node

# The object that this one reads and writes.
var to: Object

func read(name: StringName) -> void:
	print(to.get(name), " ", to[name])

func write(name: StringName, value: Variant) -> void:
	to.set(name, value)

func assign(name: StringName, value: Variant) -> void:
	to[name] = value

func write_ints(name: StringName) -> void:
	var ints: Array[int] = [5, 6]
	to.set(name, ints)
