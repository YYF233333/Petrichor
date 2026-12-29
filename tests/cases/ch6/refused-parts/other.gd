extends Node

# The object that this one writes to.
var to: Object
var bad: Variant = "a"

var level: int = 1:
	set(v):
		level = v
		to.set("level", bad)

var both: int = 1:
	set(v):
		both = v
		to.set("outer", 2)
		to.set("level", bad)

func write(name: StringName, v: Variant) -> void:
	to.set(name, v)

func assign(v: Variant) -> void:
	to.level = v

func answer() -> void:
	to.set("loud", bad)
