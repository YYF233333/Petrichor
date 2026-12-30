# The programs of dynamic-names.pet that GDScript has too, each behind the first line of its case. tests/cases/godot.py runs them.


#> 6.3.2.1c: the hooks are asked from the derived class to its base, and the first answer ends it
extends Node

class Low extends RefCounted:
	func _get(name: StringName) -> Variant:
		print("Low ", name)
		return 2 if name == &"low" else null

	func _set(name: StringName, value: Variant) -> bool:
		print("Low ", name, " ", value)
		return name == &"low"

class Middle extends Low:
	var between := 1

class Top extends Middle:
	func _get(name: StringName) -> Variant:
		print("Top ", name)
		return 1 if name == &"top" else null

	func _set(name: StringName, value: Variant) -> bool:
		print("Top ", name, " ", value)
		return name == &"top"

func reads(name: String) -> void:
	print(Top.new().get(name))

func writes(name: String) -> void:
	Top.new().set(name, 5)


#> 6.3.2.1c 6.3.1d: a property of the engine goes to the hooks first, and to the engine if none of them takes it
extends Node

class Asks extends Node:
	var answers := false

	func _get(name: StringName) -> Variant:
		print("get ", name)
		return 77 if answers else null

	func _set(name: StringName, value: Variant) -> bool:
		print("set ", name, " ", value)
		return answers

func priority(answers: bool) -> void:
	var o := Asks.new()
	o.answers = answers
	o.set("process_priority", 5)
	print(o.get_process_priority())
	print(o.get("process_priority"))
	o.free()

func note(answers: bool) -> void:
	var o := Asks.new()
	o.answers = answers
	o.set("metadata/note", 5)
	print(o.has_meta("note"))
	o.free()


#> 6.3.2.1c: so does the script of the object
extends Node

class Asks extends Node:
	var answers := false

	func _get(name: StringName) -> Variant:
		print("get ", name)
		return 77 if answers else null

	func _set(name: StringName, value: Variant) -> bool:
		print("set ", name, " ", value)
		return answers

func script_by_name(answers: bool) -> void:
	var o := Asks.new()
	o.answers = answers
	var n: Node = o
	n.set("script", null)
	print(n.get_script() == null)
	print(n.get("script"))
	n.free()


#> 6.3.2.1g 6.3.2.1c: `in` asks `_get`, and everything but null is an answer, also what counts as false
extends Node

class Answers extends Node:
	var level: Variant = null

	func _get(name: StringName) -> Variant:
		print("get ", name)
		if name == &"zero":
			return 0
		if name == &"no":
			return false
		if name == &"empty":
			return ""
		return null

func within(name: StringName) -> void:
	var o := Answers.new()
	print(name in o)
	o.free()

func read(name: StringName) -> void:
	var o := Answers.new()
	print(o.get(name))
	o.free()


#> 6.3.2.1 6.3.2.1c: what a hook reads and writes by name is a lookup of its own, from the derived class again
extends Node

class Low extends RefCounted:
	var inside := false

	func _get(name: StringName) -> Variant:
		print("Low.get ", name)
		if name == &"area":
			return str("area of ", get("side"))
		if name == &"again" and not inside:
			inside = true
			return get("again")
		return null

	func _set(name: StringName, value: Variant) -> bool:
		print("Low.set ", name, " ", value)
		if name == &"area":
			set("side", 3)
			return true
		return false

# GDScript finds a member called `side` without asking, so it has another name here.
class Top extends Low:
	var kept: Variant = 3

	func _get(name: StringName) -> Variant:
		print("Top.get ", name)
		return kept if name == &"side" else null

	func _set(name: StringName, value: Variant) -> bool:
		print("Top.set ", name, " ", value)
		if name == &"side":
			kept = value
			return true
		return false

func reads(name: StringName) -> void:
	print(Top.new().get(name))

func writes() -> void:
	var o := Top.new()
	o.kept = 0
	o.set("area", 9)
	print(o.kept)


#> 6.3.2.1c 7.1.2c2: a path starts with a name for the hooks, and a part of the value is changed in a copy of it
extends Node

class Keeps extends RefCounted:
	var kept := Vector2i(1, 2)

	func _get(name: StringName) -> Variant:
		print("get ", name)
		return kept if name == &"spot" else null

	func _set(name: StringName, value: Variant) -> bool:
		print("set ", name, " ", value)
		if name == &"spot" and value is Vector2i:
			kept = value
			return true
		return false

func by_path() -> void:
	var o := Keeps.new()
	o.set_indexed("spot:x", 9)
	print(o.get_indexed("spot:y"))
	print(o.kept)
