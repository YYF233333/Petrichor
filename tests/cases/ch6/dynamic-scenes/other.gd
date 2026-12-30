extends Node

# The object that this one reads and writes.
var to: Object

func read(name: StringName) -> void:
	print(to.get(name), " ", to[name])

func take(name: StringName) -> void:
	print(to[name])

func within(name: StringName) -> void:
	print(name in to)

func write(name: StringName, value: Variant) -> void:
	to.set(name, value)

func assign(name: StringName, value: Variant) -> void:
	to[name] = value

func write_gone(name: StringName) -> void:
	var gone: Variant = Node.new()
	gone.free()
	to.set(name, gone)
	to[name] = gone

# The engine gets these two by reference, and `forget` changes them while the hooks are asked.
var key: StringName
var held: Variant

func keep(name: String, value: Variant) -> void:
	key = StringName(name + "_own")
	held = value

func forget() -> void:
	key = &"gone"
	held = null

func take_own() -> void:
	print(to[key])

func read_own() -> void:
	print(to.get(key))

func assign_own() -> void:
	to[key] = held

func write_own() -> void:
	to.set(key, held)
