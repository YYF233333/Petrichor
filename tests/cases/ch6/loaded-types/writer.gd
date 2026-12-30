extends RefCounted

func write(to: Object, name: StringName, value: Variant) -> void:
	to.set(name, value)
