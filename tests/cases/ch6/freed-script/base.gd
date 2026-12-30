extends Node

@warning_ignore("native_method_override")
func add_child(node, _a = false, _b = 0):
	print("taken ", is_instance_valid(node))

@warning_ignore("native_method_override")
func callv(_method, items):
	print("listed ", is_instance_valid(items[0]))
	return null
