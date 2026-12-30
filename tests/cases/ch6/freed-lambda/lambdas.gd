extends RefCounted

func plain():
	return func(v): print("plain ", is_instance_valid(v))

# The name is that of a method of the engine.
func named():
	return func add_child(v): print("named ", is_instance_valid(v))

func listed():
	return func callv(method, items): print("listed ", method, " ", is_instance_valid(items[0]))
