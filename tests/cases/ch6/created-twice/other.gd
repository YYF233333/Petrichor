extends RefCounted

func create(v, name):
	return Callable.create(v, name)

func seen(c):
	return [c.hash(), str(c), c.get_argument_count(), c.is_valid(), c.is_null(), c.is_custom(), c.is_standard(),
			c.get_object() == null, c.get_object_id(), c.get_bound_arguments(), c.get_unbound_arguments_count()]

func method_of(c):
	return c.get_method()

func equal(a, b):
	return a == b

func call_with(c, args):
	return c.callv(args)
