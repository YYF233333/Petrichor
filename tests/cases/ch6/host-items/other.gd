extends Node

var to: Object

func run_first(fs: Array) -> String:
	return "%s %s %s" % [fs.is_typed(), fs.get_typed_builtin() == TYPE_CALLABLE, fs[0].call()]

func push_lambda(fs: Array) -> void:
	fs.append(func(): return 99)

func make_bad_callables() -> Array[Callable]:
	var xs: Array[Callable] = [func(): return 9]
	return xs

func make_good_callables(f: Callable) -> Array[Callable]:
	var xs: Array[Callable] = [f]
	return xs

func make_bad_dict() -> Dictionary[String, Callable]:
	var d: Dictionary[String, Callable] = {"a": func(): return 9}
	return d

func make_good_dict(f: Callable) -> Dictionary[String, Callable]:
	var d: Dictionary[String, Callable] = {"a": f}
	return d

func make_objects(items: Array) -> Array[Object]:
	var xs: Array[Object] = []
	for item in items:
		xs.append(item)
	return xs

func push_node(xs: Array, n: Node) -> void:
	xs.append(n)

func describe_array(xs: Array) -> String:
	return "%s %s %s %s" % [xs.is_typed(), xs.get_typed_builtin() == TYPE_OBJECT, xs.get_typed_class_name(), xs.get_typed_script() == null]

func pass_funcs(fs: Array[Callable]) -> Variant:
	return to.call("takes_funcs", fs)

func pass_dict(d: Dictionary[String, Callable]) -> Variant:
	return to.call("takes_dict", d)

func pass_ifaces(xs: Array[Object]) -> Variant:
	return to.call("takes_ifaces", xs)

func pass_maybe(xs: Array[Object]) -> Variant:
	return to.call("takes_maybe", xs)

func write_prop(name: StringName, v: Variant) -> void:
	to.set(name, v)

func method_info(name: StringName) -> Dictionary:
	for m in to.get_method_list():
		if m["name"] == name:
			return m
	return {}

func prop_info(name: StringName) -> Dictionary:
	for p in to.get_property_list():
		if p["name"] == name:
			return p
	return {}

func check_manifest() -> void:
	var tf_arg: Dictionary = method_info("takes_funcs")["args"][0]
	print("takes_funcs: ", tf_arg["hint"] == PROPERTY_HINT_ARRAY_TYPE, " ", tf_arg["hint_string"])
	var gf_ret: Dictionary = method_info("give_funcs")["return"]
	print("give_funcs: ", gf_ret["hint"] == PROPERTY_HINT_ARRAY_TYPE, " ", gf_ret["hint_string"])
	var sf: Dictionary = prop_info("stored_funcs")
	print("stored_funcs: ", sf["hint"] == PROPERTY_HINT_ARRAY_TYPE, " ", sf["hint_string"])
	var ti_arg: Dictionary = method_info("takes_ifaces")["args"][0]
	print("takes_ifaces: ", ti_arg["hint"] == PROPERTY_HINT_ARRAY_TYPE, " ", ti_arg["hint_string"])
	var td_arg: Dictionary = method_info("takes_dict")["args"][0]
	print("takes_dict: ", td_arg["hint"] == PROPERTY_HINT_DICTIONARY_TYPE, " ", td_arg["hint_string"])
