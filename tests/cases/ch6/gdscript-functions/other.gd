extends Node

var to
var held: Callable

func plain_lambda() -> Callable:
	return func(): return 7

func typed_lambda() -> Callable:
	return func() -> int: return 7

func plus_lambda() -> Callable:
	return func(n: int) -> int: return n + 1

func seven() -> int:
	return 7

func method() -> Callable:
	return seven

func same(c: Callable) -> Callable:
	return c

func bound(c: Callable, x: Variant) -> Callable:
	return c.bind(x)

func unbound(c: Callable) -> Callable:
	return c.unbind(1)

func keep(c: Callable) -> void:
	held = c

func kept() -> Callable:
	return held

func run(c: Callable) -> Variant:
	return c.call()

func run_with(c: Callable, x: Variant) -> Variant:
	return c.call(x)

func ask(c: Callable) -> Variant:
	return to.ask(c)

func ask_far(c: Callable) -> void:
	to.ask_far(c)

func pass_maybe(c: Variant) -> Variant:
	return to.maybe(c)

func give() -> int:
	return to.give().call(4)

func write(name: StringName, v: Variant) -> void:
	to.set(name, v)

func assign(c: Callable) -> int:
	to.cb = c
	return to.cb.call()

func listen() -> void:
	to.asked.connect(func(c: Callable): print("outside ", c.call()))

func send(c: Callable) -> void:
	to.asked.emit(c)

func arguments(name: StringName) -> String:
	for m in to.get_method_list():
		if m["name"] == name:
			return "%s %s" % [m["args"].map(func(a): return type_string(a["type"])), type_string(m["return"]["type"])]
	return "not there"

func listed() -> void:
	print("ask ", arguments("ask"))
	print("give ", arguments("give"))
	for p in to.get_property_list():
		if p["name"] == "cb":
			print("cb ", type_string(p["type"]))
	for s in to.get_signal_list():
		if s["name"] == "asked":
			print("asked ", type_string(s["args"][0]["type"]))
