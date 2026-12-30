extends SceneTree


func _initialize() -> void:
	var node = load("res://main.tscn").instantiate()
	var child = load("res://child.tscn").instantiate()
	var item = load("res://item.tres")
	var ok: bool = node.get("hit/at") == Vector2i(4, 5) and node.get("hit/damage") == 17 and node.get("hp") == 17
	ok = ok and child.get("hit/at") == Vector2i(1, 2) and child.get("hit/damage") == 21
	ok = ok and item.get("hit/damage") == 12 and item.parts[0].get("hit/at") == Vector2i(5, 6)
	ok = ok and item.hp == 17 and item.parts[0].hp == 17 and item.parts[0].opt == null
	const Reference := preload("res://ship.gd")
	var ship: Node = load("res://fleet.tscn").instantiate()
	ok = ok and Reference.matches_rows(ship)
	var fields := Reference.edited(ship)
	for key in fields:
		ok = ok and ship.get(key) == fields[key]
	ship.free()
	for path in ["res://nested.tscn", "res://derived.tscn", "res://outer.tscn"]:
		var root: Node = load(path).instantiate()
		var deep := root.get_node("Links/Deep" if path == "res://outer.tscn" else "Deep")
		ok = ok and deep.get("by_name") == {"a": deep.get_node("../A")} and deep.get("bag/by_name") == {"b": deep.get_node("B")}
		ok = ok and deep.get("level") == 7 and deep.get("tag") == "base" and deep.get("rolled") == 9
		root.free()
	print("game read back edits and ran defaults: ", ok)
	node.free()
	child.free()
	quit(int(not ok))
