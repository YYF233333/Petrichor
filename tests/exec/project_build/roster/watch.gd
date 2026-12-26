extends Node

func _ready():
	var roster = get_node("Roster")
	for p in roster.get_property_list():
		if p.name == "party":
			print(p.hint == PROPERTY_HINT_TYPE_STRING, " ", p.hint_string)
	roster.targets["first"] = get_node("Target")
	var saved := PackedScene.new()
	saved.pack(self)
	var copy := saved.instantiate()
	print(copy.get_node("Roster").targets["first"] == copy.get_node("Target"))
	copy.free()
