extends Node

func _ready():
	var gate = get_parent().get_child(0)
	print(gate.get("state"), " ", gate.get("previous"))
	print(gate.call("change", 3.0))
	print(gate.get("state"), " ", gate.get("previous"))
	for p in gate.get_property_list():
		if p.name == "state":
			print(p.hint == PROPERTY_HINT_ENUM, " ", p.hint_string)
