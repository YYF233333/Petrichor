extends Node
func _ready():
	var a = get_parent().get_child(0).call("reasons")
	var b = get_parent().get_child(1).call("reasons")
	print(is_same(a, b), " ", a.is_read_only())
	print(a.get_typed_key_builtin() == TYPE_STRING, " ", a.get_typed_value_builtin() == TYPE_INT)
