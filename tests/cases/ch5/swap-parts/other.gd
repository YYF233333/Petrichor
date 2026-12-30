extends Object

# Says when the script instance that has it is gone.
class Held:
	func _notification(what: int) -> void:
		if what == NOTIFICATION_PREDELETE:
			print("gd lets go")

var held := Held.new()
var size: int = 3

func _init() -> void:
	print("gd made")
