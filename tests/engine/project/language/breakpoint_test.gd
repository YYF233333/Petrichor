extends Node

# Run under the local debugger with a breakpoint in breakpoint.pet (run.py):
#   godot --headless -d --breakpoints res://language/breakpoint.pet:8 --path . res://language/breakpoint.tscn


func _ready() -> void:
	var target: Node = load("res://language/breakpoint.pet").new()
	add_child(target)
	print("breakpoint: step returned ", target.step(20))
	# A program error breaks before the stack unwinds.
	var quotient: int = target.divide(1, 0)
	print("breakpoint: divide returned ", quotient)
	# The breakpoint also stops a call on another thread, as in GDScript.
	var thread := Thread.new()
	thread.start(Callable(target, "step").bind(3))
	print("breakpoint: step on a thread returned ", thread.wait_to_finish())
	print("breakpoint: sides returned ", target.sides())
	print("breakpoint: pause returned ", target.pause())
	get_tree().quit()
