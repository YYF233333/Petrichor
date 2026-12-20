extends SceneTree

# The machine stack of reentry through the engine on a thread whose stack has
# a given size: `stack.gd -- <bytes> <reentries>` sends the notification that
# reenters that many times on such a thread, and prints the stack each layer
# took. A stack too small for the layers ends the process.

func _initialize() -> void:
	PetExecTest.allow_unadmitted(true)
	var args := OS.get_cmdline_user_args()
	var bytes := int(args[0])
	var layers := int(args[1])
	var o: Object = load("res://k/exec-k-step1-reenter.petk").new()
	PetExecTest.record_stack(true)
	PetExecTest.notify_on_thread(bytes, o, 100000 + layers)
	var marks := PetExecTest.stack_marks()
	PetExecTest.record_stack(false)
	var count := marks.size() / 2
	print("thread stack %d bytes: %d reentries to depth %d, %.1f bytes a layer, %d bytes in all" % [bytes, count, marks[marks.size() - 1], (marks[0] - marks[marks.size() - 2]) / float(count - 1), marks[0] - marks[marks.size() - 2]])
	o.free()
	quit(0)
