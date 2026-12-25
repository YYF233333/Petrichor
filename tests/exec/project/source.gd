extends "res://checks.gd"

# What the scripts of tests/exec/pet do, in GDScript.
class Mover:
	extends Node2D

	func _process(delta: float) -> void:
		position.x += 100.0 * delta

# It keeps what the script prints, so that a number that is printed comes from the script.
class Countdown:
	extends Node
	var hp := 10
	var counted := []

	func _process(_delta: float) -> void:
		hp -= 1
		counted.append(hp)

class Spinner:
	extends Node2D
	var speed: float = 40.0

	func _process(delta: float) -> void:
		rotation += speed * delta

class Reacher:
	extends Node2D

	func _ready() -> void:
		var arm: Node2D = $Arm
		arm.position = Vector2(3, 4)

# The numbers that are printed while it is added as a logger.
class Numbers:
	extends Logger
	var said := []

	func _log_message(message: String, _error: bool) -> void:
		if message.strip_edges().is_valid_int():
			said.append(message.strip_edges().to_int())


# Nodes with a script of tests/exec/pet, each with its twin in GDScript.
var pairs := {}
var numbers := Numbers.new()
var divided := Errors.new()
var scene: Node
var divider: Node
var frames := 0


# tests/exec/source.py builds the scripts in the editor, with this scene, before this game starts.
func _initialize() -> void:
	OS.add_logger(numbers)
	OS.add_logger(divided)
	scene = (load("res://pet/scene.tscn") as PackedScene).instantiate()
	for name: String in ["move", "count", "divide", "spin", "child"]:
		check((scene.get_node(name).get_script() as Script).can_instantiate(), "tests/exec/pet/%s.pet has a program that loads" % name)
	# Its second frame is an error, so it has no twin.
	divider = scene.get_node("divide")
	root.add_child(scene)
	add_twin("move", Mover.new())
	add_twin("count", Countdown.new())
	var spinner := Spinner.new()
	spinner.speed = 2.5
	add_twin("spin", spinner)
	var reacher := Reacher.new()
	var arm := Node2D.new()
	arm.name = "Arm"
	reacher.add_child(arm)
	add_twin("child", reacher)


func add_twin(name: String, twin: Node) -> void:
	pairs[name] = [scene.get_node(name), twin]
	root.add_child(twin)


# After ten frames.
func same_as_twins() -> void:
	OS.remove_logger(numbers)
	OS.remove_logger(divided)
	var by_zero := divided.places.filter(func(place: Array) -> bool: return "IntDivByZero" in place[0])
	check(by_zero == [["ProgramError: IntDivByZero", "_process", "res://pet/divide.pet", 10]], "12 / parts names its file and line where parts is 0: %s" % [by_zero])
	check(divider.get("rounds") == 9 and divider.get("share") == 12 / -8, "that frame ends there, and the others go on: %s, %s" % [divider.get("rounds"), divider.get("share")])
	var same := func(name: String, of: Callable) -> void:
		var got: Variant = of.call(pairs[name][0])
		var want: Variant = of.call(pairs[name][1])
		check(got == want, "after ten frames %s.pet did what GDScript does: %s, %s" % [name, got, want])
	check(pairs["move"][0].position.x > 0 and pairs["spin"][0].rotation > 0, "the nodes of move.pet and spin.pet moved at all")
	same.call("move", func(node: Node2D) -> Vector2: return node.position)
	same.call("count", func(node: Node) -> int: return node.get("hp"))
	same.call("spin", func(node: Node2D) -> float: return node.rotation)
	same.call("child", func(node: Node2D) -> Vector2: return node.get_node("Arm").position)
	check(numbers.said == pairs["count"][1].counted, "count.pet prints the numbers that GDScript counts: %s" % [numbers.said])


func _process(_delta: float) -> bool:
	if Engine.get_process_frames() > 600:
		printerr("FAIL a script error above kept the checks from their end")
		quit(1)
		return false
	if frames == 10:
		same_as_twins()
		print("%d failed" % failures)
		quit(failures)
	frames += 1
	return false
