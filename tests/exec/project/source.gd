extends "res://checks.gd"

# What the scripts of tests/exec/pet do, in GDScript.
class Mover:
	extends Node2D

	func _process(delta: float) -> void:
		position.x += 100.0 * delta

class Countdown:
	extends Node
	var hp := 10

	func _process(_delta: float) -> void:
		hp -= 1
		print(hp)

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
var divider: Node
var frames := 0


# tests/exec/source.py builds the scripts in the editor before this game starts.
func _initialize() -> void:
	OS.add_logger(numbers)
	OS.add_logger(divided)
	pair("move", Node2D.new(), Mover.new())
	pair("count", Node.new(), Countdown.new())
	pair("child", Node2D.new(), Reacher.new())
	# Its second frame is an error, so it has no twin.
	divider = Node.new()
	divider.set_script(load("res://pet/divide.pet"))
	root.add_child(divider)
	# In a scene, which sets the exported speed.
	store("res://pet/spin.tscn", """[gd_scene load_steps=2 format=3]
[ext_resource type="Script" path="res://pet/spin.pet" id="1"]
[node name="Spin" type="Node2D"]
script = ExtResource("1")
speed = 2.5
""".to_utf8_buffer())
	var spinner := Spinner.new()
	spinner.speed = 2.5
	add_pair("spin", (load("res://pet/spin.tscn") as PackedScene).instantiate(), spinner)


func store(path: String, bytes: PackedByteArray) -> void:
	FileAccess.open(path, FileAccess.WRITE).store_buffer(bytes)


func pair(name: String, node: Node, twin: Node) -> void:
	var script: Script = load("res://pet/%s.pet" % name)
	check(script != null, "tests/exec/pet/%s.pet loads from its source" % name)
	for each: Node in [node, twin]:
		var arm := Node2D.new()
		arm.name = "Arm"
		each.add_child(arm)
	node.set_script(script)
	add_pair(name, node, twin)


func add_pair(name: String, node: Node, twin: Node) -> void:
	pairs[name] = [node, twin]
	root.add_child(node)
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
	check(numbers.said.slice(0, 6) == [9, 9, 8, 8, 7, 7], "count.pet prints its numbers as GDScript does, in the same frames: %s" % [numbers.said])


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
