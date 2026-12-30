@tool
extends Node

@export var key: Key = KEY_A
@export var ints: PackedInt32Array = PackedInt32Array([9])
@export_range(0, 1) var levels: Array[int] = [0]
@export var one: Sprite2D


static func matches_rows(ship: Node) -> bool:
	var rows: Array = ship.get_script().get_script_property_list()
	for row in load("res://ship.gd").get_script_property_list():
		if row.usage & PROPERTY_USAGE_EDITOR and not rows.has(row):
			print("missing row ", row)
			return false
	return true


static func edited(ship: Node) -> Dictionary:
	var numbers: Array[int] = [1]
	return {"key": KEY_B, "ints": PackedInt32Array([2, 4]), "levels": numbers, "one": ship.get_node("B")}
