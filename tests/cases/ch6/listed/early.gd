extends Node2D

@export var count: int = 1
@export_group("Look", "look_")
@export var look_size: Vector2 = Vector2.ONE
@export var look_tint: Color = Color.RED
@export_subgroup("Fine")
@export var grain: float = 0.5
@export_storage var kept: int = 3
