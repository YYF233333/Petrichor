extends "res://base.gd"

enum Kind { LOW_LEVEL, B }
const BASE := 3
const LEAST := mini(1, 2)

@export var minus: int = -1
@export var sum: int = BASE * 2 + 1
@export var chosen: int = 1 if BASE > 2 else 2
@export var least: int = mini(1, 2)
@export var by_const: int = LEAST
@export var most: int = maxi(1, 2)
@export var absolute: int = absi(-3)
@export var lower: float = minf(1.0, 2.0)
@export var half: float = 3
@export var doubled: Vector2 = Vector2(1, 2) * 2.0
@export var one: Vector2 = Vector2.ONE
@export var red: Color = Color.RED
@export var joined: String = "a" + "b"
@export var written: String = "%d" % 3
@export var way: NodePath = ^"../a"
@export var kind: Kind = Kind.B
@export var places: Array[Vector2] = [Vector2(1, 2)]
@export var scene: PackedScene = preload("res://box.tscn")
@export var curve: Curve = preload("res://curve.tres")
@export var speed: float = 1.5
@export var level: int = 3
@export var tag: String = "t"
@export var names: Array[String] = ["d"]
@export var xs: Array[float] = [0.5]
@export var ds: Dictionary[String, int] = {"d": 1}
@export var bare: Array = [1]
@export var tex: Texture2D
@export var plain: Vector3
@export var empty: Array[String]
@export var opt: Variant = 4
