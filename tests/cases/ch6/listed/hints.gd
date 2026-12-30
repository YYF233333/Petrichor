extends Node2D

enum Kind { LOW_LEVEL, HIGH = 4 }

class Part extends Resource:
	pass

class Piece extends Node2D:
	pass

@export var flag: bool = false
@export var count: int = 1
@export var ratio: float = 0.5
@export var title: String = ""
@export var key: StringName = &""
@export var way: NodePath = ^""
@export var cell: Vector2i = Vector2i(1, 2)
@export var tint: Color = Color.RED
@export var any: Variant
@export var kind: Kind = Kind.HIGH
@export var image: Texture2D = null
@export var part: Part = null
@export var scene: PackedScene = null
@export var node: Node2D = null
@export var piece: Piece = null
@export var bare: Array = []
@export var ints: Array[int] = []
@export var kinds: Array[Kind] = []
@export var images: Array[Texture2D] = []
@export var parts: Array[Part] = []
@export var nodes: Array[Node2D] = []
@export var table: Dictionary = {}
@export var by_name: Dictionary[String, int] = {}
@export var images_by_name: Dictionary[String, Texture2D] = {}
@export_storage var only_stored: int = 1
@export_custom(PROPERTY_HINT_RANGE, "0,10") var ranged: int = 1
