extends Node2D

enum Kind { LOW_A, HIGH = 5, SAME = 5, KP_0 = -1, HTTPServer2D = 8 }

class In:
	enum Kind { A }

@export var key: Key = KEY_A
@export var code: Error = OK
@export var mode: Node.ProcessMode = Node.PROCESS_MODE_ALWAYS
@export var axis: Vector3.Axis = Vector3.AXIS_X
@export var holds: Variant.Type = TYPE_INT
@export var kind: Kind = Kind.HIGH
@export var kind_within: In.Kind = In.Kind.A
@export var bytes: PackedByteArray
@export var ints: PackedInt32Array
@export var longs: PackedInt64Array
@export var floats: PackedFloat32Array
@export var doubles: PackedFloat64Array
@export var texts: PackedStringArray
@export var places: PackedVector2Array
@export var points: PackedVector3Array
@export var colors: PackedColorArray
@export var fours: PackedVector4Array
@export var keys: Array[Key] = []
@export var modes: Array[Node.ProcessMode] = []
@export var axes: Array[Vector3.Axis] = []
@export var kinds: Array[Kind] = []
@export var kinds_within: Array[In.Kind] = []
@export var packs: Array[PackedInt32Array] = []
@export var anys: Array[Variant] = []
@export var key_by_text: Dictionary[String, Key] = {}
@export var int_by_key: Dictionary[Key, int] = {}
@export var mode_by_key: Dictionary[Key, Node.ProcessMode] = {}
@export var key_by_kind: Dictionary[Kind, Key] = {}
@export var ints_by_text: Dictionary[String, PackedInt32Array] = {}
@export var any_by_text: Dictionary[String, Variant] = {}

@export_storage var kept_int: int = 1
@export_storage var kept_key: Key = KEY_A
@export_storage var kept_mode: Node.ProcessMode = Node.PROCESS_MODE_ALWAYS
@export_storage var kept_axis: Vector3.Axis = Vector3.AXIS_X
@export_storage var kept_kind: Kind = Kind.HIGH
@export_storage var kept_kind_within: In.Kind = In.Kind.A
@export_storage var kept_bytes: PackedByteArray
@export_storage var kept_ints: PackedInt32Array
@export_storage var kept_texts: PackedStringArray
@export_storage var kept_numbers: Array[int] = []
@export_storage var kept_keys: Array[Key] = []
@export_storage var kept_modes: Array[Node.ProcessMode] = []
@export_storage var kept_kinds: Array[Kind] = []
@export_storage var kept_packs: Array[PackedInt32Array] = []
@export_storage var kept_images: Array[Texture2D] = []
@export_storage var kept_anys: Array[Variant] = []
@export_storage var kept_bare: Array = []
@export_storage var kept_table: Dictionary = {}
@export_storage var kept_int_by_text: Dictionary[String, int] = {}
@export_storage var kept_mode_by_key: Dictionary[Key, Node.ProcessMode] = {}
@export_storage var kept_key_by_kind: Dictionary[Kind, Key] = {}
@export_storage var kept_any_by_text: Dictionary[String, Variant] = {}
@export_storage var kept_image_by_text: Dictionary[String, Texture2D] = {}

@export_custom(PROPERTY_HINT_RANGE, "0,10") var custom_key: Key = KEY_A
@export_custom(PROPERTY_HINT_RANGE, "0,10") var custom_mode: Node.ProcessMode = Node.PROCESS_MODE_ALWAYS
@export_custom(PROPERTY_HINT_RANGE, "0,10") var custom_kind: Kind = Kind.HIGH
@export_custom(PROPERTY_HINT_NONE, "", PROPERTY_USAGE_STORAGE) var custom_quiet: Key = KEY_A
@export_custom(PROPERTY_HINT_RANGE, "0,10") var custom_ints: PackedInt32Array
@export_custom(PROPERTY_HINT_RANGE, "0,10") var custom_texts: PackedStringArray
@export_custom(PROPERTY_HINT_TYPE_STRING, "2/1:0,10") var custom_numbers: Array[int] = []
@export_custom(PROPERTY_HINT_NONE, "") var custom_keys: Array[Key] = []
@export_custom(PROPERTY_HINT_NONE, "a;b") var custom_key_by_text: Dictionary[String, Key] = {}
