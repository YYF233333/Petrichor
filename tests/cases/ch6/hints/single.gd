extends Node2D

@export_range(0, 1) var range_int: int
@export_range(0, 1) var range_ints: Array[int] = []
@export_range(0, 10, 2, "or_greater") var range_floats: Array[float] = []
@export_range(0, 1) var range_bytes: PackedByteArray
@export_range(0, 1) var range_int32s: PackedInt32Array
@export_range(0, 1) var range_int64s: PackedInt64Array
@export_range(0, 1) var range_float32s: PackedFloat32Array
@export_range(0, 1) var range_float64s: PackedFloat64Array
@export_range(0, 1) var range_by_int: Dictionary[int, String] = {}
@export_range(0, 1) var range_by_float: Dictionary[float, int] = {}
@export_range(0, 1) var range_any: Variant

@export_enum("A", "B:3") var enum_ints: Array[int] = []
@export_enum("A", "B:3") var enum_texts: Array[String] = []
@export_enum("A", "B:3") var enum_names: Array[StringName] = []
@export_enum("A", "B:3") var enum_int32s: PackedInt32Array
@export_enum("A", "B:3") var enum_packed_texts: PackedStringArray
@export_enum("A", "B:3") var enum_by_text: Dictionary[String, int] = {}
@export_enum("A", "B:3") var enum_by_name: Dictionary[StringName, int] = {}
@export_enum("A", "B:3") var enum_by_int: Dictionary[int, String] = {}
@export_enum("A", "B:3") var enum_any: Variant

@export_flags("A", "B") var flags_float: float
@export_flags("A", "B") var flags_ints: Array[int] = []
@export_flags("A", "B:4") var flags_floats: Array[float] = []
@export_flags("A", "B") var flags_int64s: PackedInt64Array
@export_flags("A", "B") var flags_float32s: PackedFloat32Array
@export_flags("A", "B") var flags_by_int: Dictionary[int, String] = {}
@export_flags("A", "B") var flags_by_float: Dictionary[float, String] = {}
@export_flags("A", "B") var flags_any: Variant

@export_flags_2d_render var render_2d_float: float
@export_flags_2d_render var render_2d_ints: Array[int] = []
@export_flags_2d_physics var physics_2d_ints: Array[int] = []
@export_flags_2d_physics var physics_2d_float32s: PackedFloat32Array
@export_flags_2d_navigation var navigation_2d_ints: Array[int] = []
@export_flags_3d_render var render_3d_any: Variant
@export_flags_3d_physics var physics_3d_ints: PackedInt32Array
@export_flags_3d_navigation var navigation_3d_by_int: Dictionary[int, String] = {}
@export_flags_avoidance var avoidance_ints: Array[int] = []
@export_flags_avoidance var avoidance_float: float

@export_exp_easing var easing_int: int
@export_exp_easing("attenuation") var easing_falling_int: int
@export_exp_easing var easing_ints: Array[int] = []
@export_exp_easing("attenuation") var easing_floats: Array[float] = []
@export_exp_easing var easing_int32s: PackedInt32Array
@export_exp_easing var easing_by_float: Dictionary[float, int] = {}
@export_exp_easing var easing_any: Variant

@export_file("*.txt") var file_texts: Array[String] = []
@export_file var file_packed: PackedStringArray
@export_file("*.txt", "*.md") var file_by_text: Dictionary[String, int] = {}
@export_file("*.txt") var file_any: Variant
@export_file_path("*.txt") var path_texts: Array[String] = []
@export_file_path var path_any: Variant
@export_dir var dir_texts: Array[String] = []
@export_dir var dir_any: Variant
@export_global_file("*.txt") var global_file_packed: PackedStringArray
@export_global_file("*.txt") var global_file_any: Variant
@export_global_dir var global_dir_texts: Array[String] = []
@export_global_dir var global_dir_by_text: Dictionary[String, int] = {}

@export_multiline var lines_texts: Array[String] = []
@export_multiline("monospace") var lines_packed: PackedStringArray
@export_multiline var lines_tables: Array[Dictionary] = []
@export_multiline var lines_table: Dictionary = {}
@export_multiline var lines_by_text: Dictionary[String, int] = {}

@export_placeholder("Na, me") var grey_texts: Array[String] = []
@export_placeholder("Na, me") var grey_packed: PackedStringArray
@export_placeholder("Na, me") var grey_by_text: Dictionary[String, int] = {}
@export_placeholder("Na, me") var grey_any: Variant

@export_color_no_alpha var solid_colors: Array[Color] = []
@export_color_no_alpha var solid_packed: PackedColorArray
@export_color_no_alpha var solid_by_color: Dictionary[Color, int] = {}
@export_color_no_alpha var solid_any: Variant

@export_node_path("Button") var way_paths: Array[NodePath] = []
@export_node_path var way_any_node: Array[NodePath] = []
@export_node_path("Button", "Timer") var way_by_path: Dictionary[NodePath, int] = {}
@export_node_path("Button") var way_any: Variant
