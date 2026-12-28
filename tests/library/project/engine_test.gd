extends RefCounted

# Each row on the engine's own types against GDScript (engine_rows.py writes
# both), on values picked at random from a fixed seed.

const Rows := preload("res://engine.gd")
const RUNS := 12

var gdscript := Rows.new()
var values := {}
var rng := RandomNumberGenerator.new()

func run() -> int:
	rng.seed = 7
	fill()
	var program := RefCounted.new()
	program.set_script(PetExecTest.load_core_e("res://engine.e"))
	if program.get_script() == null:
		return 1
	# Both report an index outside and the like.
	Engine.print_error_messages = false
	var runs := 0
	var wrong := 0
	for n in Rows.ROWS.size():
		var row: Array = Rows.ROWS[n]
		for i in (1 if row[1].is_empty() else RUNS):
			var mine := []
			for j in row[1].size():
				mine.append(rng.randi_range(0, row[2] - 1) if j == 1 and row[2] else pick(row[1][j]))
			if (row[3] and not divides(mine[1])) or skipped(row[0], mine):
				continue
			var theirs := mine.duplicate(true)
			var shown := str(mine).left(200)
			var want = gdscript.call("f%d" % n, theirs)
			var got = program.callv(row[0], mine)
			runs += 1
			if not same(got, want):
				wrong += 1
				print("  %s%s: %s, not %s" % [row[0], shown, var_to_str(got).left(200), var_to_str(want).left(200)])
				break
			if not row[4] and not same(mine, theirs):
				wrong += 1
				print("  %s%s leaves %s, not %s" % [row[0], shown, str(mine).left(200), str(theirs).left(200)])
				break
	Engine.print_error_messages = true
	print("%d rows on the engine's types, %d asked, %d wrong; %d not compared" % [Rows.ROWS.size(), runs, wrong, Rows.LEFT_OUT.size()])
	return wrong

# Where GDScript has another answer or none: it takes no float of 0 as a divisor
# and an int only by its low 32 bits, and ends the program where these are 0
# (docs/engine-facts.md). The language says what comes out (spec §4.4.1).
func divides(by) -> bool:
	if by is int:
		return by != 0 and absi(by) < 1 << 31
	for x in (2 if by is Vector2i else 3 if by is Vector3i else 4):
		if by[x] == 0:
			return false
	return true

func skipped(name: String, v: Array) -> bool:
	if name.ends_with("i_div_float") and v[1] == 0:
		return true
	# var_to_bytes() ends the program at a text with no such character.
	if name.contains("replace_char") and (v[-1] < 1 or v[-1] > 1000):
		return true
	# These read a kind of value from a Variant that they do not take.
	if name in ["util_abs", "util_ceil", "util_floor", "util_round", "util_sign", "util_snapped", "util_lerp"]:
		return true
	for x in v:
		if x is int and absi(x) > 1000:
			for word in ["resize", "repeat", "pad", "insert", "indent", "decode", "encode"]:
				if name.contains(word):
					return true
	return false

func same(a, b) -> bool:
	return typeof(a) == typeof(b) and (var_to_bytes(a) == var_to_bytes(b) or var_to_str(a) == var_to_str(b))

func pick(t: String):
	var all: Array = values[t]
	var v = all[rng.randi_range(0, all.size() - 1)]
	return v.duplicate(true) if v is Array or v is Dictionary else (v.duplicate() if typeof(v) >= TYPE_PACKED_BYTE_ARRAY else v)

func f() -> float:
	return [0.0, -0.0, 1.0, -1.0, 0.5, 2.25, 100.0, 0.1, -3.75, 16777217.0, 1e-3][rng.randi_range(0, 10)]

func i() -> int:
	return [0, 1, -1, 2, 3, -7, 10, 100, 65535, -40000][rng.randi_range(0, 9)]

func fill() -> void:
	values["bool"] = [true, false]
	values["int"] = [0, 1, -1, 2, 3, 5, -7, 64, 255, 4294967296, 9223372036854775807]
	values["float"] = [0.0, -0.0, 1.0, -1.0, 0.5, 0.1, 2.75, -3.3, 1e10, INF, NAN, 16777217.0]
	values["String"] = ["", "a", "Hallo Welt", "res://dir/file.tscn", "12.5", "-7", "äöü 日本", "a,b,,c", "0x1F", "%s and %d", "  pad\t", "snake_case_word"]
	values["StringName"] = [&"", &"name", &"äöü", &"Hallo Welt"]
	values["NodePath"] = [^"", ^"A/B:position:x", ^"/root/Main", ^"../X"]
	values["RID"] = [RID()]
	values["Variant"] = [null, 1, 2.5, "a", &"n", Vector2(1, 2), [1, 2], {"k": 1}, true]
	values["Array"] = [[], [1, 2, 3], ["a", 2.5, null], [3, 1, 2], [[1], [2]]]
	values["Dictionary"] = [{}, {"a": 1}, {1: "x", 2.5: null}]
	for t in ["Vector2", "Vector2i", "Rect2", "Rect2i", "Vector3", "Vector3i", "Transform2D", "Vector4", "Vector4i", "Plane", "Quaternion", "AABB", "Basis", "Transform3D", "Projection", "Color"]:
		values[t] = []
	for n in 12:
		values["Vector2"].append(Vector2(f(), f())); values["Vector2i"].append(Vector2i(i(), i()))
		values["Vector3"].append(Vector3(f(), f(), f())); values["Vector3i"].append(Vector3i(i(), i(), i()))
		values["Vector4"].append(Vector4(f(), f(), f(), f())); values["Vector4i"].append(Vector4i(i(), i(), i(), i()))
		values["Rect2"].append(Rect2(f(), f(), absf(f()), absf(f())))
		# get_area() multiplies 32 bits, and what is more differs by platform (engine 6b1d992 core/math/rect2i.h:49).
		values["Rect2i"].append(Rect2i(i(), i(), mini(absi(i()), 40000), mini(absi(i()), 40000)))
		values["Transform2D"].append(Transform2D(f(), Vector2(f(), f())))
		values["Plane"].append(Plane(Vector3(f(), f(), 1).normalized(), f()))
		values["Quaternion"].append(Quaternion.from_euler(Vector3(f(), f(), f())))
		values["AABB"].append(AABB(Vector3(f(), f(), f()), Vector3(absf(f()), absf(f()), absf(f()))))
		var b := Basis.from_euler(Vector3(f(), f(), f()))
		values["Basis"].append(b); values["Transform3D"].append(Transform3D(b, Vector3(f(), f(), f())))
		values["Projection"].append(Projection(Transform3D(b, Vector3(f(), f(), f()))))
		values["Color"].append(Color(absf(f()), 0.25, 0.5, 1))
	values["PackedByteArray"] = [PackedByteArray(), PackedByteArray([1, 2, 255, 0, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16])]
	values["PackedInt32Array"] = [PackedInt32Array(), PackedInt32Array([1, -2, 3])]
	values["PackedInt64Array"] = [PackedInt64Array(), PackedInt64Array([1, -2, 1 << 40])]
	values["PackedFloat32Array"] = [PackedFloat32Array(), PackedFloat32Array([1.5, -2, 0.1])]
	values["PackedFloat64Array"] = [PackedFloat64Array(), PackedFloat64Array([1.5, -2, 0.1])]
	values["PackedStringArray"] = [PackedStringArray(), PackedStringArray(["b", "a", "日本"])]
	values["PackedVector2Array"] = [PackedVector2Array(), PackedVector2Array([Vector2(1, 2), Vector2(-1, 0)])]
	values["PackedVector3Array"] = [PackedVector3Array(), PackedVector3Array([Vector3(1, 2, 3)])]
	values["PackedVector4Array"] = [PackedVector4Array(), PackedVector4Array([Vector4(1, 2, 3, 4)])]
	values["PackedColorArray"] = [PackedColorArray(), PackedColorArray([Color.RED, Color.BLUE])]
