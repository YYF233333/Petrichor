# https://github.com/jegor377/godot-gdgifexporter/blob/76bd1f8b3f47ffe977a20673c13a0e16de7c5e61/gdgifexporter/quantization/median_cut.gd
# lines 7 to 109. MIT License, Copyright (c) 2020 Igor Santarek: see README.md.

extends RefCounted


func longest_axis(colors: Array) -> int:
	var start: PackedInt32Array = [255, 255, 255]
	var end: PackedInt32Array = [0, 0, 0]
	for color in colors:
		for i in 3:
			start[i] = mini(color[i], start[i])
			end[i] = maxi(color[i], end[i])

	var max_r := end[0] - start[0]
	var max_g := end[1] - start[1]
	var max_b := end[2] - start[2]

	if max_r > max_g:
		if max_r > max_b:
			return 0
	else:
		if max_g > max_b:
			return 1
	return 2


func get_median(colors: Array) -> Vector3:
	return colors[colors.size() >> 1]


func median_cut(colors: Array) -> Array:
	var axis := longest_axis(colors)

	var axis_sort := []
	for color in colors:
		axis_sort.append(color[axis])
	axis_sort.sort()

	var cut := axis_sort.size() >> 1
	var median: int = axis_sort[cut]
	axis_sort = []

	var left_colors := []
	var right_colors := []

	for color in colors:
		if color[axis] < median:
			left_colors.append(color)
		else:
			right_colors.append(color)

	return [left_colors, right_colors]


func average_color(bucket: Array) -> Array:
	var r := 0
	var g := 0
	var b := 0
	for color in bucket:
		r += color[0]
		g += color[1]
		b += color[2]
	return [r / bucket.size(), g / bucket.size(), b / bucket.size()]


func average_colors(buckets: Array) -> Dictionary:
	var avg_colors := {}
	for bucket in buckets:
		if bucket.size() > 0:
			avg_colors[average_color(bucket)] = avg_colors.size()
	return avg_colors


func remove_smallest_bucket(buckets: Array) -> Array:
	if buckets.size() == 0:
		return buckets
	var i_of_smallest_bucket := 0
	for i in range(buckets.size()):
		if buckets[i].size() < buckets[i_of_smallest_bucket].size():
			i_of_smallest_bucket = i
	buckets.remove_at(i_of_smallest_bucket)
	return buckets


func remove_empty_buckets(buckets: Array) -> Array:
	if buckets.size() == 0:
		return buckets

	var i := buckets.find([])
	while i != -1:
		buckets.remove_at(i)
		i = buckets.find([])

	return buckets


# --- What is called.

func main() -> void:
	var colors := [[255, 0, 0], [250, 10, 5], [0, 0, 200], [10, 250, 0], [0, 255, 20], [5, 5, 255], [128, 128, 128]]
	print(longest_axis(colors), " ", longest_axis([[1, 2, 3], [1, 9, 3]]), " ", longest_axis([[1, 2, 3]]))
	var buckets := [colors]
	for i in 3:
		var next := []
		for bucket in buckets:
			next += median_cut(bucket)
		buckets = next
		print(buckets)
	buckets = remove_empty_buckets(buckets)
	print(buckets.size(), " ", average_colors(buckets))
	print(remove_smallest_bucket(buckets).size(), " ", remove_smallest_bucket([]))
