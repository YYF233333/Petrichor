extends RefCounted

const Statics = preload("res://statics.gd")

func run(n: int) -> int:
	var total := 0
	for i in n:
		total += Statics.identity(i)
	return total
