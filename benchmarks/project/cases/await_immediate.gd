extends RefCounted

signal never

func immediate(suspend: bool) -> int:
	if suspend:
		await never
	return 1

func run(n: int) -> int:
	var total := 0
	for i in n:
		total += await immediate(false)
	return total
