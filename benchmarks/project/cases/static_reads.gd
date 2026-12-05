extends RefCounted

static var items: Array[int] = []

func run(n: int) -> int:
	items.resize(n)
	items.fill(1)
	var total := 0
	for i in n:
		total += items[i]
	return total
