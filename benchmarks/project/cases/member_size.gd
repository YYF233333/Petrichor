extends RefCounted

var items: Array[int] = [1, 2, 3]

func run(n: int) -> int:
	var total := 0
	for i in n:
		total += items.size()
	return total
