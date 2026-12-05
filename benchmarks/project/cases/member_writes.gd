extends RefCounted

var items: Array[int] = []

func run(n: int) -> int:
	items.resize(n)
	for i in n:
		items[i] = i
	return items[n - 1]
