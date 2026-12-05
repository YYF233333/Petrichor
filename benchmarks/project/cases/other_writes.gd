extends RefCounted

class Holder:
	var items: Array[int] = []

func run(n: int) -> int:
	var holder: Holder = Holder.new()
	holder.items.resize(n)
	for i in n:
		holder.items[i] = i
	return holder.items[n - 1]
