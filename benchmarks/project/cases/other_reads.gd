extends RefCounted

class Holder:
	var items: Array[int] = []

func run(n: int) -> int:
	var holder: Holder = Holder.new()
	holder.items.resize(n)
	holder.items.fill(1)
	var total := 0
	for i in n:
		total += holder.items[i]
	return total
