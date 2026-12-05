extends RefCounted

class Holder:
	var items: Array[int] = [1, 2, 3]

func run(n: int) -> int:
	var holder: Holder = Holder.new()
	var total := 0
	for i in n:
		total += holder.items.size()
	return total
