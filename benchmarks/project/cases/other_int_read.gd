extends RefCounted

class Holder:
	var count := 7

func run(n: int) -> int:
	var holder: Holder = Holder.new()
	var total := 0
	for i in n:
		total += holder.count
	return total
