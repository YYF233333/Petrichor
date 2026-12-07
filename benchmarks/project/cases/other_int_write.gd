extends RefCounted

class Holder:
	var count := 7

func run(n: int) -> int:
	var holder: Holder = Holder.new()
	for i in n:
		holder.count = i
	return holder.count
