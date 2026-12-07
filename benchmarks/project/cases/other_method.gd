extends RefCounted

class Holder:
	var count := 7

	func value() -> int:
		return count

func run(n: int) -> int:
	var holder: Holder = Holder.new()
	var total := 0
	for i in n:
		total += holder.value()
	return total
