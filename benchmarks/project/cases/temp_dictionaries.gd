extends RefCounted

func run(n: int) -> int:
	var total := 0
	for i in n:
		var entry: Dictionary[String, int] = {"id": i}
		total += entry.size()
	return total
