extends RefCounted

func run(n: int) -> int:
	var total := 0
	for i in n:
		var pair: Array[int] = [i, 1]
		total += pair.size()
	return total
