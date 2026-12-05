extends RefCounted

var text := "petrichor"

func run(n: int) -> int:
	var total := 0
	for i in n:
		total += text.length()
	return total
