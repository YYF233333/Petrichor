extends RefCounted

func run(n: int) -> int:
	var total := 0
	for i in n:
		total += Global.get_child_count()
	return total
