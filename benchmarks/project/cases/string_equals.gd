extends RefCounted

func run(n: int) -> bool:
	var text := "hello"
	var same := false
	for i in n:
		same = text == "hello"
	return same
