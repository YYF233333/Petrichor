extends RefCounted

func run(n: int) -> int:
	var total := 0
	for i in n:
		total += Engine.get_frames_drawn()
	return total
