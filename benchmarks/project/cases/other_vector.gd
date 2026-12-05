extends RefCounted

class Holder:
	var position := Vector2.ZERO

func run(n: int) -> int:
	var holder: Holder = Holder.new()
	for i in n:
		holder.position.x += 1.0
	return int(holder.position.x)
