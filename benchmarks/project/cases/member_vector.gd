extends RefCounted

var position := Vector2.ZERO

func run(n: int) -> int:
	position = Vector2.ZERO
	for i in n:
		position.x += 1.0
	return int(position.x)
