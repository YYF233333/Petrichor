extends RefCounted

class Piece:
	var id := 7

func make() -> RefCounted:
	return Piece.new()

func run(n: int) -> int:
	var value := make()
	var total := 0
	for i in n:
		total += 1 if value is Piece else 0
	return total
