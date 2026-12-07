extends RefCounted

class Piece:
	var id := 7

func run(n: int) -> int:
	var piece: Piece = Piece.new()
	for i in n:
		piece = Piece.new()
	return piece.id
