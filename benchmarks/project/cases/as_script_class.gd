extends RefCounted

class Piece:
	var id := 7

func make() -> RefCounted:
	return Piece.new()

func run(n: int) -> int:
	var value := make()
	var piece: Piece = null
	for i in n:
		piece = value as Piece
	return piece.id if piece != null else 0
