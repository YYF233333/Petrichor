extends RefCounted

class Piece:
	var id := 7

func run(n: int) -> int:
	var pieces: Array[Piece] = []
	var piece := Piece.new()
	for i in 64:
		pieces.append(piece)
	var total := 0
	for batch in n >> 6:
		for each: Piece in pieces:
			total += 1
	return total
