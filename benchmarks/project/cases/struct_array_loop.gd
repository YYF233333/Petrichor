extends RefCounted

# A struct of this language is a Dictionary to GDScript (spec §10.1).
func run(n: int) -> int:
	var hits: Array[Dictionary] = []
	for i in 64:
		hits.append({"damage": i, "crit": false})
	var total := 0
	for batch in n >> 6:
		for hit in hits:
			total += hit["damage"]
	return total
