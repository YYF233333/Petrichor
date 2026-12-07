extends RefCounted

func run(n: int) -> int:
	var dictionary: Dictionary = {"k0": 0, "k1": 1, "k2": 2, "k3": 3, "k4": 4, "k5": 5, "k6": 6, "k7": 7}
	var key: Variant = "k6"
	var value: Variant = 0
	for i in n:
		value = dictionary[key]
	return int(value)
