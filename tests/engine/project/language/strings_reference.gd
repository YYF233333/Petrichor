extends RefCounted

# The strings of strings_check.pet, as GDScript reads them (spec §2.2).


func values() -> Array[String]:
	return [
		"a\
b",
		"""c\
d""",
		"e
f",
		'g
h',
		r"i\
j",
		"k
		l",
	]
