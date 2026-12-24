# The programs of text-enums.pet that GDScript has too, each behind the first line of its case. tests/cases/godot.py runs them.


#> 6.4.2a: a case with a number is shown as the number, wherever it stands
enum Kind { LOW = 3, HIGH = 5 }

func show() -> void:
	print(Kind.LOW)
	print([Kind.LOW, Kind.HIGH])
	print({Kind.LOW: Kind.HIGH})


#> 6.4.2e: a text alone has no quotes
func show() -> void:
	print("a", " ", &"a", " ", ^"a/b")


#> 6.4.2e: these are the quotes of the engine
func show() -> void:
	var texts: Array = ["a", &"a", ^"a/b", "a\"b"]
	print(texts)
