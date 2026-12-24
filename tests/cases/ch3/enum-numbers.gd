# The programs of enum-numbers.pet that GDScript has too, each behind the first line of its case. tests/cases/godot.py runs them.


#> 3.1.1.2b: a case becomes its number wherever an int or a float is asked for
enum Kind { LOW = 3, HIGH = 5 }

func show() -> void:
	var n: int = Kind.LOW
	var x: float = Kind.LOW
	print(n, " ", x)
	n = Kind.HIGH
	print(n, " ", half(Kind.HIGH), " ", number(Kind.LOW))
	var xs: Array[float] = [Kind.LOW, 1]
	print(xs)

func half(x: float) -> float:
	return x / 2

func number(kind: Kind) -> int:
	return kind


#> 3.1.1.2b: a number that no float has goes to the nearest one
enum Big { ODD = 9007199254740993 }

func show() -> void:
	var x: float = Big.ODD
	print(x == 9007199254740992.0)


#> 3.1.1.2b 3.1.2a: that is written
enum Kind { LOW = 3, HIGH = 5 }

func show() -> void:
	var kind: Kind = 3 as Kind
	print(kind, " ", made(5))
	print(int(kind), " ", float(kind))

func made(n: int) -> Kind:
	return n as Kind


#> 3.1.2a 3.1.1.2b: a case of another enum goes in by its number, as it goes to an int
enum One { A = 3, B }

enum Two { C = 3 }

func show() -> void:
	print(One.A as Two, " ", (One.A as Two) == Two.C)


#> 3.5.1: a case counts as its number in a sum, and what comes out is a number
enum Kind { ONE = 1, FOUR = 4 }

func show() -> void:
	print(Kind.ONE + 0.5)
	print(Kind.ONE + Kind.FOUR, " ", Kind.FOUR - Kind.ONE, " ", Kind.FOUR * 1, " ", Kind.FOUR / Kind.ONE, " ", Kind.FOUR % 3, " ", Kind.FOUR ** 2)
	print(-Kind.FOUR)


#> 3.5.1 3.5.1e2 3.5.1e3: compared with a number or with a case of its enum, the number counts
enum Kind { ONE = 1, FOUR = 4 }

func show() -> void:
	print(Kind.ONE == 1, " ", Kind.ONE == 1.5, " ", Kind.ONE != 2)
	print(Kind.ONE < 2, " ", 1.5 <= Kind.FOUR, " ", Kind.ONE > 1)
	print(Kind.ONE < Kind.FOUR, " ", Kind.ONE == Kind.FOUR)


#> 3.5.1e2 3.1.2a: the number of one of them is
enum One { A }

enum Two { A }

func show() -> void:
	print(int(One.A) == Two.A, " ", One.A < int(Two.A))


#> 3.5.1c: bits are taken from the numbers, and shifted by them
enum Flag { A = 1, B = 2, FAR = 62 }

func show() -> void:
	var both: int = Flag.A | Flag.B
	print(both)
	print(both & Flag.B, " ", Flag.A ^ both, " ", ~Flag.B)
	print(Flag.B << Flag.B, " ", Flag.FAR >> 1, " ", 1 << Flag.FAR)


#> 3.2.3.3a: cases of two enums, or a case and an int, are ints together
enum One { A, B }

enum Two { A = 7 }

func show() -> void:
	print([One.A, Two.A])
	var numbers := [One.B, 3]
	print(numbers)
