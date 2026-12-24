# The programs of bits.pet that GDScript has too, each behind the first line of its case. tests/cases/godot.py runs them.


#> 3.5.1c: `&` has the bits of both, `|` those of either, `^` those of one alone, and `~` those that are not there
func show() -> void:
	print(6 & 3, " ", 6 | 3, " ", 6 ^ 3, " ", ~6)


#> 3.5.1c: a shift goes by as many places as the right side says
func show() -> void:
	print(1 << 4, " ", 16 >> 2)
