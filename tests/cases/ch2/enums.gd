# The programs of enums.pet that GDScript has too, each behind the first line of its case. tests/cases/godot.py runs them.


#> 2.1.4: two enums can each have a case of the same name
enum One { A, B = 5 }

enum Two { B, A }

func show() -> void:
	print(One.A, " ", One.B)
	print(Two.A, " ", Two.B)


#> 2.1.4 2.1.4.1b: an enum without cases is an empty dictionary
enum Nothing {}

func show() -> void:
	print(Nothing)


#> 2.1.4.1a: the first number is 0, and each other one follows the one before it
enum Kind { FIRST, SECOND, TEN = 10, NEXT, BELOW = -3, AFTER }

func show() -> void:
	print(Kind.FIRST, " ", Kind.SECOND, " ", Kind.TEN, " ", Kind.NEXT, " ", Kind.BELOW, " ", Kind.AFTER)


#> 2.1.4.1a: two cases of one number are the same value
enum Size { SMALL, LARGE = 5, BIG = 5, HUGE }

func show() -> void:
	print(Size.LARGE == Size.BIG)
	print(Size.HUGE)


#> 2.1.4.1a: a number can use the cases before it
enum Side { UP = 1, LEFT = 2, BOTH = UP | LEFT, NEXT, FAR = NEXT * 10 }

func show() -> void:
	print(Side.BOTH, " ", Side.NEXT, " ", Side.FAR)


#> 2.1.4.1a: a case before it hides a constant of the class, and other names are the class's
const LOW := 50
const BASE := 7

enum Kind { LOW = 1, HIGH = LOW + 1, OTHER = BASE }

func show() -> void:
	print(Kind.HIGH, " ", LOW)
	print(Kind.OTHER)


#> 2.1.4.1a: the last number there is
enum Kind { ALMOST = 9223372036854775806, LAST }

func show() -> void:
	print(Kind.LAST)


#> 2.1.4.1b 2.6.2.1: a case is of the enum that declares it
enum One { A, B }

enum Two { A, B }

func show() -> void:
	var a: One = One.B
	var b: Two = Two.B
	print(a, " ", of_two(b))

func of_two(b: Two) -> Two:
	return b


#> 2.1.4.1b: the name of an enum is a dictionary in the order of its cases, with each of a number
enum Size { LARGE = 5, SMALL = 1, BIG = 5 }

func show() -> void:
	print(Size)
	print(Size["BIG"])
	var sizes: Dictionary = Size
	var small: Size = sizes["SMALL"]
	print(small)


#> 2.1.4.1b: nobody can write to it by another name either
enum Size { SMALL, LARGE = 5 }

func show() -> void:
	var sizes := Size
	print(Size["SMALL"])
	sizes["SMALL"] = Size.LARGE


#> 2.1.4.1b: the cases of an enum without a name are names of the class
enum { IDLE, BUSY = 4, DONE }

func show() -> void:
	print(IDLE, " ", BUSY, " ", DONE)
	var state := IDLE
	state = DONE
	print(state)


#> 2.1.4.1c 3.1.2a: an enum of the engine takes any int
func made(n: int) -> void:
	var mode := n as Node.ProcessMode
	print(mode, " ", mode == Node.ProcessMode.PROCESS_MODE_ALWAYS)


#> 2.1.4.1c: flags of the engine are ints
func show() -> void:
	var buttons: MouseButtonMask = MOUSE_BUTTON_MASK_LEFT | MOUSE_BUTTON_MASK_RIGHT
	print(buttons)
	buttons = buttons | 64
	print(buttons)


#> 2.2.1: a case of one with a name is no member of the class
enum { IDLE = 3 }

enum Kind { IDLE }

func show() -> void:
	print(Kind.IDLE, " ", IDLE)


#> 2.2.2a: an enum with a name can have such a case
enum Kind { get_class, NOTIFICATION_PREDELETE = 4 }

func show() -> void:
	print(Kind.get_class, " ", Kind.NOTIFICATION_PREDELETE)


#> 2.2.3a5: an enum with a 0 begins with it, wherever it stands
enum Kind { LOW = 3, NONE = 0 }

func show() -> void:
	var kind: Kind
	print(kind)


#> 2.2.3a5: so it is given one
enum Kind { LOW = 3, HIGH = 5 }

func show() -> void:
	var kind: Kind
	kind = Kind.LOW
	print(kind)


#> 2.2.3a5: an enum of the engine always begins with 0, also where its lowest number is 100
func show() -> void:
	var code: HTTPClient.ResponseCode
	print(code)
	code = HTTPClient.ResponseCode.RESPONSE_CONTINUE
	print(code)


#> 2.3.3b: a local name is nearer than a case, from its own line on
enum { SPEED = 5 }

func show() -> void:
	print(SPEED)
	print(less(SPEED))
	var SPEED := "fast"
	print(SPEED)

func less(SPEED: int) -> int:
	return SPEED - 1


#> 2.3.3b: a case is nearer than a name of the engine
enum { FAILED = 5 }

func show() -> void:
	print(FAILED)
