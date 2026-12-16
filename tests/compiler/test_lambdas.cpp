#include "helpers.h"

using namespace petrichor;
using namespace petrichor::tests;
using bytecode::Op;

// Lambdas and function values (spec §3.11, §4.6).

namespace {

const bytecode::Function *only_lambda(const bytecode::Module &p_module) {
	const bytecode::Function *found = nullptr;
	for (const bytecode::Function &function : p_module.functions) {
		if (function.is_lambda) {
			REQUIRE_MESSAGE(!found, "more than one lambda");
			found = &function;
		}
	}
	REQUIRE_MESSAGE(found, "no lambda");
	return found;
}

} // namespace

TEST_CASE("a lambda's types: parameters written or from where it goes, the return type from its body (spec §4.6)") {
	CHECK(type_of("f.call(3)", "var f := func(x: int): return x * 2") == "int");
	CHECK(type_of("f", "var f := func(x: int): return x * 2") == "func(int) -> int");
	CHECK(type_of("f", "var f := func(): print(1)") == "func()");
	// Returns of int and float give float, as the branches of a conditional do (§5.5).
	CHECK(type_of("f.call(true)", "var f := func(up: bool):\n\tif up:\n\t\treturn 1\n\treturn 2.5") == "float");
	CHECK(type_of("g.call(1)", "var g: func(int) -> int = func(x): return x + 1") == "int");
	CHECK(type_of("h", "var h: (func(int) -> bool)? = None") == "(func(int) -> bool)?");
	CHECK(type_of("f.call(2)", "var f := func(x: int) -> float: return x") == "float");

	CHECK(has_error(in_function("var f := func(x): return x"), "Parameter \"x\" needs a type: nothing the lambda goes to gives one."));
	CHECK(has_error(in_function("var f := func(up: bool):\n\tif up:\n\t\treturn 1\n\treturn \"a\""), "The lambda returns int and String; declare its return type."));
	CHECK(has_error(in_function("var f := func(up: bool):\n\tif up:\n\t\treturn 1"), "Not all paths of the lambda return a value."));
	CHECK(has_error(in_function("var f := func(up: bool):\n\tif up:\n\t\treturn 1\n\treturn"), "The lambda returns a value on some paths and none on others."));
	CHECK(has_error("extends Node\nconst F = func(): pass\n", "A lambda is not a constant expression."));
}

TEST_CASE("a function type marks the last parameters a call may leave out, as method values and lambdas with defaults have (spec §3.11)") {
	CHECK(type_of("f", "var f: func(int, String = ...) = func(a: int, b := \"\"): pass") == "func(int, String = ...)");
	CHECK(has_error(in_function("var f: func(int = ..., String) = func(a := 0, b := \"\"): pass"), "Only the last parameters of a function type may be left out"));
	CHECK(has_error(in_function("var f: func(int = 1) = func(a := 0): pass"), "Expected \"...\", as a function type has no default values"));
	const std::string show = "extends Node\nfunc show(title: String, randomized := false) -> void:\n\tpass\nfunc f() -> void:\n\t";
	CHECK(has_error(show + "var probe: bool = show\n", "type func(String, bool = ...) as bool"));
	// A lambda's default sees what its body does, its captures too.
	CHECK(type_of("f", "var n := 2\nvar f := func(x := n): return x") == "func(int = ...) -> int");
	require_ok(compile(show + "var g := show\n\tg.call(\"a\")\n\tg.call(\"a\", true)\n\tvar n := 2\n\tvar h := func(x := n, y: int = x + n): return x + y\n\tprint(h.call() + h.call(2))\n"));
	CHECK(has_error(show + "var g := show\n\tg.call()\n", "takes 1 to 2 argument(s), 0 given"));
	CHECK(has_error("extends Node\nfunc f(x: int = ...) -> void:\n\tpass\n", "Only the parameters of an interface method are written `= ...`"));
}

TEST_CASE("a function value stands for a function type when it takes every count of arguments the type allows (spec §5)") {
	require_ok(compile(in_function("var f: func() = func(x: int = 1): pass\nvar g: func(int) = func(x: int = 1): pass\nvar h: func(int = ...) = func(x: int = 1, y := 2): pass")));
	CHECK(has_error(in_function("var f: func() = func(x: int): pass"), "Cannot assign a value of type func(int) as func()."));
	CHECK(has_error(in_function("var f: func(int = ...) = func(x: int): pass"), "Cannot assign a value of type func(int) as func(int = ...)."));
	// TypeScript lets (a = 1) => a pass through () => number as (a: string) =>
	// number (TypeScript#13043); the second step is refused here.
	CHECK(has_error(in_function("var f: func() = func(x: int = 1): pass\nvar g: func(String) = f"), "Cannot assign a value of type func() as func(String)."));
	// A signal connected to a method whose last parameters have defaults
	// (tanks-of-freedom-ii scenes/board/board.gd:165).
	require_ok(compile("extends Node\nfunc toggle_radial_menu(context_object: Node? = None) -> void:\n\tpass\nfunc f() -> void:\n\tready.connect(toggle_radial_menu)\n"));
}

TEST_CASE("bind() puts its values after the caller's arguments, as the engine does (spec §3.11)") {
	const std::string head = "extends Node\nsignal pressed\nsignal toggled(on: bool)\nfunc show(title: String, randomized := false) -> void:\n\tpass\nfunc spawn(kind := 0, count := 1) -> void:\n\tpass\nfunc f() -> void:\n\t";
	CHECK(has_error(head + "var probe: bool = show.bind(\"Deck\")\n", "type func() as bool"));
	CHECK(has_error(head + "var probe: bool = show.bind(true)\n", "type func(String) as bool"));
	CHECK(has_error(head + "var probe: bool = spawn.bind(3)\n", "type func(int = ...) as bool"));
	// Each bind in turn: f.bind(1).bind(2) calls f(…, 2, 1).
	CHECK(has_error(head + "var probe: bool = spawn.bind(3).bind(4)\n", "type func() as bool"));
	require_ok(compile(head + "pressed.connect(show.bind(\"Deck\"))\n"));
	CHECK(has_error(head + "toggled.connect(show)\n", "Signal(bool) passes bool as argument 1, which func(String, bool = ...) does not take."));
	CHECK(has_error(head + "var g := show.bind(1)\n", "bind() puts its values after the caller's arguments, where func(String, bool = ...) takes no int."));
}

TEST_CASE("a function type is a type of its own where modules meet, as hot reload compares them (spec §12.4)") {
	const compiler::CompileResult result = compile("extends Node\nvar a: Callable\nvar b: func() = func(): pass\nvar c: func(int = ...) = func(x := 0): pass\nvar d: func(int) = func(x: int): pass\n");
	require_ok(result);
	const auto key = [&](const char *p_member) { return bytecode::type_key(result.module.types, member_named(result.module, p_member).type); };
	CHECK(key("a") != key("b"));
	CHECK(key("c") != key("d"));
}

// Spec §8.4: a function type is kept as errors write it, so that the classes of
// two files of one name without class_name make two function types.
TEST_CASE("function types that take classes of two files of one name are two types where modules meet") {
	FakeProject project;
	project.add_script("res://left/unit.pet", "extends Node\n");
	project.add_script("res://right/unit.pet", "extends Node\n");
	project.add_script("res://combat/hits.pet", "class_name Combat\nextends Node\n", "Combat");
	const compiler::CompileResult result = compile_in("extends Node\n\nconst Left = preload(\"res://left/unit.pet\")\nconst Right = preload(\"res://right/unit.pet\")\n\nvar l: func(Left) = func(u: Left): pass\nvar r: func(Right) = func(u: Right): pass\nvar c: func(Combat) -> Combat = func(u: Combat) -> Combat: return u\n", project);
	require_ok(result);
	const auto type = [&](const char *p_member) { return member_named(result.module, p_member).type; };
	CHECK(type("l") != type("r"));
	CHECK(bytecode::type_key(result.module.types, type("l")) != bytecode::type_key(result.module.types, type("r")));
	CHECK(result.module.types[type("l")].name == "func(res://left/unit.pet)");
	CHECK(result.module.types[type("r")].name == "func(res://right/unit.pet)");
	CHECK(result.module.types[type("c")].name == "func(Combat) -> Combat");
}

TEST_CASE("a lambda passed to an Array method takes the elements (spec §3.8, §4.6)") {
	CHECK(type_of("a.filter(func(x): return x > 1)", "var a: Array[int] = [1, 2]") == "Array[int]");
	CHECK(type_of("a.map(func(x): return x.length())", "var a: Array[String] = []") == "Array");
	require_ok(compile(in_function("var a: Array[Node] = []\na.sort_custom(func(x, y): return x.name < y.name)\nprint(a.any(func(n): return n.name == &\"a\"), a.rfind_custom(func(n): return n.name.is_empty()))\nprint(a.bsearch_custom(a[0], func(x, y): return x.name < y.name))")));
	CHECK(has_error(in_function("var a: Array = [1]\nprint(a.all(func(x): return x.length() > 0))"), "Cannot call \"length()\" on a Variant."));
	// An element that is a function takes a lambda as one.
	require_ok(compile(in_function("var checks: Array[func(int) -> bool] = []\nchecks.append(func(n): return n < 10)")));
	CHECK(has_error(in_function("var a: Array[int] = []\nprint(a.reduce(func(sum, x): return sum + x, 0))"), "Parameter \"sum\" needs a type: nothing the lambda goes to gives one."));
}

TEST_CASE("function values are called with call(), checked against their types (spec §3.11)") {
	CHECK(has_error(in_function("var f := func(x: int): return x\nprint(f(1))"), "\"f\" is a function value; call it as f.call(...)."));
	CHECK(has_error(in_function("var f := func(x: int): return x\nprint(f.call(\"a\"))"), "Cannot pass a value of type String as int."));
	CHECK(has_error(in_function("var f := func(x: int): return x\nprint(f.call())"), "takes 1 argument(s), 0 given."));
	CHECK(type_of("f.callv([1])", "var f := func(x: int): return x") == "int");
	CHECK(type_of("f.bind(1).call()", "var f := func(x: int): return x") == "int");
	CHECK(has_error(in_function("var f: func(int) = func(x: String): pass"), "Cannot assign a value of type func(String) as func(int)."));
	CHECK(has_error("extends Node\nvar f: func(int)? = null\n", "A function type that may be None is written in parentheses, as (func(int))?."));
}

TEST_CASE("a lambda captures by value: assigning a capture is a compile error, a container it shares is not (spec §3.11)") {
	CHECK(has_error(in_function("var hits := 0\nchild_entered_tree.connect(func(node): hits += 1)"), "Cannot assign to \"hits\", which the lambda captures as a copy; keep what it shares in a member or a container."));
	CHECK(has_error(in_function("var v := Vector2()\nvar f := func(): v.x = 1"), "Cannot assign to \"v\", which the lambda captures as a copy"));
	CHECK(has_error(in_function("const K = 3\nvar f := func(): K = 4"), "Cannot assign to the constant \"K\"."));
	require_ok(compile(in_function("var counter: Array[int] = [0]\nchild_entered_tree.connect(func(node): counter[0] += 1)")));
	// Its own locals, and those of a lambda in it, it may assign.
	require_ok(compile(in_function("var f := func():\n\tvar n := 1\n\tn += 1\n\tvar g := func(): return n\n\treturn g.call()")));
}

TEST_CASE("what is narrowed where a lambda is made stays narrowed in it (spec §5.4)") {
	require_ok(compile(in_function("var parent: Node? = get_parent()\nif parent != None:\n\tvar f := func(): print(parent.name)\n\tf.call()")));
	CHECK(has_error(in_function("var parent: Node? = get_parent()\nvar f := func(): print(parent.name)"), "may be None"));
}

TEST_CASE("a lambda's parameters take what the signal it is connected to passes (spec §4.7)") {
	require_ok(compile(in_function("child_entered_tree.connect(func(node):\n\tprint(node.name)\n)")));
	CHECK(has_error(in_function("child_entered_tree.connect(func(node: int): pass)"), "passes Node as argument 1"));
	CHECK(has_error(in_function("child_entered_tree.connect(func(): pass)"), "passes 1 argument(s)"));
}

TEST_CASE("the names of lambdas: locals of the function around it are taken, parameters may reuse them, and a lambda's name is not in its body (spec §3.11, §4.6)") {
	CHECK(has_error(in_function("var n := 1\nvar f := func():\n\tvar n := 2\n\treturn n"), "\"n\" is already declared in the function around this lambda."));
	require_ok(compile(in_function("var node := get_parent()\nchild_entered_tree.connect(func(node): print(node.name))")));
	CHECK(has_error(in_function("var f := func fact(n: int) -> int: return n * fact.call(n - 1)"), "Identifier \"fact\" is not declared in the current scope."));
	const compiler::CompileResult named = compile(in_function("var f := func on_timeout(): pass\nf.call()"));
	require_ok(named);
	CHECK(only_lambda(named.module)->name == "on_timeout");
}

TEST_CASE("a lambda in a lambda captures through it, and one that uses self makes both use it (spec §3.11)") {
	const compiler::CompileResult result = compile("extends Node\n\nvar total := 0\n\nfunc f() -> void:\n\tvar n := 3\n\tvar outer := func():\n\t\tvar inner := func(): total = n\n\t\tinner.call()\n\touter.call()\n");
	require_ok(result);
	int lambdas = 0;
	for (const bytecode::Function &function : result.module.functions) {
		if (function.is_lambda) {
			lambdas++;
			CHECK(function.captures == 1);
			CHECK(!function.is_static);
		}
	}
	CHECK(lambdas == 2);
}

TEST_CASE("a lambda in a static function is static (spec §4.8)") {
	CHECK(has_error("extends Node\nvar total := 0\nstatic func f() -> void:\n\tvar g := func(): total = 1\n", "\"total\" belongs to an instance, which the static function \"f()\" does not have."));
	require_ok(compile("extends Node\nstatic func f() -> int:\n\tvar n := 2\n\tvar g := func(): return n\n\treturn g.call()\n"));
}

TEST_CASE("lambdas over several lines inside brackets, and several on one line (spec §3.11)") {
	require_ok(compile(in_function("var fs: Array[Callable] = [\n\tfunc():\n\t\treturn 1,\n\tfunc():\n\t\treturn 2,\n]\nprint(fs.size())")));
	require_ok(compile(in_function("var f := func():\n\tprint(1)\n\tprint(2)\nf.call()")));
	require_ok(compile(in_function("var f := func(): print(1); print(2)\nf.call()")));
	require_ok(compile(in_function("child_entered_tree.connect(func(node):\n\tif node.name == &\"a\":\n\t\tprint(1)\n\tchild_entered_tree.connect(func(other):\n\t\tprint(other.name)\n\t)\n)\nprint(2)")));
	require_ok(compile(in_function("child_entered_tree.connect(func(node):\n\tprint(node.name))\nprint(2)")));
	require_ok(compile("extends Node\nvar on_hit := func(amount: int): print(amount)\nfunc f() -> void:\n\ton_hit.call(3)\n"));
}

// A Callable local that holds a function value is narrowed to its function
// type (spec §5.4), so an array literal of it is typed by that type (§3.13),
// and the containers that keep function values keep it boxed as that type
// (bytecode/module.h is_boxed()). Each compiles and verifies.
TEST_CASE("a Callable local narrowed to a function type goes into containers of that type (spec §5.4, §3.13)") {
	const char *const forms[] = {
		"var g: Callable\ng = func(x: int) -> void: print(x)\npass\n[g].clear()",
		"var g: Callable\ng = func(x: int) -> void: print(x)\n[g].clear()",
		"var g: Callable = func(x: int) -> void: print(x)\n[g].clear()",
		"var g := func(x: int) -> void: print(x)\n[g].clear()",
		"var g: Callable = func(x: int) -> void: print(x)\nvar a := [g]\nprint(a.size())",
		"var g: Callable = func(x: int) -> void: print(x)\nprint([g])",
		"var g: Callable = f\nprint([g])",
		"var g: Callable = func(x: int) -> void: print(x)\nvar a: Array = [g]\nprint(a.size())",
		"var g: Callable\nprint([g])",
		"var g: Callable = func(x: int) -> void: print(x)\nvar a: Array[func(int) -> void] = [g]\na.append(g)\nprint(a.size())",
		"var g: Callable = func(x: int) -> void: print(x)\nvar d := {1: g}\nprint(d.size())",
		// A method value narrows it too.
		"var g: Callable = f\nvar a := [g]\nprint(a.size())",
		"var g: Callable = f\nvar a: Array[func() -> void] = []\na.append(g)\nprint(a.size())",
		"var g: Callable = f\nvar d := {1: g}\nprint(d.size())",
	};
	for (const std::string form : forms) {
		CAPTURE(form);
		const compiler::CompileResult result = compile(in_function(form));
		CHECK_MESSAGE(result.ok(), messages(result));
	}
	CHECK(contains(joined(errors_of(in_function("var g: Callable = func(x: int) -> void: print(x)\nvar n: int = [g]"))), "Array[func(int)]"));
}

// GDScript ends the expression around a lambda at the end of its block, so
// the next line begins a statement, as after a lambda on one line followed by
// `pass` (modules/gdscript/gdscript_parser.cpp:2027-2045, 2820; 6b1d992).
TEST_CASE("the block of a lambda ends the expression around it, and the next line begins a statement (spec §3.11)") {
	const auto errors = [](const std::string &p_lambda, const std::string &p_next) {
		return joined(errors_of("extends Node\n\nvar items: Array = []\n\n\nfunc f(c: bool) -> void:\n\tvar g: Callable\n" + p_lambda + p_next));
	};
	const std::pair<std::string, std::string> lambdas[] = {
		{ "\tvar h := func(x: int) -> void:\n\t\tprint(x)\n", "\tvar h := func(x: int) -> void: print(x)\n\tpass\n" },
		{ "\tg = func(x: int) -> void:\n\t\tprint(x)\n", "\tg = func(x: int) -> void: print(x)\n\tpass\n" },
	};
	const char *const next_lines[] = {
		"\tif c:\n\t\tprint(g)\n",
		"\tif c:\n\t\tpass\n\telif not c:\n\t\tpass\n\telse:\n\t\tprint(g)\n",
		"\t%Hud.hide()\n",
		"\t(items).append(g)\n",
		"\t[items].clear()\n",
		"\t.call(1)\n",
		"\t-1\n",
		"\t* 2\n",
		"\tnot in items\n",
		"\tis Node\n",
		"\tas Node\n",
		"\t?\n",
		"\telse:\n\t\tpass\n",
	};
	for (const auto &[block, line] : lambdas) {
		for (const std::string next : next_lines) {
			CAPTURE(block);
			CAPTURE(next);
			CHECK(errors(block, next) == errors(line, next));
		}
	}
	// An `else` after the block belongs to the `if` around the lambda.
	CHECK(errors("\tif c:\n\t\tg = func(x: int) -> void:\n\t\t\tprint(x)\n", "\telse:\n\t\tprint(g)\n").empty());
}
