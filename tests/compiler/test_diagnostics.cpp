#include "doctest.h"
#include "helpers.h"

using namespace petrichor::tests;

// Syntax errors as one meets them while typing: each
// reported once, where the mistake is, in its own words. CPython 3.10's
// messages and rustc's are the reference: an unclosed bracket at the
// bracket, a missing comma where it goes.

using Errors = std::vector<std::string>;

TEST_CASE("a bracket that is never closed is reported at the bracket, once") {
	CHECK(errors_of("func f():\n\tprint(\"ready \",\n\tset_process(true)\n\tvar n := 1\n") == Errors{ "2:7: \"(\" is never closed." });
	CHECK(errors_of("func f():\n\tfoo(a\n\tx = 1\n") == Errors{ "2:5: \"(\" is never closed." });
	CHECK(errors_of("func f():\n\tfoo(bar(1)\n\tx = 1\n") == Errors{ "2:5: \"(\" is never closed." });
	CHECK(errors_of("func f():\n\tvar a = [1, 2\n\tvar b = 3\n") == Errors{ "2:10: \"[\" is never closed." });
	CHECK(errors_of("func f():\n\tfoo(") == Errors{ "2:5: \"(\" is never closed." });
	// A header whose body, indented deeper, is read into the bracket at first.
	CHECK(errors_of("func set_y(\n\ty = value\n\tprint(y)\n") == Errors{ "1:11: \"(\" is never closed." });
	CHECK(errors_of("func f(a: int\n\tvar x := a\n\treturn\n") == Errors{ "1:7: \"(\" is never closed." });
	// A lambda's block that has not begun, ended with the bracket.
	CHECK(errors_of("func f():\n\tg(func():\nfunc h():\n\tpass\n") == Errors{ "2:3: \"(\" is never closed." });
}

TEST_CASE("a missing comma is reported where it goes") {
	CHECK(errors_of("func f():\n\tfoo(a b)\n") == Errors{ "2:7: Missing \",\"." });
	CHECK(errors_of("func f():\n\tvar a = [1 2]\n") == Errors{ "2:12: Missing \",\"." });
	CHECK(errors_of("func f(a: int b: int):\n\tpass\n") == Errors{ "1:14: Missing \",\"." });
	CHECK(errors_of("func f():\n\tvar d = {\n\t\t\"a\": 1\n\t\t\"b\": 2,\n\t}\n") == Errors{ "3:9: Missing \",\"." });
}

TEST_CASE("a closing bracket that closes none is reported as unmatched") {
	CHECK(errors_of("func f():\n\tfoo(a, b))\n") == Errors{ "2:11: Unmatched \")\"." });
}

TEST_CASE("one cause gives one error") {
	CHECK(errors_of("func f():\n\tif x:\n\t\tpass\n\t  y = 1\n") == Errors{ "4:1: Indentation mixes tabs and spaces." });
	CHECK(errors_of("func f():\n\tpass\n    pass\n") == Errors{ "3:1: Indentation mixes tabs and spaces." });
	CHECK(errors_of("func f():\n    if x:\n        pass\n  y = 1\n") == Errors{ "4:1: Indentation does not match any outer block." });
	CHECK(errors_of("func f():\n\tif x > 0\n\t\tpass\n") == Errors{ "2:10: Expected \":\", found line break." });
	CHECK(errors_of("func f()\n\tpass\n") == Errors{ "1:9: Expected \":\", found line break." });
}

TEST_CASE("a mistake within a line is reported where it is") {
	CHECK(errors_of("func f():\n\tx = a +\n\ty = 1\n") == Errors{ "2:9: Expected an expression, found line break." });
	// A string goes on to the next lines, as in GDScript (spec §2.2).
	CHECK(errors_of("func f():\n\tvar s = \"abc\n\ty = 1\n") == Errors{ "2:10: Unterminated string." });
	CHECK(errors_of("func f():\n\tvar s = \"abc") == Errors{ "2:10: Unterminated string." });
	CHECK(errors_of("func f():\n\tx = 1\n\t\ty = 2\n") == Errors{ "3:3: Unexpected indentation." });
}

// Spec §8.4: a type of a script by its file's class_name, or else by the
// file's path, which tells apart files of the same name in two folders,
// followed by the names inside the file.
TEST_CASE("errors name a script's types by the class_name of its file, or else by its path") {
	FakeProject project;
	const std::string types = "pub class Shot:\n\tpub struct Trail:\n\t\tvar length: int\n\npub struct Hit:\n\tvar damage: int\n\npub enum Kind { NEAR, FAR }\n\npub interface Damageable:\n\tfunc hurt(amount: int) -> void\n";
	project.add_script("res://combat/hits.pet", "class_name Combat\nextends Node\n\n" + types, "Combat");
	project.add_script("res://units/camera.pet", "extends Node\n\n" + types);
	project.add_script("res://left/unit.pet", "extends Node\n");
	project.add_script("res://right/unit.pet", "extends Node\n");
	const auto in = [&](const std::string &p_params, const std::string &p_body) {
		return messages(compile_in("extends Node\n\nconst Camera = preload(\"res://units/camera.pet\")\nconst Left = preload(\"res://left/unit.pet\")\nconst Right = preload(\"res://right/unit.pet\")\n\nfunc f(" + p_params + ") -> void:\n\t" + p_body + "\n", project));
	};
	const auto assigned = [&](const std::string &p_type) {
		return in("x: " + p_type, "var s: String = x");
	};
	const auto has = [](const std::string &p_messages, const std::string &p_message) {
		CHECK_MESSAGE(contains(p_messages, p_message), p_messages);
	};
	has(assigned("Combat"), "Cannot assign a value of type Combat as String.");
	has(assigned("Combat.Shot"), "Cannot assign a value of type Combat.Shot as String.");
	has(assigned("Combat.Hit"), "Cannot assign a value of type Combat.Hit as String.");
	has(assigned("Combat.Shot.Trail"), "Cannot assign a value of type Combat.Shot.Trail as String.");
	has(assigned("Camera"), "Cannot assign a value of type res://units/camera.pet as String.");
	has(assigned("Camera.Shot"), "Cannot assign a value of type res://units/camera.pet.Shot as String.");
	has(assigned("Camera.Hit"), "Cannot assign a value of type res://units/camera.pet.Hit as String.");
	has(assigned("Camera.Shot.Trail"), "Cannot assign a value of type res://units/camera.pet.Shot.Trail as String.");
	has(assigned("Combat.Damageable"), "Cannot assign a value of type Combat.Damageable as String.");
	has(assigned("Camera.Damageable"), "Cannot assign a value of type res://units/camera.pet.Damageable as String.");
	has(assigned("Combat.Kind"), "Cannot assign a value of type Combat.Kind as String.");
	has(assigned("Camera.Kind"), "Cannot assign a value of type res://units/camera.pet.Kind as String.");
	has(in("", "var k := Camera.Kind(4)"), "4 is none of the values of res://units/camera.pet.Kind.");
	// In containers, an Option and a function type.
	has(assigned("Array[Camera.Hit]"), "Cannot assign a value of type Array[res://units/camera.pet.Hit] as String.");
	has(assigned("Dictionary[Camera.Kind, Combat.Hit]"), "Cannot assign a value of type Dictionary[res://units/camera.pet.Kind, Combat.Hit] as String.");
	has(assigned("Camera.Hit?"), "Cannot assign a value of type res://units/camera.pet.Hit? as String.");
	has(assigned("Camera.Shot?"), "Cannot assign a value of type res://units/camera.pet.Shot? as String.");
	has(assigned("func(Camera.Shot) -> Camera.Hit"), "Cannot assign a value of type func(res://units/camera.pet.Shot) -> res://units/camera.pet.Hit as String.");
	// Two files of the same name in one error.
	has(in("l: Left", "var r: Right = l"), "Cannot assign a value of type res://left/unit.pet as res://right/unit.pet.");
	has(in("l: Left", "print(l is Right)"), "res://left/unit.pet and res://right/unit.pet are unrelated classes; is would always be false.");
	has(in("l: Left", "print(l as Right)"), "res://left/unit.pet and res://right/unit.pet are unrelated classes; as would always give None.");
	// Where an error names the class itself.
	has(in("c: Camera", "c.nope()"), "res://units/camera.pet has no method \"nope()\".");
	has(in("", "var h: Camera.Nope"), "res://units/camera.pet declares no class, interface, struct or enum \"Nope\".");
	has(in("", "var t: Camera.Shot.Nope"), "res://units/camera.pet.Shot declares no class, interface, struct or enum \"Nope\".");
}

// Spec §8.4: the path of a file without class_name is written once, and the
// class of an autoload's GDScript as its script is named, as at run time.
TEST_CASE("an error writes the path of a file without class_name once, and an autoload's class as its script") {
	FakeProject project;
	project.add_script("res://combat/hits.pet", "class_name Combat\nextends Node\n\npub interface Damageable:\n\tfunc hurt(amount: int) -> void\n", "Combat");
	project.add_script("res://units/broken.pet", "extends Node\n\npub var bad: Missing\n");
	project.add_script("res://units/halfway.pet", "extends Node3D implements Combat.Damageable\n");
	for (const auto &[name, path] : { std::pair("Values", "res://values.gd"), std::pair("Kept", "res://kept.gd") }) {
		petrichor::compiler::ForeignClass script;
		script.native = "Node";
		project.foreign[path] = script;
		project.autoloads[name] = path;
	}
	project.global_classes["Keeper"] = "res://kept.gd";
	const auto in = [&](const std::string &p_body) {
		return messages(compile_in("extends Node\n\nconst Broken = preload(\"res://units/broken.pet\")\nconst Halfway = preload(\"res://units/halfway.pet\")\n\nfunc f() -> void:\n\t" + p_body + "\n", project));
	};
	const auto has = [](const std::string &p_messages, const std::string &p_message) {
		CHECK_MESSAGE(contains(p_messages, p_message), p_messages);
	};
	has(in("print(Broken.new().bad)"), "res://units/broken.pet.bad has errors (line 3).");
	has(in("var d: Combat.Damageable? = Halfway.new()"), "res://units/halfway.pet implements Combat.Damageable with errors (line 1).");
	has(in("Values.nope()"), "res://values.gd has no method \"nope()\".");
	has(in("Kept.nope()"), "Keeper has no method \"nope()\".");
}

// Spec §2.2: a string that lacks its closing quote goes on through the code
// after it, up to the next quote, as in GDScript.
TEST_CASE("a syntax error right after a string that spans lines names the line the string starts on") {
	CHECK(joined(errors_of("func f():\n\tlabel.text = \"Hello\n\tprint(\"done\")\n")) == "3:9: Expected a line break, found identifier. The string before it starts on line 2.\n3:13: Unterminated string.\n");
	CHECK(joined(errors_of("func f():\n\tsay(\"Hello\n\tworld\" 2)\n")) == "3:8: Missing \",\". The string before it starts on line 2.\n");
	// Not where the error does not follow the string, nor after one on a line.
	CHECK(joined(errors_of("func f():\n\tsay(\"Hello\n\tworld\")\n\tx = = 1\n")) == "4:6: Expected an expression, found \"=\".\n");
	CHECK(joined(errors_of("func f():\n\tsay(\"Hello world\" 2)\n")) == "2:19: Missing \",\".\n");
}
