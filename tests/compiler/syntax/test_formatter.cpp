// The port of tests/compiler/test_formatter.cpp and of check_formatting
// (tests/compiler/conventions.cpp:294-312): inputs and expectations as they
// were, only the calls changed.

#include "base/support.h"
#include "compiler/syntax/formatter.h"
#include "doctest.h"

#include <memory>
#include <string>
#include <vector>

using namespace petrichor::tests;

namespace {

syntax::FormatResult format_text(const std::string &p_source) {
	Tables tables;
	return syntax::format(*parse_text(tables, p_source));
}

void check_idempotent(const std::string &p_formatted) {
	const syntax::FormatResult again = format_text(p_formatted);
	CHECK_MESSAGE((again.ok && again.text == p_formatted), "formatting again changes:\n", p_formatted);
}

std::string formatted(const std::string &p_source) {
	const syntax::FormatResult result = format_text(p_source);
	REQUIRE_MESSAGE(result.ok, result.error);
	check_idempotent(result.text);
	return result.text;
}

// A source without syntax errors formats, formatting it again changes
// nothing, and the edits, applied from the last, give the result.
void check_formatting(const std::string &p_source) {
	Tables tables;
	const std::shared_ptr<const syntax::ParsedFile> parsed = parse_text(tables, p_source);
	if (parsed->has_errors()) {
		return;
	}
	const syntax::FormatResult result = syntax::format(*parsed);
	CHECK_MESSAGE(result.ok, result.error, " Formatting:\n", p_source);
	if (result.ok) {
		check_idempotent(result.text);
		std::string edited = p_source;
		const std::vector<base::CheckedEdit> edits = syntax::format_edits(p_source, result.text);
		for (auto edit = edits.rbegin(); edit != edits.rend(); ++edit) {
			edited.replace(edit->begin, edit->end - edit->begin, edit->new_text);
		}
		CHECK_MESSAGE(edited == result.text, "the edits of formatting give:\n", edited);
	}
}

} // namespace

// Spec §13.2.
TEST_CASE("formatting indents with tabs and spaces operators, blank lines and comments") {
	const std::string source = "extends CharacterBody3D\n"
							   "var speed : float=5.0\n"
							   "const LIMITS := {\"min\" : 0, \"max\" : 10} # range\n"
							   "func move(delta:float)->void:\n"
							   "    var dir := Vector3( 1,0,0 )\n"
							   "    if dir.x>0: position.x+=speed*delta\n"
							   "\n"
							   "\n"
							   "    print(position,\n"
							   "          delta)\n"
							   "func _ready() -> void:\n"
							   "    move(0.1)\n";
	CHECK(formatted(source) == "extends CharacterBody3D\n"
							   "var speed: float = 5.0\n"
							   "const LIMITS := {\"min\": 0, \"max\": 10}  # range\n"
							   "\n"
							   "\n"
							   "func move(delta: float) -> void:\n"
							   "\tvar dir := Vector3(1, 0, 0)\n"
							   "\tif dir.x > 0: position.x += speed * delta\n"
							   "\n"
							   "\tprint(position,\n"
							   "\t\tdelta)\n"
							   "\n"
							   "\n"
							   "func _ready() -> void:\n"
							   "\tmove(0.1)\n");
}

TEST_CASE("a continuation line is one level deeper than its bracket's line or its statement's first line") {
	CHECK(formatted("func f() -> void:\n"
					"\tvar a := [\n"
					"\t\t\t1,\n"
					"\t2, [3,\n"
					"  4],\n"
					"\t\t]\n"
					"\tvar b := 1 + \\\n"
					"2 + \\\n"
					"\t\t\t3\n") == "func f() -> void:\n"
									"\tvar a := [\n"
									"\t\t1,\n"
									"\t\t2, [3,\n"
									"\t\t\t4],\n"
									"\t]\n"
									"\tvar b := 1 + \\\n"
									"\t\t2 + \\\n"
									"\t\t3\n");
	CHECK(formatted("\\\nvar c := 1\n") == "\\\nvar c := 1\n");
}

TEST_CASE("the block of a lambda inside brackets is one level deeper than its header's line") {
	CHECK(formatted("func f() -> void:\n"
					"\tvar g := func():\n"
					"\t\t\tpass\n"
					"\tconnect(\"a\", func():\n"
					"\t\t\t\tif true:\n"
					"\t\t\t\t\tprint(1)\n"
					"\t\t\t\tprint(2)\n"
					"\t)\n"
					"\tcall(1,\n"
					"\t\t\tfunc():\n"
					"\t\t\t\t\tprint(3),\n"
					"\t\t\t2)\n"
					"\tcall(func():\n"
					"\t\tprint(4)\n"
					"\t, 5)\n") == "func f() -> void:\n"
								   "\tvar g := func():\n"
								   "\t\tpass\n"
								   "\tconnect(\"a\", func():\n"
								   "\t\tif true:\n"
								   "\t\t\tprint(1)\n"
								   "\t\tprint(2)\n"
								   "\t)\n"
								   "\tcall(1,\n"
								   "\t\tfunc():\n"
								   "\t\t\tprint(3),\n"
								   "\t\t2)\n"
								   "\tcall(func():\n"
								   "\t\tprint(4)\n"
								   "\t\t, 5)\n");
}

// docs/spec/07 §7.2 on what 01 allows since the 0.6 grammar.
TEST_CASE("formatting spaces type parameters, function types, guards, patterns and what one line holds") {
	CHECK(formatted("class_name Cache [K , V:Node&Pool . Item [K]] extends Base [K]\n"
					"signal s ( a:int )\n"
					"var a : = (func (int , ... Array [int] )->String) ? .try_from (v)\n"
					"var b : int :\n"
					"\tset = f ,\n"
					"\tget = g\n"
					"var c:\n"
					"\tget () :return 1\n"
					"class X implements (I) :\n"
					"\tpass\n"
					"func first [T] (x : T , y : = 1)->T ? :\n"
					"\tif x:if y:return first [func (int)->bool] (x) ;\n"
					"\tmatch (x) :\n"
					"\t\t[1 ,..] when (y) :pass ;return\n"
					"\t\tHit [T] (k = _ , ..) when -y:match (y)\n") ==
			"class_name Cache[K, V: Node & Pool.Item[K]] extends Base[K]\n"
			"signal s(a: int)\n"
			"var a := (func(int, ...Array[int]) -> String)?.try_from(v)\n"
			"var b: int:\n"
			"\tset = f,\n"
			"\tget = g\n"
			"var c:\n"
			"\tget(): return 1\n"
			"\n"
			"\n"
			"class X implements (I):\n"
			"\tpass\n"
			"\n"
			"\n"
			"func first[T](x: T, y := 1) -> T?:\n"
			"\tif x: if y: return first[func(int) -> bool](x);\n"
			"\tmatch (x):\n"
			"\t\t[1, ..] when (y): pass; return\n"
			"\t\tHit[T](k = _, ..) when -y: match(y)\n");
}

TEST_CASE("formatting spaces enums as the other types, and keeps their brace on its line") {
	CHECK(formatted("var a := 1\nenum E\n{\nA,\n}\nvar b := 1\nclass X:\n\tenum F { B }\n\tvar c := 1\n") ==
			"var a := 1\n\n\nenum E\n{\n\tA,\n}\n\n\nvar b := 1\n\n\nclass X:\n\tenum F {B}\n\n\tvar c := 1\n");
}

// Each `else` stays the same `if`'s (docs/spec/01 §1.2 item 3).
TEST_CASE("formatting keeps bodies on their line and the branches after them") {
	const std::string source = "func f():\n"
							   "\tif a: b()\n"
							   "\telse: if c: d()\n"
							   "\telif e: g()\n"
							   "\telse: h()\n"
							   "\tfor i in x: if i: b()\n"
							   "\telse: d()\n"
							   "\tif a:\n"
							   "\t\tif b: c()\n"
							   "\telse: d(); if e: g()\n";
	CHECK(formatted(source) == source);
	CHECK(formatted("func f() :\n  if a :\n    b ( )\n  else : if c :d()\n  else :e()\n") == "func f():\n\tif a:\n\t\tb()\n\telse: if c: d()\n\telse: e()\n");
}

TEST_CASE("a comment between two blocks' indentations stays with the outer one") {
	CHECK(formatted("func f():\n\t\tpass\n\t# About g.\nfunc g(): pass\n") == "func f():\n\tpass\n\n\n# About g.\nfunc g(): pass\n");
}

TEST_CASE("formatting keeps each line's own break, and a new one is as the one before it") {
	CHECK(formatted("var a := 1\r\nvar b := 1\n\r\n\n\nfunc f(): pass\r\nvar c := 1") ==
			"var a := 1\r\nvar b := 1\n\r\n\nfunc f(): pass\r\n\r\n\r\nvar c := 1\r\n");
}

TEST_CASE("formatting spaces binary operators but not unary ones, calls, subscripts, members or node paths") {
	CHECK(formatted("var a:int=-1\n"
					"var b := {\"k\" : [ 1,2, ], \"m\":-a,}\n"
					"var c = $Head / Camera.position+%Name . position+$\"../Level\".position\n"
					"@export_range(0,10) pub var r := 1\n"
					"func g(x : int=3, cb : (func(int) -> bool)? = null,... rest:Array)->int :\n"
					"\tassert (x>0 && x!=1);var s := r\n"
					"\tsuper .g(x)\n"
					"\tvar o := r.or (1) ?+1\n"
					"\treturn x%2+b [\"k\"] [0] if not x else g (- x) ** -2 - - x\n") ==
			"var a: int = -1\n"
			"var b := {\"k\": [1, 2,], \"m\": -a,}\n"
			"var c = $Head/Camera.position + %Name.position + $\"../Level\".position\n"
			"@export_range(0, 10) pub var r := 1\n"
			"\n"
			"\n"
			"func g(x: int = 3, cb: (func(int) -> bool)? = null, ...rest: Array) -> int:\n"
			"\tassert(x > 0 && x != 1); var s := r\n"
			"\tsuper.g(x)\n"
			"\tvar o := r.or(1)? + 1\n"
			"\treturn x % 2 + b[\"k\"][0] if not x else g(-x) ** -2 - -x\n");
	// `match` begins a statement, and elsewhere is a name.
	CHECK(formatted("func g(x: int) -> void:\n\tmatch [x,-x]:\n\t\t_:\n\t\t\tpass\n\tmatch -x:\n\t\t_:\n\t\t\tprint(match (x))\n") ==
			"func g(x: int) -> void:\n\tmatch [x, -x]:\n\t\t_:\n\t\t\tpass\n\tmatch -x:\n\t\t_:\n\t\t\tprint(match(x))\n");
}

TEST_CASE("top-level functions and classes have two blank lines around them, those in inner classes one") {
	CHECK(formatted("\n\nextends Node\n"
					"var a := 1\n"
					"func f() -> void:\n"
					"\tpass\n"
					"# About g.\n"
					"@rpc\n"
					"func g() -> void:\n"
					"\n"
					"\n"
					"\tpass\n"
					"\n"
					"\n"
					"\n"
					"\n"
					"var b := 2\n"
					"class Inner:\n"
					"\n"
					"\tvar x := 1\n"
					"\tfunc h() -> void:\n"
					"\t\tpass\n"
					"\n"
					"\n"
					"\tfunc i() -> void: pass\n"
					"\tvar y := 2\n"
					"interface Damageable:\n"
					"\tfunc take(d: int)\n"
					"\tfunc heal(h: int)\n\n\n") == "extends Node\n"
													"var a := 1\n"
													"\n"
													"\n"
													"func f() -> void:\n"
													"\tpass\n"
													"\n"
													"\n"
													"# About g.\n"
													"@rpc\n"
													"func g() -> void:\n"
													"\n"
													"\tpass\n"
													"\n"
													"\n"
													"var b := 2\n"
													"\n"
													"\n"
													"class Inner:\n"
													"\n"
													"\tvar x := 1\n"
													"\n"
													"\tfunc h() -> void:\n"
													"\t\tpass\n"
													"\n"
													"\tfunc i() -> void: pass\n"
													"\n"
													"\tvar y := 2\n"
													"\n"
													"\n"
													"interface Damageable:\n"
													"\tfunc take(d: int)\n"
													"\tfunc heal(h: int)\n");
}

TEST_CASE("a comment line goes with its block, by its column where blocks end") {
	CHECK(formatted("func f() -> void:\n"
					"\tif true:\n"
					"\t\tpass\n"
					"\t\t# Inner.\n"
					"\t# Outer.\n"
					"# Left of f's block.\n"
					"\tvar a := [\n"
					"# First.\n"
					"\t1,\n"
					"\t\t\t# Last.\n"
					"]\n"
					"\t# End of f.   \n"
					"# Between.\n"
					"\n"
					"func g() -> void:\n"
					"#\tprint(\"commented out\")\n"
					"\tpass\n") == "func f() -> void:\n"
								   "\tif true:\n"
								   "\t\tpass\n"
								   "\t\t# Inner.\n"
								   "\t# Outer.\n"
								   "\t# Left of f's block.\n"
								   "\tvar a := [\n"
								   "\t\t# First.\n"
								   "\t\t1,\n"
								   "\t\t# Last.\n"
								   "\t]\n"
								   "\t# End of f.\n"
								   "\n"
								   "\n"
								   "# Between.\n"
								   "\n"
								   "\n"
								   "func g() -> void:\n"
								   "\t#\tprint(\"commented out\")\n"
								   "\tpass\n");
}

// editor/gui/code_editor.cpp:1356-1371 (ed1daf0): the editor comments lines
// out after their indentation, and empty ones at the start.
// Spec 01 §1.1 item 2.
TEST_CASE("doc comments right before a declaration stay so, whatever column they have") {
	CHECK(formatted("func a():\n pass\n ## doc\nvar x\n") == "func a():\n\tpass\n\n\n## doc\nvar x\n");
	CHECK(formatted("func a():\n pass\n # c\n ## doc\n ## more\nvar x\n") == "func a():\n\tpass\n\t# c\n\n\n## doc\n## more\nvar x\n");
	CHECK(formatted("class A:\n func a():\n  pass\n  ## doc\n var x\n") == "class A:\n\tfunc a():\n\t\tpass\n\n\t## doc\n\tvar x\n");
	// Not before a blank line, nor before what is no declaration.
	CHECK(formatted("func a():\n pass\n ## doc\n\nvar x\n") == "func a():\n\tpass\n\t## doc\n\n\nvar x\n");
	CHECK(formatted("func a():\n if b:\n  pass\n  ## doc\n c()\n") == "func a():\n\tif b:\n\t\tpass\n\t\t## doc\n\tc()\n");
	CHECK(formatted("func a():\n b(func():\n  pass\n  ## doc\n , 2)\n") == "func a():\n\tb(func():\n\t\tpass\n\t\t## doc\n\t\t, 2)\n");
}

TEST_CASE("the first block says how wide a level is, also one in brackets") {
	CHECK(formatted(" #c\nvar x=[\nfunc():\n pass]\n") == "\t#c\nvar x = [\n\tfunc():\n\t\tpass]\n");
	CHECK(formatted("\t#c\nvar x = [\n\tfunc():\n\t\tpass]\n") == "\t#c\nvar x = [\n\tfunc():\n\t\tpass]\n");
}

TEST_CASE("formatting keeps the block at the end of a lambda on one line") {
	for (const char *source : { "func f():\n\tvar x = func(): if a:\n\t\tpass\n\telif b:\n\t\tpass\n\telse:\n\t\tpass\n\tg()\n", "func f():\n\tg(func(): return func():\n\t\tpass\n\t.bind(1), 2)\n\tk()\n", "var x = func():\n\tpass\n: get = f\n", "var x = [func(): if a:\n\tpass\nelse:\n\tpass, 1]\n" }) {
		CHECK(formatted(source) == source);
	}
}

TEST_CASE("comment lines keep the levels they have beyond their block, as code commented out in the editor does") {
	CHECK(formatted("extends Node\n"
					"#var a := [\n"
					"\t#1,\n"
					"#]\n"
					"func h() -> void:\n"
					"\tpass\n"
					"\t#if true:\n"
					"\t\t#print(1)\n"
					"#\n"
					"\t#print(2)\n"
					"var after := 1\n") == "extends Node\n"
										   "\n"
										   "\n"
										   "#var a := [\n"
										   "\t#1,\n"
										   "#]\n"
										   "func h() -> void:\n"
										   "\tpass\n"
										   "\t#if true:\n"
										   "\t\t#print(1)\n"
										   "\t#\n"
										   "\t#print(2)\n"
										   "\n"
										   "\n"
										   "var after := 1\n");
	CHECK(formatted("func f() -> void:\n"
					"    pass\n"
					"            # Two levels deeper.\n") == "func f() -> void:\n"
															 "\tpass\n"
															 "\t\t\t# Two levels deeper.\n");
	// Without a block to take a level's width from, a tab is one.
	CHECK(formatted("extends Node\n"
					"\t# a\n"
					"\t\t# b\n") == "extends Node\n"
									"\t# a\n"
									"\t\t# b\n");
}

TEST_CASE("formatting keeps line breaks, literals and the file's line breaks, and leaves files with syntax errors") {
	const std::string long_line = "var hit := space.intersect_ray(PhysicsRayQueryParameters3D.create(global_position, target, collision_mask, [self]))\n";
	CHECK(formatted(long_line) == long_line);
	const std::string kept = "func f(x: int) -> void:\n"
							 "\tif x == 0xFFFF: return\n"
							 "\telse: if x == 1_000: print('a', \"\"\"b\n"
							 "    c\"\"\", &\"d\", ^\"e\", r\"\\f\", 1e3)\n"
							 "\tvar y := (x + 1) * 2 if x || x and not x else -(x)\n";
	CHECK(formatted(kept) == kept);
	CHECK(formatted("var a=1\r\nvar b=2\r\n") == "var a = 1\r\nvar b = 2\r\n");
	CHECK(formatted("") == "");
	CHECK(formatted("# Only a comment") == "# Only a comment\n");
	const syntax::FormatResult broken = format_text("func f(:\n\tpass\n");
	CHECK_FALSE(broken.ok);
	CHECK(broken.error == "The file has syntax errors.");
}

// The old lexer ended a comment at "\n" or "\r\n" (lexer.cpp:451-457) and the
// old formatter trimmed only spaces and tabs from it (formatter.cpp:22-27,
// 429-432), so a file whose lines end "\r\r\n" kept a carriage return in its
// comments; the new comment token ends before it.
// `1.x` would be a number (docs/spec/01 §1.3.2).
TEST_CASE("a space stays between a number and a member of it") {
	CHECK(formatted("var a = 1  .x\nvar b = 0xFF .x\nvar c = 1.5 .x + 1. .x\nvar d = 1e3 .x\n") == "var a = 1 .x\nvar b = 0xFF .x\nvar c = 1.5 .x + 1. .x\nvar d = 1e3.x\n");
}

TEST_CASE("a comment keeps a carriage return that does not end its line") {
	CHECK(formatted("var a = 1 # b\r\r\n# c\r\r\n") == "var a = 1  # b\r\r\n# c\r\r\n");
}

// Architecture §2.1: real code. Run from the repository's root.
TEST_CASE("formatting the scripts of the syntax inputs and the benchmark keeps their code and changes nothing the second time") {
	const std::vector<SourceFile> sources = real_code_sources();
	for (const SourceFile &source : sources) {
		INFO(source.path);
		check_formatting(source.text);
	}
	CHECK(sources.size() > 90);
}
