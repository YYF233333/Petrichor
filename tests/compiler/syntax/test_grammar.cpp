// The grammar of docs/spec/01, production by production: sources with the tree
// each makes, written as syntax/tree_text.h says, and sources with the errors
// each gets. What the parser keeps of a refused source is in
// test_parse_recovery.cpp and test_parse_decls.cpp.

#include "doctest.h"
#include "syntax/tree_text.h"

#include <string>
#include <vector>

using namespace petrichor::tests;

namespace {

struct Case {
	std::string source;
	std::string expected; // The tree, or the errors, which begin with a line's number.
};
using Cases = std::vector<Case>;

bool refused(const Case &p_case) {
	return p_case.expected[0] >= '0' && p_case.expected[0] <= '9';
}

// The file's tree, or its errors, each `line:column: code: message` and a line
// break.
std::string read(const std::string &p_text) {
	Tables tables;
	const auto file = parse_text(tables, p_text);
	std::string errors;
	const std::vector<std::string> lines = diagnostic_lines(*file);
	for (size_t i = 0; i < lines.size(); i++) {
		const size_t message = lines[i].find(' ');
		errors += lines[i].substr(0, message) + " " + file->diagnostics[i].code + ":" + lines[i].substr(message) + "\n";
	}
	return errors.empty() ? tree_text(*file, 0) : errors;
}

// Each source between `p_before` and `p_after` makes the file whose tree is
// the expected one between `p_tree_before` and `p_tree_after`.
void check(const Cases &p_cases, const std::string &p_before, const std::string &p_after, const std::string &p_tree_before, const std::string &p_tree_after) {
	for (const Case &each : p_cases) {
		const std::string found = read(p_before + each.source + p_after);
		const std::string wanted = refused(each) ? each.expected : p_tree_before + each.expected + p_tree_after;
		CHECK_MESSAGE(found == wanted, each.source, "\ngives\n", found, "\nand not\n", wanted);
	}
}

void check_members(const Cases &p_cases) {
	check(p_cases, "", "", "File(", ")");
}

// Expressions, on the second line of the file.
void check_values(const Cases &p_cases) {
	check(p_cases, "var r =\\\n", "\n", "File(VarDecl:r(Initializer=", "))");
}

} // namespace

TEST_CASE("lines continue over blank and comment lines, which have no indentation") {
	check_members({
			{ "extends Node\n  # note\nfunc f():\n\tpass\n", "ExtendsClause(Node) FuncDecl:f(Params=List Body=Block(PassStmt))" },
			{ "func f():\n   \n\tpass\n  # note\n\treturn\n", "FuncDecl:f(Params=List Body=Block(PassStmt ReturnStmt))" },
			{ "func f():\n\treturn 1 + \\\n\n  # note\n    2\n", "FuncDecl:f(Params=List Body=Block(ReturnStmt(BinaryChain(1 + 2))))" },
			// Inside brackets it does nothing.
			{ "var a := f(1 + \\\n\t2, \\\n\n  # note\n3 \\\n)\n", "VarDecl:a{INFERRED}(Initializer=PostfixChain(f CallLink(BinaryChain(1 + 2) 3)))" },
			// Nor where no line follows.
			{ "var a := 1 \\\n\n# note\n", "VarDecl:a{INFERRED}(Initializer=1)" },
			{ "var a := 1 + \\\n", "2:1: expected: Expected an expression, found the end of the line.\n" },
			{ "func f():\n\tpass\nfunc g():\n  pass\n", "4:1: indent: This file is indented with tabs, and this line has spaces.\n" },
			// Of every line that is a block's, the branches of its statements too.
			{ "func f():\n\tif a:\n\t\tpass\n else:\n\t\tpass\n", "4:1: indent: This file is indented with tabs, and this line has spaces.\n" },
			{ "func f():\n\tg(func(): if a:\n\t\tpass\n else: pass)\n", "4:1: indent: This file is indented with tabs, and this line has spaces.\n" },
			{ "class A:\n\tvar a = func():\n\t\tpass\n : get=f\n", "4:1: indent: This file is indented with tabs, and this line has spaces.\n" },
			{ "class A:\n\tenum B\n {C}\n", "3:1: indent: This file is indented with tabs, and this line has spaces.\n" },
			{ "func f():\n\tg((func():\n\t\tpass\n .h()))\n", "FuncDecl:f(Params=List Body=Block(ExprStmt(PostfixChain(g CallLink(Paren(PostfixChain(Lambda:-(Params=List Body=Block(PassStmt)) .h CallLink)))))))" },
			{ "func f():\n \tpass\n", "2:1: indent: This file is indented with spaces, and this line has tabs.\n" },
			{ "var a := \"\xC3\xA9\" # \xE2\x82\nvar b\xFF := 1\n", "1:16: encoding: This is not UTF-8. Save the file as UTF-8.\n" },
	});
}

// 01 §1.1 item 4, §1.2 item 3.
TEST_CASE("semicolons separate statements, of which only the last may be compound, and members") {
	check_members({
			{ "func f():\n\treturn;\n", "FuncDecl:f(Params=List Body=Block(ReturnStmt))" },
			{ "func f(): return;\n", "FuncDecl:f(Params=List Body=Block(ReturnStmt))" },
			{ "func f():\n\tpass; return 1;\n", "FuncDecl:f(Params=List Body=Block(PassStmt ReturnStmt(1)))" },
			{ "func f():\n\tif a: if b: c()\n\tpass\n", "FuncDecl:f(Params=List Body=Block(IfStmt(IfBranch(Condition=a Body=Block(IfStmt(IfBranch(Condition=b Body=Block(ExprStmt(PostfixChain(c CallLink)))))))) PassStmt))" },
			{ "func f():\n\ta(); for i in b: c(); d()\n\tpass\n", "FuncDecl:f(Params=List Body=Block(ExprStmt(PostfixChain(a CallLink)) ForStmt:i(Iterable=b Body=Block(ExprStmt(PostfixChain(c CallLink)) ExprStmt(PostfixChain(d CallLink)))) PassStmt))" },
			{ "func f(): pass; while a: pass\nvar b := 1\n", "FuncDecl:f(Params=List Body=Block(PassStmt WhileStmt(Condition=a Body=Block(PassStmt)))) VarDecl:b{INFERRED}(Initializer=1)" },
			{ "func f():\n\tif a: match b:\n\t\t1: pass\n\telse: pass\n", "FuncDecl:f(Params=List Body=Block(IfStmt(IfBranch(Condition=a Body=Block(MatchStmt(Subject=b Branches=List(MatchBranch(Patterns=List(ValuePattern(1)) Body=Block(PassStmt)))))) ElseBranch(Block(PassStmt)))))" },
			{ "var a := 1;; var b := 2; ;\nfunc f():\n\tpass;; ; return ;;\n", "VarDecl:a{INFERRED}(Initializer=1) VarDecl:b{INFERRED}(Initializer=2) FuncDecl:f(Params=List Body=Block(PassStmt ReturnStmt))" },
			{ "var a := 1; var b := 2;\nsignal s; enum { A };\n", "VarDecl:a{INFERRED}(Initializer=1) VarDecl:b{INFERRED}(Initializer=2) SignalDecl:s EnumDecl:-(Values=List(EnumValue:A))" },
			{ "struct S:\n\tvar a: int; var b: int;\ninterface I:\n\tvar a: int; func f();\n", "StructDecl:S(Body=Block(VarDecl:a(Type=int) VarDecl:b(Type=int))) InterfaceDecl:I(Body=Block(VarDecl:a(Type=int) FuncDecl:f(Params=List)))" },
			// To the end of the line it is all the body.
			{ "func f(): pass; var a := 1\n", "FuncDecl:f(Params=List Body=Block(PassStmt VarDecl:a{INFERRED}(Initializer=1)))" },
			{ "func f():\n\tif a: b(); return\n\telse: pass;\n", "FuncDecl:f(Params=List Body=Block(IfStmt(IfBranch(Condition=a Body=Block(ExprStmt(PostfixChain(b CallLink)) ReturnStmt)) ElseBranch(Block(PassStmt)))))" },
	});
}

// 01 §1.2 item 3: the branch goes to the only `if` that can take it.
TEST_CASE("an elif or else after a body on one line that ends in an if") {
	const std::string either = " could belong to either \"if\" before it. Write the one-line body as an indented block.\n";
	check_members({
			{ "func f():\n\tif a: b()\n\telse: if c: d()\n\telif e: g()\n\telse: h()\n", "FuncDecl:f(Params=List Body=Block(IfStmt(IfBranch(Condition=a Body=Block(ExprStmt(PostfixChain(b CallLink)))) ElseBranch(Block(IfStmt(IfBranch(Condition=c Body=Block(ExprStmt(PostfixChain(d CallLink)))) IfBranch(Condition=e Body=Block(ExprStmt(PostfixChain(g CallLink)))) ElseBranch(Block(ExprStmt(PostfixChain(h CallLink))))))))))" },
			{ "func f():\n\tif a:\n\t\tb()\n\telse: if c:\n\t\td()\n\telse:\n\t\te()\n", "FuncDecl:f(Params=List Body=Block(IfStmt(IfBranch(Condition=a Body=Block(ExprStmt(PostfixChain(b CallLink)))) ElseBranch(Block(IfStmt(IfBranch(Condition=c Body=Block(ExprStmt(PostfixChain(d CallLink)))) ElseBranch(Block(ExprStmt(PostfixChain(e CallLink))))))))))" },
			{ "func f():\n\tfor a in b: if c: d()\n\telse: e()\n", "FuncDecl:f(Params=List Body=Block(ForStmt:a(Iterable=b Body=Block(IfStmt(IfBranch(Condition=c Body=Block(ExprStmt(PostfixChain(d CallLink)))) ElseBranch(Block(ExprStmt(PostfixChain(e CallLink)))))))))" },
			{ "func f(): if a: b()\nelse: c()\n", "FuncDecl:f(Params=List Body=Block(IfStmt(IfBranch(Condition=a Body=Block(ExprStmt(PostfixChain(b CallLink)))) ElseBranch(Block(ExprStmt(PostfixChain(c CallLink)))))))" },
			{ "func f():\n\ta(); if b: c()\n\telse: d()\n", "FuncDecl:f(Params=List Body=Block(ExprStmt(PostfixChain(a CallLink)) IfStmt(IfBranch(Condition=b Body=Block(ExprStmt(PostfixChain(c CallLink)))) ElseBranch(Block(ExprStmt(PostfixChain(d CallLink)))))))" },
			{ "func f():\n\tif a:\n\t\tif b: c()\n\telse: d()\n", "FuncDecl:f(Params=List Body=Block(IfStmt(IfBranch(Condition=a Body=Block(IfStmt(IfBranch(Condition=b Body=Block(ExprStmt(PostfixChain(c CallLink))))))) ElseBranch(Block(ExprStmt(PostfixChain(d CallLink)))))))" },
			{ "func f():\n\tif a: if b: c()\n\telse: d()\n", "3:2: dangling_else: \"else\"" + either },
			{ "func f():\n\tif a: if b: c()\n\telif d: e()\n", "3:2: dangling_else: \"elif\"" + either },
			{ "func f():\n\tif a: if b:\n\t\tc()\n\telse: d()\n", "4:2: dangling_else: \"else\"" + either },
			{ "func f():\n\tif a: b()\n\telif c: if d: e()\n\telse: g()\n", "4:2: dangling_else: \"else\"" + either },
			{ "func f():\n\tif a: b()\n\telse: if c: if d: e()\n\telse: g()\n", "4:2: dangling_else: \"else\"" + either },
			{ "func f():\n\tif a: for b in c: if d: e()\n\telse: g()\n", "3:2: dangling_else: \"else\"" + either },
	});
}

// What GDScript writes and 01 does not allow keeps its whole tree, from which
// the migration writes what 01 allows.
TEST_CASE("what is refused of GDScript is kept") {
	const auto kept = [](const std::string &p_text, const std::string &p_tree) {
		Tables tables;
		const auto file = parse_text(tables, p_text);
		CHECK_MESSAGE(file->has_errors(), p_text);
		const std::string found = tree_text(*file, 0);
		CHECK_MESSAGE(found == "File(" + p_tree + ")", p_text, "\ngives\n", found);
	};
	kept("signal died(who, how: int = 1)\n", "SignalDecl:died(Params=List(Field:who(Missing) Field!:how(int)))");
	kept("@abstract func f(a: int = 1)\n", "FuncDecl:f(Annotations=List(Annotation:abstract) Params=List(Param:a(Type=int Default=1)))");
	kept("func f():\n\tif a: if b: c\n\telse: d\n", "FuncDecl:f(Params=List Body=Block(IfStmt(IfBranch(Condition=a Body=Block(IfStmt(IfBranch(Condition=b Body=Block(ExprStmt(c))) ElseBranch(Block(ExprStmt(d)))))))))");
	kept("enum E {}\nclass X extends Y: pass; var a := 1\nclass Z: func f(): pass\nvar b := 1\n", "EnumDecl:E(Values=List) ClassDecl:X(Extends=ExtendsClause(Y) Body=Block(PassStmt VarDecl:a{INFERRED}(Initializer=1))) ClassDecl:Z(Body=Block(FuncDecl:f(Params=List Body=Block(PassStmt)))) VarDecl:b{INFERRED}(Initializer=1)");
	kept("class X: @export var a := 1\nclass Z: static var b := 1\nvar c := 1\n", "ClassDecl:X(Body=Block(Annotation:export VarDecl:a{INFERRED}(Initializer=1))) ClassDecl:Z(Body=Block(VarDecl:b{STATIC INFERRED}(Initializer=1))) VarDecl:c{INFERRED}(Initializer=1)");
	kept("func f():\n\tif a: @warning_ignore(\"x\") b\n\tc = 2 ** 3 ** 4\n", "FuncDecl:f(Params=List Body=Block(IfStmt(IfBranch(Condition=a Body=Block(Annotation:warning_ignore{PARENS}(\"x\") ExprStmt(b)))) AssignStmt:=(Target=c Value=BinaryChain(2 ** 3 ** 4))))");
}

// 01 §1.2 item 4.
TEST_CASE("a lambda ends with its line, its block, or the comma or bracket after it") {
	check_values({
			{ "[func(): return 1, func(): pass; return 2]", "ArrayLiteral(Lambda:-(Params=List Body=Block(ReturnStmt(1))) Lambda:-(Params=List Body=Block(PassStmt ReturnStmt(2))))" },
			{ "f(func(): return g(1,\n\t\t2))", "PostfixChain(f CallLink(Lambda:-(Params=List Body=Block(ReturnStmt(PostfixChain(g CallLink(1 2)))))))" },
			{ "[func(): return $A/\n\tB]", "2:20: expected: Expected an expression, found the end of the line.\n" },
			{ "[func(): return 1 +\n\t2]", "2:20: expected: Expected an expression, found the end of the line.\n" },
			{ "[func(): if a:\nb()]", "2:14: expected: The next line has to be indented.\n" },
			// The line ends the lambda, and the array has another value.
			{ "[func(): return 1\n\t, 2]", "ArrayLiteral(Lambda:-(Params=List Body=Block(ReturnStmt(1))) 2)" },
			{ "f(func():\n\t\tpass\n, 2)", "PostfixChain(f CallLink(Lambda:-(Params=List Body=Block(PassStmt)) 2))" },
			{ "f(func():\n\t\tpass, 2)", "PostfixChain(f CallLink(Lambda:-(Params=List Body=Block(PassStmt)) 2))" },
			// The block is deeper than the statement's first line, whatever line
			// the lambda's header ends on, and a comma or bracket ends it anywhere.
			{ "f(func(a,\n\t\t\tb):\n\t\tpass)", "PostfixChain(f CallLink(Lambda:-(Params=List(Param:a Param:b) Body=Block(PassStmt))))" },
			{ "f(\n\t\tfunc():\n\t\t\tpass\n\t, 2)", "PostfixChain(f CallLink(Lambda:-(Params=List Body=Block(PassStmt)) 2))" },
			{ "f(\n\t\tfunc():\n\t\t\tif a:\n\t\t\t\tpass\n\t\t)", "PostfixChain(f CallLink(Lambda:-(Params=List Body=Block(IfStmt(IfBranch(Condition=a Body=Block(PassStmt)))))))" },
			{ "f(\n\t\tfunc():\n\tpass)", "PostfixChain(f CallLink(Lambda:-(Params=List Body=Block(PassStmt))))" },
			{ "f(func():\n, 2)", "2:9: expected: The next line has to be indented.\n" },
			{ "f(func():\n\tmatch a:\n\t\t1: g(func():\n\t\t\tpass), 3)", "PostfixChain(f CallLink(Lambda:-(Params=List Body=Block(MatchStmt(Subject=a Branches=List(MatchBranch(Patterns=List(ValuePattern(1)) Body=Block(ExprStmt(PostfixChain(g CallLink(Lambda:-(Params=List Body=Block(PassStmt))))))))))) 3))" },
			{ "f(func():\n\t\tpass\n\tpass)", "4:1: indent: The indentation of this line matches no block before it.\n" },
			// Also in a block of the lambda's block.
			{ "f(func():\n\t\tif a:\n\t\t\tg(), 2)", "PostfixChain(f CallLink(Lambda:-(Params=List Body=Block(IfStmt(IfBranch(Condition=a Body=Block(ExprStmt(PostfixChain(g CallLink))))))) 2))" },
			{ "f(func():\n\t\twhile a:\n\t\t\tif b: g(), 2)", "PostfixChain(f CallLink(Lambda:-(Params=List Body=Block(WhileStmt(Condition=a Body=Block(IfStmt(IfBranch(Condition=b Body=Block(ExprStmt(PostfixChain(g CallLink))))))))) 2))" },
			// The commas between a branch's patterns end nothing.
			{ "f(func():\n\t\tmatch a:\n\t\t\t1, 2: g(), 3)", "PostfixChain(f CallLink(Lambda:-(Params=List Body=Block(MatchStmt(Subject=a Branches=List(MatchBranch(Patterns=List(ValuePattern(1) ValuePattern(2)) Body=Block(ExprStmt(PostfixChain(g CallLink)))))))) 3))" },
			{ "f(func():\n\t\tmatch a:\n\t\t\t1, 2:\n\t\t\t\tg(), 3)", "PostfixChain(f CallLink(Lambda:-(Params=List Body=Block(MatchStmt(Subject=a Branches=List(MatchBranch(Patterns=List(ValuePattern(1) ValuePattern(2)) Body=Block(ExprStmt(PostfixChain(g CallLink)))))))) 3))" },
	});
}

// 01 §1.2 item 4: only the end of the line ends such a body, whatever lines its
// own brackets take, and what follows goes on with the lambda.
TEST_CASE("the body of a lambda on one line ends with that line") {
	check_members({
			{ "var x=[func(): return g(func():\n pass)\n .call()]\n", "VarDecl:x(Initializer=ArrayLiteral(PostfixChain(Lambda:-(Params=List Body=Block(ReturnStmt(PostfixChain(g CallLink(Lambda:-(Params=List Body=Block(PassStmt))))))) .call CallLink)))" },
			{ "var x=[func(): return g(func(): pass)\n .call()]\n", "VarDecl:x(Initializer=ArrayLiteral(PostfixChain(Lambda:-(Params=List Body=Block(ReturnStmt(PostfixChain(g CallLink(Lambda:-(Params=List Body=Block(PassStmt))))))) .call CallLink)))" },
			{ "var x=[func(): return $a\n/b]\n", "VarDecl:x(Initializer=ArrayLiteral(BinaryChain(Lambda:-(Params=List Body=Block(ReturnStmt($\"a\"))) / b)))" },
			{ "var x=[func(): return $a\n/2]\n", "VarDecl:x(Initializer=ArrayLiteral(BinaryChain(Lambda:-(Params=List Body=Block(ReturnStmt($\"a\"))) / 2)))" },
			{ "var x=f(func(): match(x),func():\n pass)\n", "VarDecl:x(Initializer=PostfixChain(f CallLink(Lambda:-(Params=List Body=Block(ExprStmt(PostfixChain(match CallLink(x))))) Lambda:-(Params=List Body=Block(PassStmt)))))" },
			{ "var x=func(): return y \\\n .call()\n", "VarDecl:x(Initializer=Lambda:-(Params=List Body=Block(ReturnStmt(PostfixChain(y .call CallLink)))))" },
			{ "var x=func(): return y \\\n #c\n .call()\n", "VarDecl:x(Initializer=Lambda:-(Params=List Body=Block(ReturnStmt(PostfixChain(y .call CallLink)))))" },
			{ "var x=func(): return y \\\n\n .call()\n", "VarDecl:x(Initializer=Lambda:-(Params=List Body=Block(ReturnStmt(PostfixChain(y .call CallLink)))))" },
			{ "func f():\n\tg(func(): return h(func():\n\t\tpass\n\t).bind(1), 2)\n\tk()\n", "FuncDecl:f(Params=List Body=Block(ExprStmt(PostfixChain(g CallLink(Lambda:-(Params=List Body=Block(ReturnStmt(PostfixChain(h CallLink(Lambda:-(Params=List Body=Block(PassStmt))) .bind CallLink(1))))) 2))) ExprStmt(PostfixChain(k CallLink))))" },
			{ "func f():\n\tg(func(): x = [1,\n\t2]\n\t, 3)\n", "FuncDecl:f(Params=List Body=Block(ExprStmt(PostfixChain(g CallLink(Lambda:-(Params=List Body=Block(AssignStmt:=(Target=x Value=ArrayLiteral(1 2)))) 3)))))" },
	});
}

TEST_CASE("the block of a lambda ends before a line of the block around, and brackets go on after it") {
	check_members({
			{ "var x=(func():\n pass\n.call())\n", "VarDecl:x(Initializer=Paren(PostfixChain(Lambda:-(Params=List Body=Block(PassStmt)) .call CallLink)))" },
			{ "var x = [func():\n return 1\nif c else f]\n", "VarDecl:x(Initializer=ArrayLiteral(TernaryChain(Lambda:-(Params=List Body=Block(ReturnStmt(1))) c f)))" },
			{ "var x = [func(): return 1\nif c else f]\n", "VarDecl:x(Initializer=ArrayLiteral(TernaryChain(Lambda:-(Params=List Body=Block(ReturnStmt(1))) c f)))" },
			{ "var x=f(func(a=func():\n pass\n pass):pass)\n", "VarDecl:x(Initializer=PostfixChain(f CallLink(Lambda:-(Params=List(Param:a(Default=Lambda:-(Params=List Body=Block(PassStmt PassStmt)))) Body=Block(PassStmt)))))" },
			{ "var x=f(func(a=func():\npass):pass)\n", "1:22: expected: The next line has to be indented.\n" },
			// A comma at the start of a line ends it too, at whatever depth it stands.
			{ "var x=f(\n\tfunc(n):\n\t\treturn n\n\t,\n\t5\n)\n", "VarDecl:x(Initializer=PostfixChain(f CallLink(Lambda:-(Params=List(Param:n) Body=Block(ReturnStmt(n))) 5)))" },
			{ "var x=f(\n\tfunc(n):\n\t\treturn n\n\t\t\t,\n\t5\n)\n", "VarDecl:x(Initializer=PostfixChain(f CallLink(Lambda:-(Params=List(Param:n) Body=Block(ReturnStmt(n))) 5)))" },
			{ "var x=f(\n\tfunc(n):\n\t\tif n:\n\t\t\treturn n\n, 5)\n", "VarDecl:x(Initializer=PostfixChain(f CallLink(Lambda:-(Params=List(Param:n) Body=Block(IfStmt(IfBranch(Condition=n Body=Block(ReturnStmt(n)))))) 5)))" },
			{ "var x=f(func():\n pass\n\t)\n", "VarDecl:x(Initializer=PostfixChain(f CallLink(Lambda:-(Params=List Body=Block(PassStmt)))))" },
			{ "var x=f(func():\n match=func():\n  pass, y)\n", "VarDecl:x(Initializer=PostfixChain(f CallLink(Lambda:-(Params=List Body=Block(AssignStmt:=(Target=match Value=Lambda:-(Params=List Body=Block(PassStmt))))) y)))" },
			{ "var x=f(func():\n @warning_ignore(\"x\") match y:\n  1,2: pass)\n", "VarDecl:x(Initializer=PostfixChain(f CallLink(Lambda:-(Params=List Body=Block(Annotation:warning_ignore{PARENS}(\"x\") MatchStmt(Subject=y Branches=List(MatchBranch(Patterns=List(ValuePattern(1) ValuePattern(2)) Body=Block(PassStmt)))))))))" },
			{ "func f():\n\tg(func():\n\t\tif a: h(func():\n\t\t\tpass)\n\t\telse: k()\n\t)\n", "FuncDecl:f(Params=List Body=Block(ExprStmt(PostfixChain(g CallLink(Lambda:-(Params=List Body=Block(IfStmt(IfBranch(Condition=a Body=Block(ExprStmt(PostfixChain(h CallLink(Lambda:-(Params=List Body=Block(PassStmt))))))) ElseBranch(Block(ExprStmt(PostfixChain(k CallLink))))))))))))" },
			{ "var x = func():\n\tpass\n: get=f\n", "VarDecl:x(Initializer=Lambda:-(Params=List Body=Block(PassStmt)) Accessors=AccessorList(NamedAccessor:f))" },
			{ "var x={a.func():\n 1}\n", "VarDecl:x(Initializer=DictLiteral(DictEntry(Key=PostfixChain(a .func CallLink) Value=1)))" },
			{ "var x={x is func():\n 1}\n", "VarDecl:x(Initializer=DictLiteral(DictEntry(Key=TypeTest(Operand=x Type=FuncType(Params=List)) Value=1)))" },
	});
}

// 01 §1.2 items 3 and 4: the block ends the body on one line, and the statement
// around it unless brackets go on.
TEST_CASE("a compound statement or lambda at the end of a lambda on one line opens a block") {
	check_members({
			{ "var x=func(): if a:\n pass\n", "VarDecl:x(Initializer=Lambda:-(Params=List Body=Block(IfStmt(IfBranch(Condition=a Body=Block(PassStmt))))))" },
			{ "func f():\n\tvar a = func(): return func():\n\t\tpass\n\tk()\n", "FuncDecl:f(Params=List Body=Block(VarDecl:a(Initializer=Lambda:-(Params=List Body=Block(ReturnStmt(Lambda:-(Params=List Body=Block(PassStmt)))))) ExprStmt(PostfixChain(k CallLink))))" },
			{ "var x=[func(): if a:\n pass]\n", "VarDecl:x(Initializer=ArrayLiteral(Lambda:-(Params=List Body=Block(IfStmt(IfBranch(Condition=a Body=Block(PassStmt)))))))" },
			{ "func f():\n\tg(func(): return func():\n\t\tpass\n\t, 2)\n\tk()\n", "FuncDecl:f(Params=List Body=Block(ExprStmt(PostfixChain(g CallLink(Lambda:-(Params=List Body=Block(ReturnStmt(Lambda:-(Params=List Body=Block(PassStmt))))) 2))) ExprStmt(PostfixChain(k CallLink))))" },
			{ "func f():\n\tg(func(): return func():\n\t\tpass\n\t.bind(1), 2)\n\tk()\n", "FuncDecl:f(Params=List Body=Block(ExprStmt(PostfixChain(g CallLink(PostfixChain(Lambda:-(Params=List Body=Block(ReturnStmt(Lambda:-(Params=List Body=Block(PassStmt))))) .bind CallLink(1)) 2))) ExprStmt(PostfixChain(k CallLink))))" },
			{ "var x=func(): if a: pass\nelse: pass\n", "VarDecl:x(Initializer=Lambda:-(Params=List Body=Block(IfStmt(IfBranch(Condition=a Body=Block(PassStmt)) ElseBranch(Block(PassStmt))))))" },
			{ "func f():\n\tvar x=func(): if a:\n\t\tpass\n\telif b:\n\t\tpass\n\telse:\n\t\tpass\n\tg()\n", "FuncDecl:f(Params=List Body=Block(VarDecl:x(Initializer=Lambda:-(Params=List Body=Block(IfStmt(IfBranch(Condition=a Body=Block(PassStmt)) IfBranch(Condition=b Body=Block(PassStmt)) ElseBranch(Block(PassStmt)))))) ExprStmt(PostfixChain(g CallLink))))" },
			{ "var x=[func(): if a:\n pass\nelse:\n pass, 1]\n", "VarDecl:x(Initializer=ArrayLiteral(Lambda:-(Params=List Body=Block(IfStmt(IfBranch(Condition=a Body=Block(PassStmt)) ElseBranch(Block(PassStmt))))) 1))" },
	});
}

TEST_CASE("the words of the grammar that are names elsewhere") {
	check_members({
			{ "var match := 1\n", "VarDecl:match{INFERRED}(Initializer=1)" },
			{ "func f():\n\tmatch(x)\n", "FuncDecl:f(Params=List Body=Block(ExprStmt(PostfixChain(match CallLink(x)))))" },
			{ "func f():\n\tmatch = 1\n\tmatch.x += 1\n\tmatch[0] = 1\n", "FuncDecl:f(Params=List Body=Block(AssignStmt:=(Target=match Value=1) AssignStmt:+=(Target=PostfixChain(match .x) Value=1) AssignStmt:=(Target=PostfixChain(match SubscriptLink(0)) Value=1)))" },
			{ "func f():\n\tmatch.g = func():\n\t\tpass\n", "FuncDecl:f(Params=List Body=Block(AssignStmt:=(Target=PostfixChain(match .g) Value=Lambda:-(Params=List Body=Block(PassStmt)))))" },
			{ "func f():\n\tmatch (x):\n\t\t_: pass\n", "FuncDecl:f(Params=List Body=Block(MatchStmt(Subject=Paren(x) Branches=List(MatchBranch(Patterns=List(WildcardPattern) Body=Block(PassStmt))))))" },
			{ "func f():\n\tmatch [a, b]:\n\t\t_: pass\n", "FuncDecl:f(Params=List Body=Block(MatchStmt(Subject=ArrayLiteral(a b) Branches=List(MatchBranch(Patterns=List(WildcardPattern) Body=Block(PassStmt))))))" },
			{ "func f():\n\tmatch -x:\n\t\t_: pass\n", "FuncDecl:f(Params=List Body=Block(MatchStmt(Subject=Unary:-(x) Branches=List(MatchBranch(Patterns=List(WildcardPattern) Body=Block(PassStmt))))))" },
			{ "func f():\n\tmatch x\n", "2:9: expected: Expected \":\", found the end of the line.\n" },
			// The lambda's own name is a bare name in its body.
			{ "var f = func None(): pass\n", "1:14: misplaced: \"None\" is the empty value, like null, so it cannot be a name.\n" },
	});
}

// 01 §1.3.2.
TEST_CASE("an underscore in a number stands behind one of its digits") {
	const std::string behind = " number: In a number, one \"_\" can stand behind each digit.\n";
	check_values({
			{ "0x_F", "2:3:" + behind },
			{ "1__0", "2:3:" + behind },
			{ "1._5", "2:3:" + behind },
			{ "1e_5", "2:1: number: \"1e_5\" is not a number.\n" },
			{ "[1_000, 1_, 0xF_f_, 0b1_0, 1_.5_e1_, 1_e5]", "ArrayLiteral(1000 1 255 2 15.000000 100000.000000)" },
	});
}

// 01 §1.4.1.
TEST_CASE("the head of a file") {
	check_members({
			{ "class_name A\nextends B\nimplements I, J[int]\n", "ClassNameClause:A ExtendsClause(B) ImplementsClause(I J[int])" },
			{ "extends B\nclass_name A\nimplements I\n", "ExtendsClause(B) ClassNameClause:A ImplementsClause(I)" },
			{ "class_name A extends B implements I\n", "ClassNameClause:A ExtendsClause(B) ImplementsClause(I)" },
			{ "extends B class_name A implements I\n", "ExtendsClause(B) ClassNameClause:A ImplementsClause(I)" },
			{ "extends \"res://b.pet\" class_name A\n", "ExtendsClause(\"res://b.pet\") ClassNameClause:A" },
			{ "class_name Cache[K, V: Node & Pool.Item[K],]\nextends Pool[K].Inner[V]\n", "ClassNameClause:Cache(List(TypeParam:K TypeParam:V(Node Pool.Item[K]))) ExtendsClause(Pool[K].Inner[V])" },
			{ "extends B\npass\n", "ExtendsClause(B) PassStmt" },
			{ "implements I\nclass_name A\n", "2:1: misplaced: \"class_name\" comes before \"implements\".\n" },
			{ "implements I\nextends B\n", "2:1: misplaced: \"extends\" comes before \"implements\".\n" },
			{ "implements I extends B\n", "1:14: misplaced: \"extends\" comes before \"implements\".\n" },
			{ "class_name A\nclass_name B\n", "2:1: twice: The class already has a name.\n" },
			{ "pass\nextends B\n", "2:1: misplaced: \"extends\" comes before the variables and functions of the class.\n" },
	});
}

TEST_CASE("the head of an inner class") {
	check_members({
			{ "class X[T] extends Y[T] implements I[T], J:\n\tpass\n", "ClassDecl:X(TypeParams=List(TypeParam:T) Extends=ExtendsClause(Y[T]) Implements=ImplementsClause(I[T] J) Body=Block(PassStmt))" },
			{ "class X:\n\textends Y implements I\n\tvar a := 1\n", "ClassDecl:X(Body=Block(ExtendsClause(Y) ImplementsClause(I) VarDecl:a{INFERRED}(Initializer=1)))" },
			{ "class X:\n\textends Y\n\timplements I\n", "ClassDecl:X(Body=Block(ExtendsClause(Y) ImplementsClause(I)))" },
			{ "class X implements I extends Y:\n\tpass\n", "1:22: misplaced: \"extends\" comes before \"implements\".\n" },
			{ "class X:\n\timplements I\n\textends Y\n", "ClassDecl:X(Body=Block(ImplementsClause(I) ExtendsClause(Y)))" },
			{ "class X:\n\t\"doc\"\n\t@warning_ignore_start(\"x\")\n\textends Y\n", "ClassDecl:X(Body=Block(CommentString Annotation:warning_ignore_start{PARENS}(\"x\") ExtendsClause(Y)))" },
	});
}

TEST_CASE("the path of a file, and the names of classes within it") {
	check_members({
			{ "extends \"a.pet\"\n", "ExtendsClause(\"a.pet\")" },
			{ "extends \"a.pet\".B[int].in class_name C\n", "ExtendsClause(\"a.pet\".B[int].in) ClassNameClause:C" },
			{ "class X extends \"a.pet\".B: pass\n", "ClassDecl:X(Extends=ExtendsClause(\"a.pet\".B) Body=Block(PassStmt))" },
			{ "extends \"a.pet\"[int]\n", "1:16: expected: Expected the end of the line, found \"[\".\n" },
			{ "extends \"a.pet\".\n", "1:17: expected: Expected a type name, found the end of the line.\n" },
	});
}

// 01 §1.2 item 3.
TEST_CASE("a class, a struct and an interface with one member on their line") {
	const std::string bare = " expected: In the line of its class, struct or interface a member has no annotation and no \"static\". Write it on the next line.\n";
	check_members({
			{ "class X extends Y: pass\nvar a\n", "ClassDecl:X(Extends=ExtendsClause(Y) Body=Block(PassStmt)) VarDecl:a" },
			{ "class X: pub var a := 1;\nstruct S: var a := 1\ninterface I: signal s\n", "ClassDecl:X(Body=Block(VarDecl:a{PUB INFERRED}(Initializer=1))) StructDecl:S(Body=Block(VarDecl:a{INFERRED}(Initializer=1))) InterfaceDecl:I(Body=Block(SignalDecl:s))" },
			{ "class X: class Y: func f():\n\tpass\nvar a\n", "ClassDecl:X(Body=Block(ClassDecl:Y(Body=Block(FuncDecl:f(Params=List Body=Block(PassStmt)))))) VarDecl:a" },
			{ "class X: var a:\n\tget: return 1\nvar b\n", "ClassDecl:X(Body=Block(VarDecl:a(Accessors=AccessorList(GetterDecl(Block(ReturnStmt(1))))))) VarDecl:b" },
			{ "class X: \"doc\"\nstruct S: \"doc\"\n", "ClassDecl:X(Body=Block(CommentString)) StructDecl:S(Body=Block(CommentString))" },
			{ "struct S: var a: int; var b: int\n", "1:23: expected: Expected the end of the line, found \"var\".\n" },
			{ "class X: @export var a := 1\n", "1:10:" + bare },
			{ "class X: @warning_ignore_start(\"x\")\nvar a\n", "1:10:" + bare },
			{ "class X: pub static func f(): pass\n", "1:14:" + bare },
			{ "class X: extends Y\n", "1:10: expected: Expected a declaration, found \"extends\".\n" },
	});
}

// 01 §1.4.1 item 1: @abstract at the start of a file looks at the next item only.
TEST_CASE("the annotations at the start of a file are its class's or the first member's") {
	check_members({
			{ "@abstract\nvar x := 1\n", "Annotation:abstract VarDecl:x{INFERRED}(Initializer=1)" },
			{ "@abstract\nenum E { A }\n", "Annotation:abstract EnumDecl:E(Values=List(EnumValue:A))" },
			{ "@abstract class_name A\n", "Annotation:abstract ClassNameClause:A" },
			{ "@abstract\n", "Annotation:abstract" },
			{ "@abstract\n\n# note\nfunc f()\n", "FuncDecl:f(Annotations=List(Annotation:abstract) Params=List)" },
			{ "@abstract pub async func f()\n", "FuncDecl:f{PUB ASYNC}(Annotations=List(Annotation:abstract) Params=List)" },
			{ "@abstract\npub class X:\n\tpass\n", "ClassDecl:X{PUB}(Annotations=List(Annotation:abstract) Body=Block(PassStmt))" },
			{ "@abstract\n@abstract\nfunc f()\n", "Annotation:abstract FuncDecl:f(Annotations=List(Annotation:abstract) Params=List)" },
			{ "@abstract\n@rpc\nfunc f(): pass\n", "Annotation:abstract FuncDecl:f(Annotations=List(Annotation:rpc) Params=List Body=Block(PassStmt))" },
			{ "@abstract\n\"doc\"\n@warning_ignore_start(\"x\")\n@export_group(\"x\")\n@warning_ignore(\"x\")\nfunc f()\n", "FuncDecl:f(Annotations=List(Annotation:abstract CommentString Annotation:warning_ignore_start{PARENS}(\"x\") Annotation:export_group{PARENS}(\"x\") Annotation:warning_ignore{PARENS}(\"x\")) Params=List)" },
			{ "@abstract\n\"doc\"\n@warning_ignore(\"x\")\nvar a\n", "Annotation:abstract CommentString VarDecl:a(Annotations=List(Annotation:warning_ignore{PARENS}(\"x\")))" },
			{ "extends A\n@abstract\nfunc f()\n", "ExtendsClause(A) FuncDecl:f(Annotations=List(Annotation:abstract) Params=List)" },
			{ "@warning_ignore(\"x\")\n@tool\nvar a\n", "2:2: annotation: @tool stands before \"class_name\", \"extends\" and the members of the class.\n" },
			{ "extends A\n@tool\nvar a\n", "2:2: annotation: @tool stands before \"class_name\", \"extends\" and the members of the class.\n" },
			{ "@abstract\n@tool\nfunc f(): pass\n", "Annotation:abstract Annotation:tool FuncDecl:f(Params=List Body=Block(PassStmt))" },
			{ "@tool\n@abstract\nfunc f()\n", "Annotation:tool FuncDecl:f(Annotations=List(Annotation:abstract) Params=List)" },
			{ "@tool @icon(\"a.svg\") @static_unload\n@parent(A[int].B)\n@owner(Node)\n@onready\nvar x := 1\n", "Annotation:tool Annotation:icon{PARENS}(\"a.svg\") Annotation:static_unload Annotation:parent{PARENS}(TypeOperand(A[int].B)) Annotation:owner{PARENS}(TypeOperand(Node)) VarDecl:x{INFERRED}(Annotations=List(Annotation:onready) Initializer=1)" },
	});
}

TEST_CASE("any member takes annotations, and directives stand alone") {
	check_members({
			{ "@reflect signal s\n", "SignalDecl:s(Annotations=List(Annotation:reflect))" },
			{ "@reflect @export var a := 1\n", "VarDecl:a{INFERRED}(Annotations=List(Annotation:reflect Annotation:export) Initializer=1)" },
			{ "@reflect func f(): pass\n", "FuncDecl:f(Annotations=List(Annotation:reflect) Params=List Body=Block(PassStmt))" },
			{ "@warning_ignore(\"x\") const A := 1\n@warning_ignore(\"x\",)\nstruct S:\n\tpass\n", "ConstDecl:A{INFERRED}(Annotations=List(Annotation:warning_ignore{PARENS}(\"x\")) Initializer=1) StructDecl:S(Annotations=List(Annotation:warning_ignore{PARENS}(\"x\")) Body=Block(PassStmt))" },
			{ "var a := 1\n@export_group(\"x\", \"y\")\n@warning_ignore_start(\"x\")\nvar b := 1\n", "VarDecl:a{INFERRED}(Initializer=1) Annotation:export_group{PARENS}(\"x\" \"y\") Annotation:warning_ignore_start{PARENS}(\"x\") VarDecl:b{INFERRED}(Initializer=1)" },
			{ "@export_group\nvar b := 1\n", "1:14: expected: Expected \"(\", found the end of the line.\n" },
			{ "func f():\n\t@warning_ignore_start\n\tpass\n", "2:23: expected: Expected \"(\", found the end of the line.\n" },
			{ "func f():\n\t@warning_ignore(\"x\") pass\n\t@warning_ignore_restore(\"x\")\n", "FuncDecl:f(Params=List Body=Block(Annotation:warning_ignore{PARENS}(\"x\") PassStmt Annotation:warning_ignore_restore{PARENS}(\"x\")))" },
			{ "func f():\n\tpass\n\t@warning_ignore(\"x\")\n", "3:22: expected: @warning_ignore is for the statement after it, and none follows.\n" },
			{ "var a := 1\n@onready @export_group(\"x\") var b := 1\n", "2:29: expected: Expected the end of the line, found \"var\".\n" },
			{ "var a := 1\n@export\n", "2:8: expected: @export is for the declaration after it, and none follows.\n" },
			{ "var a := 1\n@export\n@export_group(\"x\")\n\"doc\"\npass\n@reflect var b\n", "VarDecl:a{INFERRED}(Initializer=1) VarDecl:b(Annotations=List(Annotation:export Annotation:export_group{PARENS}(\"x\") CommentString PassStmt Annotation:reflect))" },
			{ "var a := 1\n@export\n\"doc\"\nvar b\n", "3:1: expected: Expected a declaration, found \"doc\".\n" },
			{ "var a := 1\n@abstract\n@nothing\nfunc f()\n", "3:2: undeclared: There is no annotation @nothing.\n" },
			{ "class X:\n\tvar a\n\t@export\n\t@export_group(\"x\")\nvar b\n", "4:20: expected: @export is for the declaration after it, and none follows.\n" },
	});
}

TEST_CASE("functions") {
	check_members({
			{ "func first[T: Node, U](items: Array[T], n := 1, ...rest: Array[U]) -> T?: return\n", "FuncDecl:first(TypeParams=List(TypeParam:T(Node) TypeParam:U) Params=List(Param:items(Type=Array[T]) Param:n{INFERRED}(Default=1) Param:rest{REST}(Type=Array[U])) Return=T? Body=Block(ReturnStmt))" },
			{ "@abstract\nclass X:\n\t@abstract func f[T](a: T, b: int = ...) -> T\n", "ClassDecl:X(Annotations=List(Annotation:abstract) Body=Block(FuncDecl:f(Annotations=List(Annotation:abstract) TypeParams=List(TypeParam:T) Params=List(Param:a(Type=T) Param:b{ELIDED}(Type=int)) Return=T)))" },
			{ "func f(a = 1, b): pass\n", "1:15: param_order: A parameter before this one can be left out, so this one needs a default value too.\n" },
			{ "func f(...a, b): pass\n", "1:14: param_order: The parameter with \"...\" takes all further arguments, so it has to be the last.\n" },
			{ "func f(...a = []): pass\n", "1:13: misplaced: The parameter with \"...\" takes all further arguments, so it has no default value.\n" },
			{ "func f(a: int = ...): pass\n", "1:17: misplaced: \"= ...\" is for functions without a body. Write the default value here.\n" },
			{ "@abstract func f(a: int = 1)\n", "1:27: misplaced: A function without a body does not say the default value. Write \"= ...\" instead.\n" },
			{ "@abstract func f(a := ...)\n", "1:23: misplaced: Write the type of the parameter, as in \"x: int = ...\".\n" },
			{ "func f()\n", "1:9: expected: Expected \":\", found the end of the line.\n" },
	});
}

// 01 §1.4.1 item 2.
TEST_CASE("a function's body has more in it than directives") {
	check_members({
			{ "func f():\n\t\"What f does.\"\n\tpass\n", "FuncDecl:f(Params=List Body=Block(ExprStmt(\"What f does.\") PassStmt))" },
			{ "func f():\n\t\"What f does.\"\n", "FuncDecl:f(Params=List Body=Block(ExprStmt(\"What f does.\")))" },
			{ "func f(): \"What f does.\"\n", "FuncDecl:f(Params=List Body=Block(ExprStmt(\"What f does.\")))" },
			{ "struct S:\n\tfunc f():\n\t\t@warning_ignore_start(\"x\")\n", "3:3: expected: A function needs a statement. Write \"pass\" if it does nothing.\n" },
	});
}

TEST_CASE("type parameters stand after the names of types and functions") {
	check_members({
			{ "enum E[T] { A(value: T, next: E[T]?), B, }\n", "EnumDecl:E(TypeParams=List(TypeParam:T) Values=List(EnumValue:A(Payload=List(Field:value(T) Field:next(E[T]?))) EnumValue:B))" },
			{ "struct S[T]:\n\tpass\n", "StructDecl:S(TypeParams=List(TypeParam:T) Body=Block(PassStmt))" },
			{ "interface I[T: A] extends J[T], K:\n\tpass\n", "InterfaceDecl:I(TypeParams=List(TypeParam:T(A)) Extends=List(J[T] K) Body=Block(PassStmt))" },
			{ "func f[]():\n\tpass\n", "1:8: expected: Expected a type parameter name, found \"]\".\n" },
			{ "func f[T: ]():\n\tpass\n", "1:11: expected: Expected a type name, found \"]\".\n" },
			{ "func f[T: int?]():\n\tpass\n", "1:14: expected: Expected \"]\", found \"?\".\n" },
			{ "func f[T: A & (B)]():\n\tpass\n", "1:15: expected: Expected a type name, found \"(\".\n" },
			{ "func f[None]():\n\tpass\n", "1:8: misplaced: \"None\" is the empty value, like null, so it cannot be a name.\n" },
			{ "signal s[T](a: T)\n", "1:9: expected: Expected the end of the line, found \"[\".\n" },
			{ "const C[T] := 1\n", "1:8: expected: Expected \"=\", found \"[\".\n" },
			{ "enum [T] { A }\n", "1:6: expected: Expected \"{\", found \"[\".\n" },
			{ "var f = func[T](a: T): pass\n", "1:13: expected: Expected \"(\", found \"[\".\n" },
	});
}

TEST_CASE("the members of structs and interfaces") {
	check_members({
			{ "struct S:\n\t@warning_ignore_start(\"x\")\n\t\"What S is.\"\n\t@warning_ignore(\"x\")\n\tvar a: int = 1\n\t@warning_ignore(\"x\") static async func f[T](a: T): pass\n\tpass\n\t@warning_ignore_restore(\"x\")\n",
					"StructDecl:S(Body=Block(Annotation:warning_ignore_start{PARENS}(\"x\") CommentString VarDecl:a(Annotations=List(Annotation:warning_ignore{PARENS}(\"x\")) Type=int Initializer=1) FuncDecl:f{STATIC ASYNC}(Annotations=List(Annotation:warning_ignore{PARENS}(\"x\")) TypeParams=List(TypeParam:T) Params=List(Param:a(Type=T)) Body=Block(PassStmt)) PassStmt Annotation:warning_ignore_restore{PARENS}(\"x\")))" },
			{ "interface I:\n\t@warning_ignore_start(\"x\")\n\t@readonly @warning_ignore(\"x\")\n\tvar a: int\n\t@warning_ignore(\"x\") signal s(a: int)\n\t@warning_ignore(\"x\")\n\tasync func f[T](a: T, b: int = ..., ...c: Array) -> T\n\tpass\n",
					"InterfaceDecl:I(Body=Block(Annotation:warning_ignore_start{PARENS}(\"x\") VarDecl:a(Annotations=List(Annotation:readonly Annotation:warning_ignore{PARENS}(\"x\")) Type=int) SignalDecl:s(Annotations=List(Annotation:warning_ignore{PARENS}(\"x\")) Params=List(Field:a(int))) FuncDecl:f{ASYNC}(Annotations=List(Annotation:warning_ignore{PARENS}(\"x\")) TypeParams=List(TypeParam:T) Params=List(Param:a(Type=T) Param:b{ELIDED}(Type=int) Param:c{REST}(Type=Array)) Return=T) PassStmt))" },
			{ "struct S:\n\t@export_group(\"x\")\n\tvar a: int\n", "2:3: misplaced: @export_group can only stand in a class.\n" },
			{ "interface I:\n\t@export_group(\"x\")\n\tvar a: int\n", "2:3: misplaced: @export_group can only stand in a class.\n" },
			{ "interface I:\n\t\"What I is.\"\n", "2:2: expected: Expected \"var\", \"signal\" or \"func\", found \"What I is.\".\n" },
			{ "interface I:\n\tfunc f(a: int = 1)\n", "2:18: misplaced: A function without a body does not say the default value. Write \"= ...\" instead.\n" },
	});
}

TEST_CASE("types") {
	check_members({
			{ "var x: Cache[int, String,].in[func()].Entry??\n", "VarDecl:x(Type=Cache[int, String].in[FuncType(Params=List)].Entry?\?)" },
			{ "var x: (func(int, String = ..., ...Array[int]) -> async func() -> int?)?\n", "VarDecl:x(Type=(FuncType(Params=List(FuncTypeParam(int) FuncTypeParam{ELIDED}(String) FuncTypeParam{REST}(Array[int])) Return=FuncType{ASYNC}(Params=List Return=int?)))?)" },
			{ "var x: func(...Array, int)\n", "1:23: param_order: The parameter with \"...\" takes all further arguments, so it has to be the last.\n" },
			{ "var x: func(...Array = ...)\n", "1:22: misplaced: The parameter with \"...\" takes all further arguments, so it has no default value.\n" },
			{ "var x: A[]\n", "1:10: expected: Expected a type name, found \"]\".\n" },
			{ "var x: (A,)\n", "1:10: expected: Expected \")\", found \",\".\n" },
	});
}

// 01 §1.4.2: what only the grammar of types produces is a type; what can be
// read either way stays an expression.
TEST_CASE("types and type arguments in expressions") {
	check_values({
			{ "(func(int) -> String)?.try_from(v)", "PostfixChain(TypeOperand((FuncType(Params=List(FuncTypeParam(int)) Return=String))?) .try_from CallLink(v))" },
			{ "(async func()).try_from(v)", "PostfixChain(TypeOperand((FuncType{ASYNC}(Params=List))) .try_from CallLink(v))" },
			{ "(func() -> async?)?.try_from(v)", "PostfixChain(TypeOperand((FuncType(Params=List Return=async?))?) .try_from CallLink(v))" },
			{ "first[(func())](fs)", "PostfixChain(first SubscriptLink(TypeOperand((FuncType(Params=List)))) CallLink(fs))" },
			{ "(func(a: int) -> int: return a)", "Paren(Lambda:-(Params=List(Param:a(Type=int)) Return=int Body=Block(ReturnStmt(a))))" },
			{ "first[func(int) -> bool](fs)", "PostfixChain(first TypeArgsLink(FuncType(Params=List(FuncTypeParam(int)) Return=bool)) CallLink(fs))" },
			{ "first[async func(...int)](fs)", "PostfixChain(first TypeArgsLink(FuncType{ASYNC}(Params=List(FuncTypeParam{REST}(int)))) CallLink(fs))" },
			{ "a[func(): return 1]", "PostfixChain(a SubscriptLink(Lambda:-(Params=List Body=Block(ReturnStmt(1)))))" },
			{ "first[(func() -> int)?](fs)", "PostfixChain(first SubscriptLink(TypeOperand((FuncType(Params=List Return=int))?)) CallLink(fs))" },
			{ "first[int]([])", "PostfixChain(first SubscriptLink(int) CallLink(ArrayLiteral))" },
			{ "Stack[int].new()", "PostfixChain(Stack SubscriptLink(int) .new CallLink)" },
			{ "super.m[int](x)", "PostfixChain(super .m SubscriptLink(int) CallLink(x))" },
			{ "recv.m[int, A[B]?](x)", "PostfixChain(recv .m TypeArgsLink(int A[B]?) CallLink(x))" },
			{ "first[int,](x)", "PostfixChain(first TypeArgsLink(int) CallLink(x))" },
			{ "Dictionary[String, int??].try_from(v)", "PostfixChain(Dictionary TypeArgsLink(String int?\?) .try_from CallLink(v))" },
			{ "int??.try_from(v)", "PostfixChain(int TryLink TryLink .try_from CallLink(v))" },
			{ "a[1, 2]", "2:3: expected: Expected a type name, found \"1\".\n" },
			{ "f()[1, 2]", "2:6: expected: Expected \"]\", found \",\".\n" },
			// Only what may be type arguments comes before a call.
			{ "a[0][1](x)", "2:8: expected: A function value is called with \".call(...)\".\n" },
			{ "f()[0](x)", "2:7: expected: A function value is called with \".call(...)\".\n" },
			{ "func(int) -> int", "2:17: expected: Expected \":\", found the end of the line.\n" },
			{ "(func())", "2:1: misplaced: A function type is not a value. It can stand before \".try_from\" or among type arguments.\n" },
			{ "[(func())?]", "2:2: misplaced: A function type is not a value. It can stand before \".try_from\" or among type arguments.\n" },
			{ "(func()).other()", "2:1: misplaced: A function type is not a value. It can stand before \".try_from\" or among type arguments.\n" },
			{ "f()[(func())]", "2:5: misplaced: A function type is not a value. It can stand before \".try_from\" or among type arguments.\n" },
	});
}

TEST_CASE("arguments and dictionaries") {
	check_values({
			{ "f(1, a = 2,)", "PostfixChain(f CallLink(1 NamedArg:a(2)))" },
			{ "f(a = 1, 2)", "2:10: param_order: An argument without a name comes before those with one.\n" },
			{ "f(a = 1, , b = 2)", "2:10: expected: Expected an expression, found \",\".\n" },
			{ "{a = 1, \"b c\" = 2,}", "DictLiteral(NamedEntry:\"a\"(1) NamedEntry:\"b c\"(2))" },
			{ "{a: 1, \"b\": 2,}", "DictLiteral(DictEntry(Key=a Value=1) DictEntry(Key=\"b\" Value=2))" },
			{ "{a = 1, b: 2}", "2:10: dict_style: A dictionary is written with \":\" or \"=\" after every key, not both.\n" },
			{ "{&\"a\" = 1}", "2:2: expected: Before \"=\" stands a name or a string, as in \"{ key = value }\". Write \":\" after any other key.\n" },
			{ "(1,)", "2:3: expected: Expected \")\", found \",\".\n" },
	});
}

// 01 §1.5: the last rows of the table.
TEST_CASE("a cast is the left operand of what follows its type") {
	check_values({
			{ "a as T is U", "TypeTest(Operand=Cast(Operand=a Type=T) Type=U)" },
			{ "a + b as T? is not U", "TypeTest{NEGATED}(Operand=Cast(Operand=BinaryChain(a + b) Type=T?) Type=U)" },
			{ "a as T is U == b", "BinaryChain(TypeTest(Operand=Cast(Operand=a Type=T) Type=U) == b)" },
			{ "a as T is U as V", "Cast(Operand=TypeTest(Operand=Cast(Operand=a Type=T) Type=U) Type=V)" },
			{ "a as T ** 2 is U", "BinaryChain(Cast(Operand=a Type=T) ** TypeTest(Operand=2 Type=U))" },
			{ "a as T if b is U else c", "TernaryChain(Cast(Operand=a Type=T) TypeTest(Operand=b Type=U) c)" },
			{ "not a as T is U", "TypeTest(Operand=Cast(Operand=Unary:not(a) Type=T) Type=U)" },
	});
}

TEST_CASE("variables, their accessors, and enums over lines") {
	check_members({
			{ "var a: = 1\nconst B : = 1\nfunc f(c : = 1): pass\n", "VarDecl:a{INFERRED}(Initializer=1) ConstDecl:B{INFERRED}(Initializer=1) FuncDecl:f(Params=List(Param:c{INFERRED}(Default=1)) Body=Block(PassStmt))" },
			{ "var a: int = 1: set = f, get = g\n", "VarDecl:a(Type=int Initializer=1 Accessors=AccessorList(NamedAccessor:f{SETTER} NamedAccessor:g))" },
			{ "var a: int:\n\tset = f,\n\tget = g\n", "VarDecl:a(Type=int Accessors=AccessorList(NamedAccessor:f{SETTER} NamedAccessor:g))" },
			{ "var a: int:\n\tget = g\n\tset = f\n", "VarDecl:a(Type=int Accessors=AccessorList(NamedAccessor:g NamedAccessor:f{SETTER}))" },
			{ "var a: int:\n\tget = g, set = f,\n", "VarDecl:a(Type=int Accessors=AccessorList(NamedAccessor:g NamedAccessor:f{SETTER}))" },
			{ "var a: int:\n\tset = f,\n\tget:\n\t\treturn 1\n", "VarDecl:a(Type=int Accessors=AccessorList(NamedAccessor:f{SETTER} GetterDecl(Block(ReturnStmt(1)))))" },
			{ "var a:\n\tget(): return 1\n\tset(v): pass\n", "VarDecl:a(Accessors=AccessorList(GetterDecl(Block(ReturnStmt(1))) SetterDecl(Params=List(Param:v) Body=Block(PassStmt))))" },
			{ "enum E\n{ A, B = 2 }\nenum\n\n# note\n{ C }\n", "EnumDecl:E(Values=List(EnumValue:A EnumValue:B(Value=2))) EnumDecl:-(Values=List(EnumValue:C))" },
			{ "enum E {}\nenum { }\n", "EnumDecl:E(Values=List) EnumDecl:-(Values=List)" },
			{ "func f\n(a): pass\ninterface I:\n\tfunc g[T]\n\t()\n", "FuncDecl:f(Params=List(Param:a) Body=Block(PassStmt)) InterfaceDecl:I(Body=Block(FuncDecl:g(TypeParams=List(TypeParam:T) Params=List)))" },
			{ "var a = func\n(): pass\n", "1:13: expected: Expected \"(\", found the end of the line.\n2:1: expected: Expected a declaration, found \"(\".\n" },
			{ "enum E\nvar a := 1\n", "1:7: expected: Expected \"{\", found the end of the line.\n" },
	});
}

// 02 §2.1.4: what of an enum the parser finds.
TEST_CASE("the values of an enum have numbers or payloads, and payloads need its name") {
	const std::string mixed = " misplaced: In one enum, either all values have numbers or some carry data, as in \"Fire(heat: int)\", but not both.\n";
	check_members({
			{ "enum E { A, B, C(x: int) }\n", "EnumDecl:E(Values=List(EnumValue:A EnumValue:B EnumValue:C(Payload=List(Field:x(int)))))" },
			{ "enum E { A = 1, B(x: int) }\n", "1:18:" + mixed },
			{ "enum E { A(x: int), B = 1 }\n", "1:23:" + mixed },
			{ "enum E { A(x: int) = 1 }\n", "1:20: misplaced: An enum value has a number or carries data, not both.\n" },
			{ "enum { A, B(x: int) }\n", "1:12: misplaced: Only the values of an enum with a name can carry data.\n" },
	});
}

// 01 §1.4.1 item 2, 02 §2.4 item 2. What is a declaration elsewhere is out of
// place, all else is no member.
TEST_CASE("what cannot stand in a struct or an interface") {
	check_members({
			{ "struct S:\n\tconst A := 1\n", "2:2: misplaced: Expected \"var\" or \"func\", found \"const\".\n" },
			{ "struct S:\n\tstatic var a := 1\n", "2:2: misplaced: A struct cannot have static variables.\n" },
			{ "struct S:\n\tstruct T:\n\t\tvar a: int\n", "2:2: misplaced: Expected \"var\" or \"func\", found \"struct\".\n" },
			{ "struct S:\n\tpub var a: int\n", "2:2: misplaced: The fields and functions of a struct are always public. Leave out \"pub\".\n" },
			{ "struct S:\n\ta = 1\n", "2:2: expected: Expected \"var\" or \"func\", found \"a\".\n" },
			{ "interface I:\n\tconst A := 1\n", "2:2: misplaced: Expected \"var\", \"signal\" or \"func\", found \"const\".\n" },
			{ "interface I:\n\tstatic func f()\n", "2:2: misplaced: Expected \"var\", \"signal\" or \"func\", found \"static\".\n" },
			{ "interface I:\n\tpub func f()\n", "2:2: misplaced: Everything in an interface is public. Leave out \"pub\".\n" },
			{ "interface I:\n\tvar a: int = 1\n", "2:13: misplaced: A property in an interface has no value. The class that implements it gives one.\n" },
			{ "interface I:\n\tvar a: int: get = b\n", "2:12: misplaced: A property in an interface has no \"get\" or \"set\". Only @readonly can stand before it.\n" },
			{ "interface I:\n\treturn\n", "2:2: expected: Expected \"var\", \"signal\" or \"func\", found \"return\".\n" },
	});
}

TEST_CASE("signals") {
	check_members({
			{ "signal s\nsignal s()\nsignal s(a: int, b: A[T],)\n", "SignalDecl:s SignalDecl:s(Params=List) SignalDecl:s(Params=List(Field:a(int) Field:b(A[T])))" },
			{ "signal s(a)\n", "1:11: expected: A signal's parameter needs a type, as in \"a: int\".\n" },
			{ "signal s(a, b: int)\n", "1:11: expected: A signal's parameter needs a type, as in \"a: int\".\n" },
			{ "signal s(a: int = 1)\n", "1:17: misplaced: A signal's parameter cannot have a default value.\n" },
			{ "signal s(a := 1)\n", "1:13: misplaced: A signal's parameter cannot have a default value.\n" },
			{ "signal s(...a: Array)\n", "1:10: misplaced: A signal cannot have a parameter with \"...\".\n" },
	});
}

// 01 §1.6.
TEST_CASE("patterns") {
	const Cases cases = {
		{ "[1, _, ..]", "ArrayPattern(ValuePattern(1) WildcardPattern RestPattern)" },
		{ "{\"a\": var a, \"b\", ..}", "DictPattern(DictPatternEntry(Key=\"a\" Value=BindPattern:a) DictPatternEntry(Key=\"b\") RestPattern)" },
		{ "Cache[int, String].Hit(1, damage = var d, ..,)", "ConstructorPattern(Type=Cache[int, String].Hit Parts=List(ValuePattern(1) FieldPattern:damage(BindPattern:d) RestPattern))" },
		{ "Some(None), (Some(1)), A.B", "ConstructorPattern(Type=Some Parts=List(ValuePattern(None))) ValuePattern(Paren(PostfixChain(Some CallLink(1)))) ValuePattern(PostfixChain(A .B))" },
		{ "[.., 1]", "3:4: rest_place: \"..\" has to be the last item of the pattern.\n" },
		{ "Hit(.., ..)", "3:7: rest_place: \"..\" has to be the last item of the pattern.\n" },
		{ "[1, . .]", "3:7: expected: Expected an expression, found \".\".\n" },
	};
	check(cases, "func f():\n\tmatch v:\n\t\t", ": pass\n", "File(FuncDecl:f(Params=List Body=Block(MatchStmt(Subject=v Branches=List(MatchBranch(Patterns=List(", ") Body=Block(PassStmt)))))))");
}
// 01 §1.4.2.
TEST_CASE("what may be called, and super") {
	const std::string uncallable = " expected: A function value is called with \".call(...)\".\n";
	check_values({
			{ "(f)(x)", "PostfixChain(Paren(f) CallLink(x))" },
			{ "f()()", "2:4:" + uncallable },
			{ "f?()", "2:3:" + uncallable },
			{ "super.m(1)", "PostfixChain(super .m CallLink(1))" },
			{ "super.m[int](1)", "PostfixChain(super .m SubscriptLink(int) CallLink(1))" },
			{ "super", "2:1: super_value: \"super\" can only be called, as in \"super()\" or \"super.step()\".\n" },
			{ "super.m", "2:1: super_value: \"super\" can only be called, as in \"super()\" or \"super.step()\".\n" },
			{ "super.m.n()", "2:1: super_value: \"super\" can only be called, as in \"super()\" or \"super.step()\".\n" },
			{ "super.m[int].n()", "2:1: super_value: \"super\" can only be called, as in \"super()\" or \"super.step()\".\n" },
			{ "super.m + 1", "2:1: super_value: \"super\" can only be called, as in \"super()\" or \"super.step()\".\n" },
	});
	// 02 §2.6.3 item 3: without a name it is that of the method around.
	const std::string nameless = " misplaced: \"super()\" calls the method above with the name of the one around it, and there is none here. Write the name, as in \"super.step()\".\n";
	check_members({
			{ "func f(a = super()): super[int](x)\n", "FuncDecl:f(Params=List(Param:a(Default=PostfixChain(super CallLink))) Body=Block(ExprStmt(PostfixChain(super SubscriptLink(int) CallLink(x)))))" },
			{ "func f():\n\tg(func(): super())\n", "FuncDecl:f(Params=List Body=Block(ExprStmt(PostfixChain(g CallLink(Lambda:-(Params=List Body=Block(ExprStmt(PostfixChain(super CallLink)))))))))" },
			{ "var a:\n\tget: return super()\n", "VarDecl:a(Accessors=AccessorList(GetterDecl(Block(ReturnStmt(PostfixChain(super CallLink))))))" },
			{ "func f(): pass\nvar a = super(1)\n", "2:9:" + nameless },
			{ "var a = func(): super()\n", "1:17:" + nameless },
	});
}

// 01 §1.4.2: a lambda is no statement, with parentheses or without.
TEST_CASE("nothing calls a function that stands alone") {
	const std::string alone = " misplaced: Nothing calls a function that stands alone. Give it to a variable, as in \"var f = func(): ...\".\n";
	check_members({
			{ "func f():\n\tfunc(): pass\n", "2:2:" + alone },
			{ "func f():\n\tasync func g():\n\t\tpass\n\tg()\n", "2:2:" + alone },
			{ "func f():\n\t((func(): pass))\n", "2:2:" + alone },
			{ "var x = func(): func(): pass\n", "1:17:" + alone },
			{ "func f():\n\t(func(): pass).call()\n", "FuncDecl:f(Params=List Body=Block(ExprStmt(PostfixChain(Paren(Lambda:-(Params=List Body=Block(PassStmt))) .call CallLink))))" },
	});
}

// 01 §1.5.
TEST_CASE("a power of a power has parentheses") {
	const std::string twice = " expected: \"**\" after \"**\" needs parentheses, as in \"(a ** b) ** c\" or \"a ** (b ** c)\".\n";
	check_values({
			{ "2 ** 3 ** 2", "2:8:" + twice },
			{ "a ** b is T ** c ** d", "2:13:" + twice },
			{ "-x ** 3 ** 2", "2:9:" + twice },
			{ "2.0 ** -x ** 2", "BinaryChain(2.000000 ** Unary:-(BinaryChain(x ** 2)))" },
			{ "(a ** b) ** (c ** d)", "BinaryChain(Paren(BinaryChain(a ** b)) ** Paren(BinaryChain(c ** d)))" },
	});
}

// 01 §1.3.1: a keyword is a word.
TEST_CASE("&& and || are operators and no names") {
	check_values({
			{ "a && b || c", "BinaryChain(BinaryChain(a and b) or c)" },
			{ "a.and(b.or)", "PostfixChain(a .and CallLink(PostfixChain(b .or)))" },
			{ "a.&&", "2:3: expected: Expected a member name, found \"&&\".\n" },
			{ "$&&", "2:2: expected: Expected a node path after \"$\", found \"&&\".\n" },
	});
	check_members({
			{ "var x: A.||\n", "1:10: expected: Expected a type name, found \"||\".\n" },
	});
}

// 01 §1.4.2: a type in more parentheses than it needs is still one.
TEST_CASE("await waits for the call of a type in parentheses") {
	check_values({
			{ "await (func())?.try_from(v)", "Await(PostfixChain(TypeOperand((FuncType(Params=List))?) .try_from CallLink(v)))" },
			{ "await ((func()))?.try_from(v)", "Await(PostfixChain(TypeOperand(((FuncType(Params=List)))?) .try_from CallLink(v)))" },
			{ "((func() -> int)?).try_from(v)", "PostfixChain(TypeOperand(((FuncType(Params=List Return=int))?)) .try_from CallLink(v))" },
			{ "((func()).try_from(v))", "Paren(PostfixChain(TypeOperand((FuncType(Params=List))) .try_from CallLink(v)))" },
	});
}

// 01 §1.3.1, §1.6 items 3 and 4.
TEST_CASE("match as a pattern, and a value that begins like a constructor") {
	const auto branches = [](const std::string &p_line) { return "func f():\n\tmatch v:\n\t\t" + p_line + ": pass\n"; };
	const auto tree = [](const std::string &p_branch) { return "FuncDecl:f(Params=List Body=Block(MatchStmt(Subject=v Branches=List(MatchBranch(" + p_branch + " Body=Block(PassStmt))))))"; };
	check_members({
			{ branches("match when y"), tree("Patterns=List(ValuePattern(match)) Guard=y") },
			{ branches("match when +y"), tree("Patterns=List(ValuePattern(match)) Guard=Unary:+(y)") },
			{ branches("match"), tree("Patterns=List(ValuePattern(match))") },
			{ branches("Vector2(1, 2).x"), tree("Patterns=List(ValuePattern(PostfixChain(Vector2 CallLink(1 2) .x)))") },
			{ branches("Vector2(1, 2) when y"), tree("Patterns=List(ConstructorPattern(Type=Vector2 Parts=List(ValuePattern(1) ValuePattern(2)))) Guard=y") },
			{ branches("A.B(var a, ..), C()"), tree("Patterns=List(ConstructorPattern(Type=A.B Parts=List(BindPattern:a RestPattern)) ConstructorPattern(Type=C Parts=List))") },
	});
}

// 01 §1.4.1 and its item 1, §1.4.2.
TEST_CASE("the arguments of annotations, and annotations before directives") {
	const std::string in_line = " misplaced: @warning_ignore cannot stand in the line of the \":\" before it. Write it above that line.\n";
	check_members({
			{ "@export(func()) var x\n", "1:15: expected: Expected \":\", found \")\".\n" },
			{ "@parent(func())\n", "Annotation:parent{PARENS}(TypeOperand(FuncType(Params=List)))" },
			{ "@tool()\nvar x\n", "Annotation:tool{PARENS} VarDecl:x" },
			{ "@owner(T,) @tool @parent(T,)\n@icon(\"a\",)\nvar x\n", "Annotation:owner{PARENS}(TypeOperand(T)) Annotation:tool Annotation:parent{PARENS}(TypeOperand(T)) Annotation:icon{PARENS}(\"a\") VarDecl:x" },
			{ "@icon(1)\n", "1:7: annotation: @icon takes the path of an image, as in \"@icon(\"res://icon.svg\")\".\n" },
			{ "@icon(\"a\", \"b\")\n", "1:7: annotation: @icon takes the path of an image, as in \"@icon(\"res://icon.svg\")\".\n" },
			{ "@owner\n", "1:7: expected: Expected \"(\", found the end of the line.\n" },
			{ "@warning_ignore(\"x\") @warning_ignore_start(\"y\")\nvar z\n", "VarDecl:z(Annotations=List(Annotation:warning_ignore{PARENS}(\"x\") Annotation:warning_ignore_start{PARENS}(\"y\")))" },
			{ "var a\n@export @warning_ignore_start(\"y\")\nvar z\n", "VarDecl:a VarDecl:z(Annotations=List(Annotation:export Annotation:warning_ignore_start{PARENS}(\"y\")))" },
			{ "@warning_ignore(\"x\") @abstract @abstract func f()\n", "FuncDecl:f(Annotations=List(Annotation:warning_ignore{PARENS}(\"x\") Annotation:abstract Annotation:abstract) Params=List)" },
			{ "@export\nclass_name C\nvar x\n", "1:2: misplaced: @export is for a declaration, and what follows is the header of the class.\n" },
			{ "@warning_ignore(\"x\")\nclass_name D\nextends C\n", "Annotation:warning_ignore{PARENS}(\"x\") ClassNameClause:D ExtendsClause(C)" },
			{ "@warning_ignore(\"x\") @tool\n\"doc\"\nextends C\n", "Annotation:warning_ignore{PARENS}(\"x\") Annotation:tool CommentString ExtendsClause(C)" },
			{ "class_name D\n@warning_ignore(\"x\")\nextends C\n", "2:2: misplaced: @warning_ignore is for a declaration, and what follows is the header of the class.\n" },
			{ "@warning_ignore(\"x\")\n", "Annotation:warning_ignore{PARENS}(\"x\")" },
			{ "var x\n@warning_ignore(\"x\")\nextends C\n", "3:1: misplaced: \"extends\" comes before the variables and functions of the class.\n" },
			{ "@warning_ignore(\"x\")\n@export_group(\"g\")\nvar x\n", "VarDecl:x(Annotations=List(Annotation:warning_ignore{PARENS}(\"x\") Annotation:export_group{PARENS}(\"g\")))" },
			{ "@warning_ignore(\"x\")\n@warning_ignore_restore(\"y\")\n", "Annotation:warning_ignore{PARENS}(\"x\") Annotation:warning_ignore_restore{PARENS}(\"y\")" },
			{ "var a\n@warning_ignore(\"x\")\n@warning_ignore_restore(\"y\")\n", "3:29: expected: @warning_ignore is for the declaration after it, and none follows.\n" },
			{ "func f():\n\tpass\n\t@warning_ignore(\"x\")\n\t@warning_ignore_restore(\"y\")\n", "4:30: expected: @warning_ignore is for the statement after it, and none follows.\n" },
			{ "func f(): @warning_ignore(\"x\")\n", "1:12:" + in_line },
			{ "func f(): pass; @warning_ignore(\"x\") pass\n", "1:18:" + in_line },
			{ "var f = func(): @warning_ignore(\"x\") pass\n", "1:18:" + in_line },
			{ "@warning_ignore\nvar x\n", "1:16: expected: Expected \"(\", found the end of the line.\n" },
			{ "@warning_ignore()\nvar x\n", "1:17: expected: Expected the name of a warning, found \")\".\n" },
			{ "@warning_ignore_start()\nvar x\n", "1:23: expected: Expected the name of a warning, found \")\".\n" },
			{ "@export_group(\"a\"); var x\n", "1:19: expected: Expected the end of the line, found \";\".\n" },
			{ "func f():\n\t@warning_ignore_start(\"a\"); pass\n", "2:28: expected: Expected the end of the line, found \";\".\n" },
			{ "func f():\n\tpass; @warning_ignore_start(\"a\")\n\tpass\n", "2:9: misplaced: @warning_ignore_start needs a line of its own.\n" },
			{ "func f():\n\ta; if b:\n\t\t@warning_ignore_start(\"x\")\n\t\tpass\n", "FuncDecl:f(Params=List Body=Block(ExprStmt(a) IfStmt(IfBranch(Condition=b Body=Block(Annotation:warning_ignore_start{PARENS}(\"x\") PassStmt)))))" },
			{ "@abstract() func f()\n", "FuncDecl:f(Annotations=List(Annotation:abstract{PARENS}) Params=List)" },
			{ "@abstract()\nclass C:\n\tpass\n", "ClassDecl:C(Annotations=List(Annotation:abstract{PARENS}) Body=Block(PassStmt))" },
			{ "\"doc\"\n@warning_ignore_start(\"x\")\nclass_name C\n\"a\"\nextends D\n", "CommentString Annotation:warning_ignore_start{PARENS}(\"x\") ClassNameClause:C CommentString ExtendsClause(D)" },
			{ "func f():\n\tpass; @warning_ignore(\"x\") pass\n", "FuncDecl:f(Params=List Body=Block(PassStmt Annotation:warning_ignore{PARENS}(\"x\") PassStmt))" },
			{ "func f():\n\tmatch a:\n\t\tpass\n\t\t@warning_ignore(\"x\")\n\t\t1: pass\n\t\tpass\n", "FuncDecl:f(Params=List Body=Block(MatchStmt(Subject=a Branches=List(PassStmt Annotation:warning_ignore{PARENS}(\"x\") MatchBranch(Patterns=List(ValuePattern(1)) Body=Block(PassStmt)) PassStmt))))" },
			{ "func f():\n\tmatch a:\n\t\t@export\n\t\t1: pass\n", "3:4: misplaced: @export cannot stand before a branch of \"match\".\n" },
			{ "func f():\n\tmatch a:\n\t\t1: pass\n\t\t@warning_ignore(\"x\")\n", "4:23: expected: @warning_ignore is for the branch after it, and none follows.\n" },
			{ "func f():\n\tmatch a:\n\t\tpass: pass\n\t\t1: pass\n", "3:7: expected: Expected the end of the line, found \":\".\n" },
			{ "func f():\n\t@warning_ignore(\"x\") @warning_ignore_start(\"y\")\n\tpass\n", "FuncDecl:f(Params=List Body=Block(Annotation:warning_ignore{PARENS}(\"x\") Annotation:warning_ignore_start{PARENS}(\"y\") PassStmt))" },
	});
}

// 01 §1.4.1 items 2 and 3.
TEST_CASE("functions without a body, and what a body is") {
	check_members({
			{ "@abstract static func f()\n", "1:2: annotation: A static function cannot have @abstract.\n" },
			{ "@abstract func f(): pass\n", "1:2: annotation: A function with @abstract has no body.\n" },
			{ "interface I:\n\tfunc f(x = ...)\n", "2:13: misplaced: Write the type of the parameter, as in \"x: int = ...\".\n" },
			{ "func f():\n\t@warning_ignore_start(func(): pass)\n", "2:2: expected: A function needs a statement. Write \"pass\" if it does nothing.\n" },
			{ "func f(a :, b: int): pass\n", "FuncDecl:f(Params=List(Param:a Param:b(Type=int)) Body=Block(PassStmt))" },
			{ "struct S:\n\tvar a: int := 1\n", "2:13: expected: \":=\" works out the type. Leave out the type before it, or write \"=\".\n" },
	});
}

// 01 §1.1 item 4, §1.4.1 item 2.
TEST_CASE("get and set as types, and what ends the line of an accessor or a comment string") {
	check_members({
			{ "var x: get\nvar y: set[T]\n", "VarDecl:x(Type=get) VarDecl:y(Type=set[T])" },
			{ "var z: get = f, set = g\n", "VarDecl:z(Accessors=AccessorList(NamedAccessor:f NamedAccessor:g{SETTER}))" },
			{ "var x:\n\tget=f;\nvar y:\n\tget=f,\n\tset=g;\n", "VarDecl:x(Accessors=AccessorList(NamedAccessor:f)) VarDecl:y(Accessors=AccessorList(NamedAccessor:f NamedAccessor:g{SETTER}))" },
			{ "var x:\n\tget=f; set=g\n", "2:9: expected: Expected the end of the line, found \"set\".\n" },
			{ "var x; \"doc\"\n", "VarDecl:x CommentString" },
			{ "\"doc\"; var y\n", "1:6: expected: A string used as a comment has a line to itself.\n" },
			{ "\"doc\";\n", "1:6: expected: A string used as a comment has a line to itself.\n" },
	});
}

// 01 §1.1 item 1, §1.3.2.
TEST_CASE("the bytes a file may have, numbers before a dot, and surrogates") {
	check_members({
			{ "\xEF\xBB\xBFvar x=1\n", "VarDecl:x(Initializer=1)" },
			{ "var x=1 \xEF\xBB\xBF\n", "1:9: character: Unexpected character \"﻿\" (U+FEFF).\n" },
			{ "var\rx=1\n", "1:4: character: This line ends with a carriage return alone. Save the file with LF or CR LF at the ends of lines.\n" },
			{ "var x=\\\n\r#c\n1\n", "2:1: character: This line ends with a carriage return alone. Save the file with LF or CR LF at the ends of lines.\n" },
			{ "var x=1 # a\rb\r\n", "VarDecl:x(Initializer=1)" },
	});
	const std::string smile = "\"\xF0\x9F\x98\x80\"";
	check_values({
			{ "1e3.y", "PostfixChain(1000.000000 .y)" },
			{ "1 .y", "PostfixChain(1 .y)" },
			{ "1.5.y", "2:4: number: Cannot use a decimal point twice in a number.\n" },
			{ "0xFF.y", "2:5: number: Cannot use a decimal point in a hexadecimal number.\n" },
			{ "9223372036854775807 - -9223372036854775808", "BinaryChain(9223372036854775807 - Unary:-(2^63))" },
			{ "9223372036854775808", "2:1: number: The largest \"int\" is 9223372036854775807.\n" },
			{ "-0x8000000000000000", "Unary:-(2^63)" },
			{ "0x8000000000000000", "2:1: number: The largest \"int\" is 9223372036854775807.\n" },
			{ "0xFFFFFFFFFFFFFFFF", "2:1: number: The largest \"int\" is 9223372036854775807.\n" },
			{ "1 - 9223372036854775808", "2:5: number: The largest \"int\" is 9223372036854775807.\n" },
			{ "-(9223372036854775808)", "2:3: number: The largest \"int\" is 9223372036854775807.\n" },
			{ "-9223372036854775808 ** 2", "2:2: number: The largest \"int\" is 9223372036854775807.\n" },
			{ "-9223372036854775808 .abs()", "2:2: number: The largest \"int\" is 9223372036854775807.\n" },
			{ "~9223372036854775808", "2:2: number: The largest \"int\" is 9223372036854775807.\n" },
			{ "0b11.y", "2:5: number: Cannot use a decimal point in a binary number.\n" },
			{ "\"\\uD83D\\uDE00\" + \"\\uD83D\\U00DE00\" + \"\\U00D83D\\uDE00\" + \"\\U00D83D\\U00DE00\"", "BinaryChain(" + smile + " + " + smile + " + " + smile + " + " + smile + ")" },
	});
}
