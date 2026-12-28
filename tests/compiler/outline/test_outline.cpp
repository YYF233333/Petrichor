#include "base/support.h"
#include "compiler/base/stack.h"
#include "compiler/outline/outline.h"
#include "doctest.h"

#include <string>
#include <vector>

namespace petrichor::tests {

namespace outline = compiler::outline;

TEST_CASE("the editor reads the file header, reflected signals and qualified function names") {
	Tables tables;
	const auto file = parse_text(tables, R"(@tool
@icon("res://icon.svg")
@abstract
class_name Everything extends Node

signal quiet
@reflect signal hit(amount: int, by: Node)
@reflect signal reset
struct Shot:
	func total() -> int:
		return 1
interface Named:
	func greet() -> void
class Inner:
	@reflect signal nested
	class Child:
		func run() -> void:
			pass
func go() -> void:
	pass
)");
	REQUIRE_FALSE(file->has_errors());
	const auto header = outline::header(*file);
	CHECK(header.class_name == "Everything");
	CHECK(header.is_tool);
	CHECK(header.is_abstract);
	CHECK(header.icon_path == "res://icon.svg");
	CHECK(header.base.kind == outline::Base::Kind::Name);
	CHECK(header.base.text == "Node");
	REQUIRE(header.signals.size() == 2);
	CHECK(header.signals[0].name == "hit");
	CHECK(header.signals[0].params == std::vector<std::string>{ "amount", "by" });
	CHECK(header.signals[1].name == "reset");
	CHECK(header.signals[1].params.empty());

	std::vector<std::string> names;
	for (const auto &fn : outline::functions(*file, true)) {
		names.push_back(fn.name + ":" + std::to_string(fn.line));
	}
	CHECK(names == std::vector<std::string>{ "Shot.total:10", "Named.greet:13", "Inner.Child.run:17", "go:19" });
	const auto own = outline::functions(*file, false);
	REQUIRE(own.size() == 1);
	CHECK(own[0].name == "go");
	CHECK(own[0].line == 19);

	const auto path = outline::header(*parse_text(tables, "extends \"../base.pet\"\n")).base;
	CHECK(path.kind == outline::Base::Kind::Path);
	CHECK(path.text == "../base.pet");
	for (const char *source : { "extends Outer.Inner\n", "extends \"../base.pet\".Inner\n" }) {
		CHECK(outline::header(*parse_text(tables, source)).base.kind == outline::Base::Kind::Qualified);
	}
	const auto members = outline::header(*parse_text(tables, "@abstract\n\"doc\"\n@warning_ignore_start(\"x\")\nclass Shape: pass\n@reflect\n@export_group(\"g\")\nsignal hit\n"));
	CHECK_FALSE(members.is_abstract);
	REQUIRE(members.signals.size() == 1);
	CHECK(members.signals[0].name == "hit");
}

TEST_CASE("broken function bodies leave the class name, signals and function list available") {
	// The lines of f's body and of the inner g's.
	const auto source = [](const std::string &p_f, const std::string &p_g) {
		return "class_name Kept\nvar a := 1\nfunc f() -> void:\n" + p_f + "\n@reflect signal s\nenum E { X, Y }\nstruct S:\n\tvar field: int\nclass Inner:\n\tvar b := 2\n\tfunc g():\n" + p_g + "\n\tvar c := 3\nconst C = 3\n";
	};
	const auto deeper = [](std::string p_lines) {
		for (size_t at = 0; at < p_lines.size(); at++) {
			if (at == 0 || p_lines[at - 1] == '\n') {
				p_lines.insert(at, "\t");
			}
		}
		return p_lines;
	};
	Tables tables;
	const auto clean = parse_text(tables, source("\tpass", "\t\tpass"));
	REQUIRE_FALSE(clean->has_errors());
	const char *const errors[] = {
		"\tx = (1 +",
		"\tx = [1, 2",
		"\tx = {",
		"\tx = = 1",
		"\tif x y:\n\t\tpass",
		"\tvar = 3",
		"\tpass\n\t\t\tpass",
		"\treturn )",
		"\tfor in x:\n\t\tpass",
		"\tmatch x:\n\t\t1 2:\n\t\t\tpass",
		"\tx = func(:\n\t\tpass",
	};
	for (const char *error : errors) {
		for (const std::string &broken : { source(error, "\t\tpass"), source("\tpass", deeper(error)) }) {
			INFO(broken);
			const auto file = parse_text(tables, broken);
			CHECK(file->has_errors());
			const auto header = outline::header(*file);
			CHECK(header.class_name == "Kept");
			REQUIRE(header.signals.size() == 1);
			CHECK(header.signals[0].name == "s");
			const auto functions = outline::functions(*file, true);
			REQUIRE(functions.size() == 2);
			CHECK(functions[0].name == "f");
			CHECK(functions[1].name == "Inner.g");
		}
	}
}

TEST_CASE("the outline of a 100,000-operand chain and 10,000 elif branches is taken on a 512 KiB stack") {
	std::string source = "var m\nvar x = 1";
	for (int i = 1; i < 100000; i++) {
		source += " + 1";
	}
	source += "\nfunc f(a):\n\tif a:\n\t\tm = 0\n";
	for (int i = 0; i < 10000; i++) {
		source += "\telif a:\n\t\tm = 1\n";
	}
	source += "\telse:\n\t\tm += 2\n";
	Tables tables;
	const std::shared_ptr<const syntax::ParsedFile> file = parse_text(tables, source);
	std::vector<outline::Function> functions;
	REQUIRE(base::run_on_stack(base::TEST_STACK_BYTES, [&] {
		outline::header(*file);
		functions = outline::functions(*file, true);
	}));
	REQUIRE(functions.size() == 1);
	CHECK(functions[0].name == "f");
	CHECK(functions[0].line == 3);
}

} // namespace petrichor::tests
