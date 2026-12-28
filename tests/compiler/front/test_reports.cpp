#include "doctest.h"
#include "front/lean_library.h"

using namespace petrichor::tests;

TEST_CASE("script diagnostics point to the annotation, default, accessor and operator that failed") {
	if (!lean_front()) {
		return;
	}
	const std::string source = R"(extends Node
enum { LOW = 1, HIGH = 1 + "x" }
@export_range(0, "bad") var hp: int = 3
var twice: int:
	get:
		return hp not  in 3
	set(value):
		hp += "x"
func f(a: int, b: int = "bad") -> void:
	print(a + "x"); print(a + "x")
)";
	struct Place {
		uint32_t line;
		uint32_t column;
		const char *code;
		const char *excerpt;
	};
	const Place expected[] = {
		{ 2, 26, "no_operator", "+" },
		{ 3, 2, "annotation", "export_range" },
		{ 6, 13, "no_operator", "not" },
		{ 8, 6, "no_operator", "+=" },
		{ 9, 25, "mismatch", "\"bad\"" },
		{ 10, 10, "no_operator", "+" },
		{ 10, 26, "no_operator", "+" },
	};
	const auto found = check_project({ { "main.pet", source } });
	REQUIRE(found->scripts.size() == 1);
	const auto &reports = found->scripts[0].reports;
	REQUIRE(reports.size() == std::size(expected));
	for (size_t i = 0; i < reports.size(); i++) {
		CAPTURE(i);
		const auto &report = reports[i];
		REQUIRE(report.at);
		CHECK(report.at->line == expected[i].line);
		CHECK(report.at->column == expected[i].column);
		CHECK(report.code == expected[i].code);
		CHECK(report.excerpt == expected[i].excerpt);
	}
}

TEST_CASE("an unreadable class name or body leaves the corresponding lookup open") {
	if (!lean_front()) {
		return;
	}
	struct Lookup {
		const char *main;
		const char *broken;
		const char *repaired;
		const char *missing;
	};
	const Lookup lookups[] = {
		{ "class Broken extends Nowhere:\n\tpass\n", "class_name 3d_view\n", "class_name Odd\n", "undeclared" },
		{ "func f() -> void:\n\tHalf.lost()\n", "class_name Half\nfunc broken(\n", "class_name Half\n", "no_member" },
	};
	for (const Lookup &lookup : lookups) {
		CAPTURE(lookup.missing);
		for (bool broken : { true, false }) {
			const auto answer = check_project({ { "main.pet", lookup.main }, { "other.pet", broken ? lookup.broken : lookup.repaired } });
			REQUIRE(answer->scripts.size() == 2);
			const auto &main = answer->scripts[0].reports;
			const auto &other = answer->scripts[1].reports;
			if (broken) {
				REQUIRE(other.size() == 1);
				CHECK(other.front().code == "syntax");
				for (const auto &report : main) {
					CHECK(report.code != lookup.missing);
				}
			} else {
				CHECK(other.empty());
				REQUIRE(main.size() == 1);
				CHECK(main.front().code == lookup.missing);
			}
		}
	}
}

TEST_CASE("an unnamed class points to its first clause when an interface method is missing") {
	if (!lean_front()) {
		return;
	}
	for (const std::string base : { "extends Node\n", "" }) {
		const auto answer = check_project({
				{ "title.pet", "class_name Title\npub interface Named:\n\tfunc title() -> String\n" },
				{ "main.pet", "# Heading\n" + base + "implements Title.Named\n" },
		});
		REQUIRE(answer->scripts.size() == 2);
		const auto &reports = answer->scripts.front().reports;
		REQUIRE(reports.size() == 1);
		CHECK(reports.front().code == "unimplemented");
		CHECK(reports.front().excerpt == (base.empty() ? "implements" : "extends"));
		REQUIRE(reports.front().at);
		CHECK(reports.front().at->line == 2);
		CHECK(reports.front().at->column == 1);
	}
}
