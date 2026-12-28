#include "doctest.h"
#include "exec/lines.h"
#include "exec/print.h"
#include "front/lean_library.h"

#include <algorithm>
#include <map>
#include <string>

using namespace petrichor;
using namespace petrichor::tests;

namespace {

constexpr const char *SOURCE = R"(class_name Places
extends Node

enum { LOW = 1, HIGH = 1 +
	2 }

@export_range(0,
	9) var points: int = 5
var hp: int:
	get:
		return (
			points + 2
			- 3)
	set(value):
		points += value

func put(a: int,
		b: int = a
			/ 2) -> int:
	if a > b:
		return a
	return self.put(a,
		b)

func apply() -> int:
	return put(hp)
)";

struct Program {
	exec::k::Artifact artifact;
	std::vector<uint8_t> table;

	explicit Program(const std::string &p_text) {
		compiler::project::Project project(lean_front());
		const auto build = project.build(snapshot_of({ { "places.pet", p_text } }, project.tables()), std::vector<std::string>{}, true);
		finish(build.ticket);
		REQUIRE(build.found->scripts.size() == 1);
		const auto &script = build.found->scripts.front();
		for (const auto &error : script.errors) {
			FAIL_CHECK(error);
		}
		std::string why;
		REQUIRE_MESSAGE(exec::k::decode(script.artifact.data(), script.artifact.size(), artifact, why), why);
		table = script.lines;
	}

	std::map<std::string, uint32_t> lines() const {
		exec::Lines lines;
		REQUIRE(lines.read(table.data(), table.size(), artifact.header.body_hash));
		std::map<std::string, uint32_t> found;
		for (const auto *loc : exec::k::locs_of(artifact.program)) {
			const uint32_t line = lines.line(artifact, *loc);
			const auto place = exec::print_loc(artifact, *loc);
			CAPTURE(place);
			CHECK((line != 0) == (loc->kind() == exec::k::Loc::CODE));
			found[place] = line;
		}
		return found;
	}
};

TEST_CASE("the debug lines of a compiled script follow its source") {
	if (!lean_front()) {
		return;
	}
	auto expected = Program(SOURCE).lines();
	for (const auto &wanted : std::map<std::string, uint32_t>{ { "class#decl", 1 }, { "points#decl", 8 }, { "hp#getter", 12 }, { "hp#setter", 15 }, { "put#func", 22 }, { "apply#func", 26 } }) {
		const auto &piece = wanted.first;
		const auto line = wanted.second;
		CAPTURE(piece);
		CHECK(std::any_of(expected.begin(), expected.end(), [&](const auto &place) { return place.first.rfind(piece + "_", 0) == 0 && place.second == line; }));
	}
	for (auto &entry : expected) {
		entry.second += entry.second != 0;
	}
	CHECK(Program("# One more.\n" + std::string(SOURCE)).lines() == expected);
}

TEST_CASE("an invalid line table clears the lines of a previous artifact") {
	if (!lean_front()) {
		return;
	}
	const Program program(SOURCE);
	const auto &table = program.table;
	const auto &artifact = program.artifact;
	const auto hash = artifact.header.body_hash;
	const auto locations = exec::k::locs_of(artifact.program);
	exec::Lines valid;
	REQUIRE(valid.read(table.data(), table.size(), hash));
	const auto at = std::find_if(locations.begin(), locations.end(), [](const auto *loc) { return loc->kind() == exec::k::Loc::CODE; });
	REQUIRE(at != locations.end());
	auto absent = (*at)->as<exec::k::Loc::Code>();
	absent.spot = { exec::k::Spot::Node{ 0xFFFFFFFF } };
	CHECK(valid.line(artifact, { absent }) == 0);
	const auto rejected = [&](size_t size, uint64_t wanted) {
		exec::Lines lines;
		REQUIRE(lines.read(table.data(), table.size(), hash));
		CHECK_FALSE(lines.read(table.data(), size, wanted));
		for (const auto *loc : locations) {
			CHECK(lines.line(artifact, *loc) == 0);
		}
	};
	rejected(table.size(), hash + 1);
	for (size_t size = 0; size < table.size(); size++) {
		CAPTURE(size);
		rejected(size, hash);
	}
	auto extra = table;
	extra.push_back(0);
	exec::Lines lines;
	CHECK_FALSE(lines.read(extra.data(), extra.size(), hash));
	for (size_t at = 0; at + 4 <= table.size(); at += 4) {
		auto wrong = table;
		std::fill_n(wrong.begin() + at, 4, 0xff);
		if (lines.read(wrong.data(), wrong.size(), hash)) {
			for (const auto *loc : locations) {
				lines.line(artifact, *loc);
			}
		}
	}
}

} // namespace
