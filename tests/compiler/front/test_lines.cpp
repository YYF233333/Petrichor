#include "../../exec/fixtures.h"
#include "compiler/front/reports.h"
#include "doctest.h"
#include "exec/lines.h"
#include "exec/print.h"
#include "front/project_files.h"

#include <map>
#include <string>

using namespace petrichor;
using namespace petrichor::tests;

namespace {

// The text whose places tests/exec/k/places.k names.
constexpr const char *SOURCE = R"(class_name Places
extends Node

enum { LOW = 1, HIGH = 1 +
	2 }

var hp: int:
	get:
		return (
			1 + 2
			- 3)

class Pose:
	@export_range(0,
		9) var tags: int = 5

	func put(a: int,
			b: int = a
				* 2) -> int:
		if a > b:
			return a

		return self.put(a,
			b)
)";

constexpr uint32_t SCRIPT = 1; // The prelude is file 0.

std::map<std::string, uint32_t> lines_in(const std::string &p_source) {
	std::map<std::string, uint32_t> found;
	const Fixture *program = find_fixture("exec/k/places.k");
	REQUIRE(program);
	exec::k::Artifact artifact;
	std::string error;
	REQUIRE_MESSAGE(exec::k::decode(program->artifact, program->size, artifact, error), error);
	ProjectFiles project(FileBytes{ { "places.pet", p_source } }, nullptr);
	const std::vector<uint8_t> table = compiler::front::lines_of(SCRIPT, project.decls(), project.tables(), { program->artifact, program->artifact + program->size });
	exec::Lines lines;
	CHECK(lines.read(table.data(), table.size(), artifact.header.body_hash));
	for (const exec::k::Loc *loc : exec::k::locs_of(artifact.program)) {
		found[exec::print_loc(artifact, *loc)] = lines.line(artifact, *loc);
	}
	return found;
}

TEST_CASE("Each place that an artifact names has the line where it stands in the source") {
	const std::map<std::string, uint32_t> expected{
		{ "class#decl_0", 2 }, // The class of the file, at its `extends`.
		{ "enum._0.LOW#init_0", 4 },
		{ "enum._0.HIGH#init_0_0", 4 }, // The `+`.
		{ "enum._0.HIGH#init_2", 5 },
		{ "hp#getter_0", 9 },
		{ "hp#getter_3_0", 10 },
		{ "hp#getter_3_1", 11 }, // The `-` of `1 + 2 - 3`.
		{ "Pose#decl_0_name", 13 },
		{ "Pose.tags#annotation0_2", 15 },
		{ "Pose.tags#init_0", 15 },
		{ "Pose.put#default1_2", 19 },
		{ "Pose.put#func_0", 20 }, // A block, without the line break before it.
		{ "Pose.put#func_9", 23 },
		{ "Pose.put#func_10", 23 }, // The program names it at a request, not in a value.
		{ "Pose.put#func_12_name", 23 },
		{ "Pose.put#func_15", 24 },
		{ "Pose.put#func_99", 0 }, // The body has no such node,
		{ "Pose.gone#func_1", 0 }, // and the file no such declaration.
		{ "ℓ", 0 },
	};
	const std::map<std::string, uint32_t> found = lines_in(SOURCE);
	CHECK(found.size() == expected.size());
	for (const auto &wanted : expected) {
		INFO(wanted.first);
		const auto place = found.find(wanted.first);
		CHECK(place != found.end());
		CHECK((place == found.end() ? 0 : place->second) == wanted.second);
	}

	// A comment above moves the lines, and the places keep their names.
	std::map<std::string, uint32_t> lower = found;
	for (auto &place : lower) {
		place.second += place.second != 0;
	}
	CHECK(lines_in("# One more.\n" + std::string(SOURCE)) == lower);
}

TEST_CASE("A file that the project lacks and bytes that are no artifact have no table of lines") {
	const Fixture *program = find_fixture("exec/k/places.k");
	REQUIRE(program);
	ProjectFiles project(FileBytes{ { "places.pet", SOURCE } }, nullptr);
	CHECK(compiler::front::lines_of(77, project.decls(), project.tables(), { program->artifact, program->artifact + program->size }).empty());
	CHECK(compiler::front::lines_of(SCRIPT, project.decls(), project.tables(), { 1, 2, 3 }).empty());
}

} // namespace
