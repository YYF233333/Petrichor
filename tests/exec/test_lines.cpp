#include "doctest.h"
#include "exec/lines.h"
#include "exec/print.h"
#include "fixtures.h"

#include <cctype>
#include <set>
#include <string>
#include <vector>

// The table of lines beside an artifact (src/exec/lines.h).

namespace {

using namespace petrichor;
using namespace petrichor::exec;

k::Artifact decoded(const tests::Fixture &p_program) {
	k::Artifact artifact;
	std::string error;
	REQUIRE_MESSAGE(k::decode(p_program.artifact, p_program.size, artifact, error), error);
	return artifact;
}

// The places in the text that Lean prints of a program: `Pose.put#func_3`, `hp#getter_3_name`.
// Of a parameter it prints `#0`.
std::set<std::string> places_in(const std::string &p_text) {
	std::set<std::string> found;
	for (size_t at = p_text.find('#'); at != std::string::npos; at = p_text.find('#', at + 1)) {
		if (!std::isalpha(uint8_t(p_text[at + 1]))) {
			continue;
		}
		const size_t before = p_text.find_last_of(" ([,@\n", at);
		size_t end = at + 1;
		while (end < p_text.size() && (std::isalnum(uint8_t(p_text[end])) || p_text[end] == '_')) {
			end++;
		}
		found.insert(p_text.substr(before + 1, end - before - 1));
	}
	return found;
}

TEST_CASE("The places of an artifact are all that the text of its program names") {
	size_t count, places = 0;
	const tests::Fixture *all = tests::fixtures(count);
	for (size_t i = 0; i < count; i++) {
		INFO(all[i].path);
		const k::Artifact artifact = decoded(all[i]);
		std::set<std::string> found;
		for (const k::Loc *loc : k::locs_of(artifact.program)) {
			if (loc->kind() == k::Loc::CODE) {
				found.insert(print_loc(artifact, *loc));
			}
		}
		CHECK(found == places_in(all[i].text));
		places += found.size();
	}
	CHECK(places > 0);
}

// Lines 1, 2, 3 ... for the places in their order.
std::vector<PieceLines> numbered(const k::Artifact &p_artifact) {
	std::vector<PieceLines> pieces = places_of(p_artifact);
	uint32_t line = 0;
	for (PieceLines &piece : pieces) {
		for (PlaceLine &place : piece.places) {
			place.line = ++line;
		}
	}
	return pieces;
}

TEST_CASE("A table of lines gives each place the line that was written for it") {
	size_t count;
	const tests::Fixture *all = tests::fixtures(count);
	for (size_t i = 0; i < count; i++) {
		INFO(all[i].path);
		const k::Artifact artifact = decoded(all[i]);
		const std::vector<PieceLines> pieces = numbered(artifact);
		const std::vector<uint8_t> table = write_lines(artifact.header.body_hash, pieces);
		Lines lines;
		REQUIRE(lines.read(table.data(), table.size(), artifact.header.body_hash));
		size_t places = 0;
		for (const PieceLines &piece : pieces) {
			places += piece.places.size();
		}
		std::set<uint32_t> found;
		for (const k::Loc *loc : k::locs_of(artifact.program)) {
			const uint32_t line = lines.line(artifact, *loc);
			CHECK((line != 0) == (loc->kind() == k::Loc::CODE));
			if (line != 0) {
				found.insert(line);
			}
		}
		// A name and its node are one place, and no two others are.
		CHECK(found.size() == places);
	}
}

TEST_CASE("Bytes that are no table of lines, or one of another artifact, give no line") {
	const tests::Fixture *program = tests::find_fixture("exec/k/places.k");
	REQUIRE(program);
	const k::Artifact artifact = decoded(*program);
	const uint64_t hash = artifact.header.body_hash;
	const std::vector<uint8_t> table = write_lines(hash, numbered(artifact));
	const auto gives_none = [&](const std::vector<uint8_t> &p_bytes, uint64_t p_hash) {
		Lines lines;
		REQUIRE(lines.read(table.data(), table.size(), hash));
		if (lines.read(p_bytes.data(), p_bytes.size(), p_hash)) {
			return false;
		}
		for (const k::Loc *loc : k::locs_of(artifact.program)) {
			if (lines.line(artifact, *loc) != 0) {
				return false;
			}
		}
		return true;
	};
	CHECK(gives_none(table, hash + 1));
	for (size_t size = 0; size < table.size(); size++) {
		INFO(size);
		CHECK(gives_none({ table.begin(), table.begin() + size }, hash));
	}
	std::vector<uint8_t> longer = table;
	longer.resize(longer.size() + 4);
	CHECK(gives_none(longer, hash));

	// Any word may be wrong: a count far above the bytes that follow must not be believed.
	for (size_t at = 0; at + 4 <= table.size(); at += 4) {
		std::vector<uint8_t> wrong = table;
		for (size_t i = 0; i < 4; i++) {
			wrong[at + i] = 0xFF;
		}
		Lines lines;
		if (lines.read(wrong.data(), wrong.size(), hash)) {
			for (const k::Loc *loc : k::locs_of(artifact.program)) {
				lines.line(artifact, *loc);
			}
		}
	}
}

} // namespace
