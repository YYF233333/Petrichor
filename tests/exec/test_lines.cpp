#include "doctest.h"
#include "exec/print.h"
#include "fixtures.h"

#include <cctype>
#include <set>
#include <string>
#include <vector>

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

} // namespace
