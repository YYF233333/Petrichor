#include "compiler/front/build.h"
#include "doctest.h"
#include "front/known_items.h"
#include "front/project_files.h"

#include <sstream>

using namespace petrichor::tests;
namespace front = petrichor::compiler::front;

namespace {

std::string words_of(const wire::Bytes &p_bytes) {
	std::ostringstream text;
	wire::Reader from(p_bytes);
	for (uint32_t word; from.word(word);) {
		text << word << ' ';
	}
	return text.str();
}

// What the check and the build of a project ask of the engine too. No sample has a script of
// another language, whose class and members Lean works out itself there.
bool is_of_engine(const wire::Fact &p_fact) {
	using Kind = wire::Fact::Kind;
	switch (p_fact.kind()) {
		case Kind::HostClass:
		case Kind::HostNames:
		case Kind::HostMember:
		case Kind::HostEnum:
		case Kind::Builtin:
		case Kind::Operators:
			return true;
		default:
			return false;
	}
}

} // namespace

TEST_CASE("the facts of the sample projects are those worked out by hand") {
	if (!samples_folder()) {
		MESSAGE("no PETRICHOR_FRONT_SAMPLES, the folder that front-test writes");
		return;
	}
	int compared = 0;
	int of_engine = 0;
	for (const auto &entry : std::filesystem::directory_iterator("tests/front/projects")) {
		const std::string name = entry.path().filename().string();
		CAPTURE(name);
		const std::optional<Transcript> expected = sample(name);
		CHECK(expected);
		if (!expected) {
			continue;
		}
		ProjectFiles project(entry.path(), &*expected);
		CHECK(project.numbered());
		const KnownItems items(*expected);
		const front::BuildFacts build(project.tables(), project.state().snapshot(), project.facts().parts().host);
		for (const Answered &answered : expected->facts) {
			const wire::Fact &fact = std::get<wire::Fact>(answered.question);
			wire::Bytes bytes;
			CHECK_FALSE(project.facts().answer(fact, items, bytes));
			const std::string question = words_of(wire::encode(answered.question));
			CAPTURE(question);
			CHECK_MESSAGE(bytes == answered.answer, words_of(bytes) << "expected " << words_of(answered.answer));
			compared++;
			if (is_of_engine(fact)) {
				wire::Bytes built;
				CHECK(build.answer(answered.question, built));
				CHECK_MESSAGE(built == answered.answer, words_of(built) << "expected " << words_of(answered.answer));
				of_engine++;
			}
		}
	}
	CHECK(of_engine > 0);
	MESSAGE(compared << " facts compared");
	MESSAGE(of_engine << " of them also as a build answers them");
}
