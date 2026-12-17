#include "defects/cases.h"
#include "defects/harness.h"
#include "doctest.h"
#include "helpers.h"

#include <algorithm>
#include <memory>
#include <string>
#include <vector>

// The defects of the old compiler that BACKLOG's Editor section records, as
// acceptance cases of the new pipeline. On the old compiler each case fails
// exactly at the checks that state its defect (on_old()); the controls among
// its checks pass on both.

using namespace petrichor;
using namespace petrichor::tests;
using namespace petrichor::tests::defects;

namespace {

FakeProject hud_project() {
	FakeProject project;
	compiler::Scene hud;
	hud.path = cases::m2::HUD_SCENE;
	hud.nodes = { { ".", "Control", cases::m2::HUD_PATH }, { "Other", "Node", cases::m2::OTHER_PATH }, { "Bar", "Control", "", true, "", false, {}, cases::m2::BAR_SCENE } };
	compiler::Scene bar;
	bar.path = cases::m2::BAR_SCENE;
	bar.nodes = { { ".", "Control", "" }, { "Fill", cases::m2::FILL_BEFORE, "" } };
	project.scenes = { hud, bar };
	project.add_script(cases::m2::HUD_PATH, cases::m2::HUD);
	project.add_script(cases::m2::OTHER_PATH, cases::m2::OTHER);
	return project;
}

// The names completion offers after the `p.` that ends `p_text`.
std::vector<std::string> completed(const std::string &p_text) {
	return completion_names(FakeProject(), cases::PATH, p_text, p_text.rfind("p.") + 2);
}

} // namespace

TEST_SUITE("defects") {
	TEST_CASE("M2 a pass after a scene's change gives each script the diagnostics of a check from scratch" * doctest::expected_failures(on_old(2))) {
		const std::string no_text = "TextureRect has no property \"text\".";
		for (const std::vector<std::string> &first : { std::vector<std::string>{ cases::m2::HUD_PATH, cases::m2::OTHER_PATH }, std::vector<std::string>{ cases::m2::OTHER_PATH, cases::m2::HUD_PATH } }) {
			FakeProject project = hud_project();
			Session session(project);
			session.pass(first);
			project.scenes[1].nodes[1].type = cases::m2::FILL_AFTER;
			session.changed();
			const std::vector<std::string> second = { first[1], first[0] };
			const std::vector<std::shared_ptr<const compiler::CompileResult>> again = session.pass(second);
			for (size_t i = 0; i < second.size(); i++) {
				Session scratch(project);
				const std::string expected = joined(reported(*scratch.pass({ second[i] })[0]));
				// Spec §7.1 (language-spec.zh.md:770): the scene types the
				// path, and Fill is now a TextureRect.
				CHECK_MESSAGE(contains(expected, ": " + no_text + "\n"), second[i], " from scratch");
				// Architecture §2.1 (architecture.md:30): an incremental check
				// gives the diagnostics of one from scratch.
				CHECK_MESSAGE(joined(reported(*again[i])) == expected, second[i], " in a pass after one that starts with ", first[0]);
			}
		}
	}

	TEST_CASE("M6 completion past an error on a T? receiver offers the members of the type hover shows" * doctest::expected_failures(on_old(1))) {
		const std::string text = cases::m6::OPTIONAL;
		// Spec §13.2 (language-spec.zh.md:1167): hover shows the type, which
		// the check takes past the error.
		CHECK(hover_type(FakeProject(), cases::PATH, text, text.find("var p") + 4).value_or("none") == "Vector2");
		const std::vector<std::string> plain = completed(cases::m6::PLAIN_COMPLETING);
		CHECK_MESSAGE(std::find(plain.begin(), plain.end(), "length") != plain.end(), joined(plain));
		// Spec §13.2 (language-spec.zh.md:1167): completion and hover agree;
		// architecture §2.1 (architecture.md:26): code past bad input can
		// still be completed.
		CHECK(joined(completed(cases::m6::OPTIONAL_COMPLETING)) == joined(plain));
	}
}
