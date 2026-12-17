#include "defects/cases.h"
#include "defects/harness.h"
#include "doctest.h"
#include "helpers.h"

#include <memory>
#include <string>
#include <vector>

// The defects of the old compiler that BACKLOG's Language section records, as
// acceptance cases of the new pipeline. On the old compiler each case fails
// exactly at the checks that state its defect (on_old()); the controls among
// its checks pass on both.

using namespace petrichor;
using namespace petrichor::tests;
using namespace petrichor::tests::defects;

namespace {

// What cases::PATH reports, compiled alone from `p_source` in `p_project`.
std::string reported_as_test(const std::string &p_source, FakeProject p_project = FakeProject()) {
	p_project.add_script(cases::PATH, p_source);
	return joined(reported(compile_alone(p_project, cases::PATH)));
}

// The error of spec §6.5's check, as test_must_assign.cpp pins it.
const std::string STORE_BEFORE_AWAIT = "The setter may reach this await before it stores \"relic\", which must be assigned, so the member is still unassigned at ready. Store it before the await.";

} // namespace

TEST_SUITE("defects") {
	TEST_CASE("M1 constants of two files that read each other's, with no cycle among the constants" * doctest::expected_failures(on_old(4))) {
		const auto project_of = [](const std::string &p_a, const std::string &p_b) {
			FakeProject project;
			project.add_script(cases::m1::A_PATH, p_a, "A");
			project.add_script(cases::m1::B_PATH, p_b, "B");
			return project;
		};
		// Spec §4.5 (language-spec.zh.md:512): another class reads a constant
		// as `Player.MAX`. No constant reads itself, so each file compiles,
		// alone and in one pass in either order.
		const auto check_alone = [](const FakeProject &p_project) {
			for (const std::string &path : { cases::m1::A_PATH, cases::m1::B_PATH }) {
				CHECK_MESSAGE(joined(reported(compile_alone(p_project, path))) == "", path, " alone");
			}
		};
		const FakeProject project = project_of(cases::m1::A, cases::m1::B);
		check_alone(project);
		for (const std::vector<std::string> &order : { std::vector<std::string>{ cases::m1::A_PATH, cases::m1::B_PATH }, std::vector<std::string>{ cases::m1::B_PATH, cases::m1::A_PATH } }) {
			Session session(project);
			const std::vector<std::shared_ptr<const compiler::CompileResult>> results = session.pass(order);
			for (size_t i = 0; i < order.size(); i++) {
				CHECK_MESSAGE(joined(reported(*results[i])) == "", order[i], " in a pass that starts with ", order[0]);
			}
		}
		// The same through a member typed by its initializer.
		check_alone(project_of(cases::m1::MEMBER_A, cases::m1::MEMBER_B));
	}

	TEST_CASE("M3 a constant's error kept when a tentative check reads it first" * doctest::expected_failures(on_old(3))) {
		const std::string missing = "There is no script of this language at res://missing.pet.";
		for (const char *source : { cases::m3::EMPTY_DICTIONARY, cases::m3::TYPED_ARGUMENT }) {
			const std::string text = reported_as_test(source);
			// Spec §2.1 (language-spec.zh.md:64): the constant is the class of
			// the script it preloads, and there is none; §8.4 (:914): a
			// diagnostic gives its reason, which an internal error does not.
			CHECK_MESSAGE(contains(text, ": " + missing + "\n"), text);
			CHECK_MESSAGE(!contains(text, ": Internal compiler error"), text);
		}
	}

	// Spec §5.4 (language-spec.zh.md:623) does not say whether narrowing holds
	// where branches meet, as for `x` here, an int on both paths. It runs once
	// the owner decides that it does; the old compiler refuses it with "6:9:
	// Cannot return a value of type int? as int.".
	TEST_CASE("M4a narrowing where an assigning branch meets the other path" * doctest::skip() * doctest::expected_failures(on_old(1))) {
		CHECK(reported_as_test(cases::m4::A) == "");
	}

	TEST_CASE("M4b narrowing kept on a path that the other branch's assignment is not on" * doctest::expected_failures(on_old(1))) {
		// Spec §5.4 (language-spec.zh.md:623): the early return narrows `a`, and
		// only an assignment recomputes it; nothing on the else path assigns.
		CHECK(reported_as_test(cases::m4::B) == "");
		CHECK(reported_as_test(cases::m4::B_READ) == "");
	}

	TEST_CASE("M4i an await on an assignment's right runs before the call in its target" * doctest::expected_failures(on_old(1))) {
		// Spec §6.5 (language-spec.zh.md:729): a path that reaches an await
		// before it stores the must-assign member or calls a method of its own
		// is an error.
		CHECK(reported_as_test(cases::m4::I_AWAIT_FIRST) == "6:19: " + STORE_BEFORE_AWAIT + "\n");
		// Spec §1.2 (language-spec.zh.md:26), §5.1 (:593) and §3.6 (:254): a
		// call in an assignment's target runs after the right side, so I runs
		// in the order of I_AWAIT_FIRST and gets its error at its await.
		CHECK(reported_as_test(cases::m4::I) == "6:22: " + STORE_BEFORE_AWAIT + "\n");
	}

	TEST_CASE("M4j a call of its own in a condition runs before the await in a branch" * doctest::expected_failures(on_old(1))) {
		// Spec §6.5 (language-spec.zh.md:729): the condition runs first, so the
		// setter calls a method of its own before the await.
		CHECK(reported_as_test(cases::m4::J) == "");
		// Without that call the await comes first.
		const std::string control = reported_as_test(cases::m4::J_NO_SELF_CALL);
		CHECK_MESSAGE(contains(control, ": " + STORE_BEFORE_AWAIT + "\n"), control);
	}

	TEST_CASE("M5 a GDScript class in a container type by its autoload's name and by its class_name" * doctest::expected_failures(on_old(2))) {
		FakeProject project;
		project.sources[cases::m5::GD_PATH] = cases::m5::GD_SOURCE;
		compiler::ForeignClass manager;
		manager.name = cases::m5::GD_CLASS;
		manager.native = "Node";
		project.foreign[cases::m5::GD_PATH] = manager;
		project.global_classes[cases::m5::GD_CLASS] = cases::m5::GD_PATH;
		project.autoloads[cases::m5::GD_AUTOLOAD] = cases::m5::GD_PATH;
		// Spec §11.1 (language-spec.zh.md:1092): an autoload's name in a type
		// names the same class; §3.14 (:417): a value of the same type is
		// assignable.
		CHECK(reported_as_test(cases::m5::ARRAY_OF_AUTOLOAD, project) == "");
		CHECK(reported_as_test(cases::m5::ARRAY_OF_CLASS, project) == "");
	}
}
