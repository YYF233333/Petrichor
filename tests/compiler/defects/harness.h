#pragma once

// What the acceptance cases of the new pipeline for the nine defects of the
// old compiler (rewrite plan B0; BACKLOG's Language and Editor sections) need
// beyond the facade of tests/compiler/helpers.h: a compile of one file of a
// project, an analysis kept across passes, completion and hover. They take
// the facade's types (FakeProject, CompileResult), as the facade keeps its
// signatures when it moves to the new pipeline (rewrite plan §2.4);
// harness_old.cpp implements them on the old compiler, and the batch that
// moves the facade gives them an implementation on the new one.
//
// The directory is defects/, not acceptance/: tests/acceptance/ is the
// release's acceptance test.

#include "compiler/compiler.h"
#include "helpers.h"

#include <cstddef>
#include <memory>
#include <optional>
#include <string>
#include <vector>

namespace petrichor::tests::defects {

// Whether the facade runs the old compiler, on which each case fails at the
// checks that state its defect.
inline constexpr bool FACADE_IS_OLD = true;

// For doctest::expected_failures(): the checks a case fails on the old
// compiler, and none on the new pipeline, where 0 makes it an ordinary test
// (doctest counts expected failures only above 0, doctest.h:3578).
constexpr int on_old(int p_failures) {
	return FACADE_IS_OLD ? p_failures : 0;
}

// "line:column: message" for each error, then "warning line:column:
// message" for each warning: the form the cases compare, as errors_of() in
// helpers.h writes errors.
std::vector<std::string> reported(const compiler::CompileResult &p_result);

// The file `p_path` of `p_project` compiled alone with its scenes, as
// compiler::compile() with CompileOptions::project does, without the
// facade's mutants and line cuts (helpers.h compile()), whose own checks
// would change a case's count of failures.
compiler::CompileResult compile_alone(const FakeProject &p_project, const std::string &p_path);

// An analysis kept across passes, as the editor keeps one: a pass compiles
// files in the order given, and between passes the test may change the
// project it was made with and say so with changed().
class Session {
public:
	// `p_project` must outlive the session; the session reads it as it is at
	// each pass.
	explicit Session(const FakeProject &p_project);
	~Session();
	Session(const Session &) = delete;
	Session &operator=(const Session &) = delete;

	// One pass over `p_paths`, in order, each with the source the project
	// gives it; the results in the same order.
	std::vector<std::shared_ptr<const compiler::CompileResult>> pass(const std::vector<std::string> &p_paths);
	// The project's files changed, which ones unknown (old compiler:
	// Workspace::disk_changed()).
	void changed();

private:
	struct State;
	std::unique_ptr<State> state_;
};

// The names completion offers at byte `p_cursor` of `p_text`, as the file
// `p_path` of `p_project`, in the order offered.
std::vector<std::string> completion_names(const FakeProject &p_project, const std::string &p_path, const std::string &p_text, size_t p_cursor);
// The type hover shows for the name at byte `p_offset`; nullopt for none.
std::optional<std::string> hover_type(const FakeProject &p_project, const std::string &p_path, const std::string &p_text, size_t p_offset);

} // namespace petrichor::tests::defects
