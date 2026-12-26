#include "base/support.h"
#include "compiler/base/stack.h"
#include "compiler/front/reports.h"
#include "compiler/front/solver.h"
#include "doctest.h"
#include "front/lean_library.h"
#include "project/edits.h"

#include <algorithm>
#include <map>
#include <set>
#include <sstream>
#include <tuple>
#include <utility>

// The states of a project between edits (compiler/project/state.h). Each has to be right
// however it came about: with the same files, a state after many edits and one that is made
// from nothing give the same.
//
// `--fuzz=seed:count` makes that many edits in each project.

using namespace petrichor::tests;
namespace front = petrichor::compiler::front;
namespace outline = petrichor::compiler::outline;
namespace project = petrichor::compiler::project;
namespace snapshot = petrichor::compiler::snapshot;

namespace {

const front::StopFlag GO{ front::Stop::No };

// Small ones that have every kind of declaration, and real ones.
const char *const PROJECTS[] = {
	"tests/front/projects/names",
	"tests/front/projects/legal",
	"tests/front/projects/loops",
	"tests/front/projects/scene",
	"tests/front/projects/headless",
	"tests/compiler/syntax-inputs/fps",
	"tests/compiler/syntax-inputs/ring/breakout",
	"tests/compiler/syntax-inputs/deck",
	"tests/compiler/syntax-inputs/project",
};

struct Steps {
	uint64_t seed = 1;
	int count = 8;

	Steps() {
		if (const FuzzSettings fuzz = fuzz_settings(); fuzz.count > 0) {
			seed = fuzz.seed;
			count = fuzz.count;
		}
	}
};

class NoItems final : public front::Items {
public:
	const wire::Bytes *find(const wire::Item &) const override { return nullptr; }
};

std::string words_of(const wire::Bytes &p_bytes) {
	std::ostringstream text;
	wire::Reader from(p_bytes);
	for (uint32_t word; from.word(word);) {
		text << ' ' << word;
	}
	return text.str();
}

// Every question about the files of a project, also about names that stand anywhere in
// them. Those about the engine's classes are left out: they have the same answers in every
// state.
void questions_of(const project::State &p_state, std::set<wire::Bytes> &r_questions) {
	using F = wire::Fact;
	std::vector<F> questions;
	p_state.decls().questions(questions);
	p_state.facts().parts().names->questions(questions);
	for (const outline::Script &script : p_state.scripts()) {
		const uint32_t file = script.outline->file.index();
		std::set<uint32_t> names;
		const syntax::TokenArray &tokens = script.tree->tokens;
		for (syntax::TokenIndex token = 0; token < tokens.size(); token++) {
			if (tokens.kind(token) == syntax::TokenKind::String) {
				const std::string text = syntax::string_value(tokens, token);
				questions.push_back({ F::Resource{ file, text } });
				questions.push_back({ F::Resource{ std::nullopt, text } });
			} else if (tokens.kind(token) == syntax::TokenKind::Identifier) {
				names.insert(script.names->of(token).index());
			}
		}
		for (const uint32_t name : names) {
			questions.push_back({ F::Global{ name } });
			questions.push_back({ F::Named{ { file, 0 }, name } });
		}
	}
	for (const F &question : questions) {
		r_questions.insert(wire::encode(wire::Question(question)));
	}
}

} // namespace

TEST_CASE("a fact has the answer that it has had since the state that it names") {
	const Steps steps;
	size_t compared = 0;
	size_t late = 0;
	for (const std::string folder : PROJECTS) {
		CAPTURE(folder);
		Edits edits(files_in(folder), steps.seed);
		base::ProjectTables tables;
		const snapshot::InputStore inputs;
		const project::State::Shared shared{ &tables, &inputs };
		auto now = std::make_unique<project::State>(shared, snapshot_of(edits.files(), tables), nullptr);
		// The questions of all states so far, each with the last state that changed the answer.
		std::map<wire::Bytes, uint64_t> changed;
		std::ostringstream done;
		for (int step = 0; step < steps.count; step++) {
			done << '\n'
				 << edits.step();
			const std::string all = done.str();
			CAPTURE(all);
			auto next = std::make_unique<project::State>(shared, snapshot_of(edits.files(), tables), now.get());
			const project::State fresh(shared, snapshot_of(edits.files(), tables), nullptr);
			REQUIRE(next->revision() == now->revision() + 1);
			std::set<wire::Bytes> questions;
			questions_of(*now, questions);
			questions_of(*next, questions);
			for (const wire::Bytes &question : questions) {
				changed.emplace(question, 1);
			}
			for (auto &[bytes, last] : changed) {
				wire::Question question;
				REQUIRE(wire::decode(bytes, question));
				const wire::Fact &fact = std::get<wire::Fact>(question);
				const auto answer = [&](const project::State &p_state) {
					wire::Bytes bytes_of;
					p_state.facts().answer(fact, NoItems(), bytes_of);
					return bytes_of;
				};
				const wire::Bytes then = answer(*now);
				const wire::Bytes given = answer(*next);
				const std::string asked = words_of(bytes);
				CAPTURE(asked);
				CHECK(given == answer(fresh));
				if (given != then) {
					last = next->revision();
				}
				const uint64_t since = next->facts().since(fact);
				CHECK(since >= last);
				late += since == next->revision() && last < since;
				compared++;
			}
			now = std::move(next);
		}
	}
	MESSAGE(compared << " answers compared; of " << late << " the state did not know that they are as before");
}

namespace {

// What is told of a declaration and of a parameter, in the order of Front.Decl and
// Front.ParamDecl. A field that is added there does not compile here until it has a name,
// and then the test below needs an edit that changes it.
auto fields(const wire::Decl &p_decl) {
	const auto &[kind, parent, name, pub, is_static, async, typed, init, body, payload, skipped, type_params, params, getter, setter, annotations] = p_decl;
	return std::tie(kind, parent, name, pub, is_static, async, typed, init, body, payload, skipped, type_params, params, getter, setter, annotations);
}
auto fields(const wire::ParamDecl &p_param) {
	const auto &[name, typed, has_default, elided, rest] = p_param;
	return std::tie(name, typed, has_default, elided, rest);
}
constexpr size_t DECL_FIELDS = std::tuple_size_v<decltype(fields(std::declval<wire::Decl>()))>;
constexpr size_t PARAM_FIELDS = std::tuple_size_v<decltype(fields(std::declval<wire::ParamDecl>()))>;

template <typename Tuple, size_t... I>
void compare(const Tuple &p_a, const Tuple &p_b, size_t p_first, std::set<size_t> &r_fields, std::index_sequence<I...>) {
	((std::get<I>(p_a) == std::get<I>(p_b) ? void() : void(r_fields.insert(p_first + I))), ...);
}

// Adds the places of the fields in which they differ, those of a parameter after those of
// the declaration.
void compare(const wire::Decl &p_a, const wire::Decl &p_b, std::set<size_t> &r_fields) {
	compare(fields(p_a), fields(p_b), 0, r_fields, std::make_index_sequence<DECL_FIELDS>());
	for (size_t i = 0; i < p_a.params.size() && i < p_b.params.size(); i++) {
		compare(fields(p_a.params[i]), fields(p_b.params[i]), DECL_FIELDS, r_fields, std::make_index_sequence<PARAM_FIELDS>());
	}
}

} // namespace

TEST_CASE("an edit of anything that a fact tells of a declaration is a change of its file") {
	struct Edit {
		const char *before;
		const char *after;
		bool broken = false; // One of them has a syntax error.
	};
	static const Edit EDITS[] = {
		// These make another declaration of it.
		{ "func f(x: int): pass", "func g(x: int): pass" },
		{ "var x: int = 1", "const x: int = 1" },
		{ "enum E { A }", "enum E { A, B }" },
		{ "class C:\n\tvar x: int", "class C:\n\tpass\nvar x: int" },
		{ "class_name N", "class_name M" },
		{ "func f(x: int): pass", "pub func f(x: int): pass" },
		{ "func f(x: int): pass", "static func f(x: int): pass" },
		{ "func f(x: int): pass", "async func f(x: int): pass" },
		{ "func f(x: int): pass", "func f(x: int) -> void: pass" },
		{ "var x: int", "var x" },
		{ "var x: int", "var x: int = 1" },
		{ "@abstract\nfunc f()", "@abstract\nfunc f(): pass", true },
		{ "enum E { A }", "enum E { A(x: int) }" },
		{ "class C:\n\tvar x: int", "class C:\n\tvar x: int\n\tvar", true },
		{ "func f(x: int): pass", "func f[T](x: int): pass" },
		{ "func f[T](x: int): pass", "func f[U](x: int): pass" },
		{ "func f[T](x: int): pass", "func f[T, U](x: int): pass" },
		{ "struct S:\n\tvar x: int", "struct S[T]:\n\tvar x: int" },
		{ "class C:\n\tvar x: int", "class C[T]:\n\tvar x: int" },
		{ "interface I:\n\tfunc f()", "interface I[T]:\n\tfunc f()" },
		{ "enum E { A }", "enum E[T] { A }" },
		{ "class_name N", "class_name N[T]" },
		{ "var x: int", "var x: int:\n\tget: return 1" },
		{ "var x: int:\n\tget = f", "var x: int:\n\tget = g" },
		{ "var x: int", "var x: int:\n\tset(v): pass" },
		{ "var x: int:\n\tset = f", "var x: int:\n\tset = g" },
		{ "var x: int", "@export var x: int" },
		{ "@export var x: int", "@onready var x: int" },
		{ "func f(x: int): pass", "func f(): pass" },
		{ "func f(x: int): pass", "func f(y: int): pass" },
		{ "signal s(x: int)", "signal s(y: int)" },
		{ "func f(x: int): pass", "func f(x): pass" },
		{ "func f(x: int): pass", "func f(x: int = 1): pass" },
		{ "interface I:\n\tfunc f(x: int)", "interface I:\n\tfunc f(x: int = ...)" },
		{ "func f(x: Array): pass", "func f(...x: Array): pass" },
	};
	std::set<size_t> changed;
	bool others = false;
	for (const Edit &edit : EDITS) {
		const std::string to = edit.after;
		CAPTURE(to);
		Tables tables;
		const snapshot::InputStore inputs;
		const project::State::Shared shared{ &tables.tables, &inputs };
		const project::State before(shared, snapshot_of({ { "a.pet", std::string(edit.before) + '\n' } }, tables.tables), nullptr);
		const project::State after(shared, snapshot_of({ { "a.pet", std::string(edit.after) + '\n' } }, tables.tables), &before);
		const uint32_t file = tables.file("res://a.pet").index();
		CHECK(after.decls().script(file)->tree->diagnostics.empty() == !edit.broken);
		std::set<size_t> here;
		size_t kept = 0;
		for (const auto &[id, place] : after.decls().declarations(file)) {
			if (const std::optional<wire::Decl> old = before.decls().decl(id)) {
				compare(*old, *after.decls().decl(id), here);
				kept++;
			}
		}
		const bool other = kept < before.decls().declarations(file).size() || kept < after.decls().declarations(file).size();
		CHECK((other || !here.empty()));
		CHECK(after.decls().since(file) == 2);
		changed.insert(here.begin(), here.end());
		others = others || other;
	}
	// The kind and what is around it are part of what declaration it is.
	CHECK(others);
	changed.insert({ 0, 1 });
	for (size_t field = 0; field < DECL_FIELDS + PARAM_FIELDS; field++) {
		CAPTURE(field);
		CHECK(changed.count(field));
	}
}

namespace {

// The reports of every file, one to a line.
std::string reports_of(const front::Store &p_store, const project::State &p_state, const base::ProjectTables &p_tables) {
	const front::Places places(p_tables, p_state.decls(), nullptr);
	std::string text;
	for (const outline::Script &script : p_state.scripts()) {
		for (const base::Diagnostic &report : front::reports_of(script.outline->file.index(), p_store, places, p_state.decls())) {
			text += shown(report, p_tables) + '\n';
		}
	}
	return text;
}

// The lines that only one of them has.
std::string difference(const std::string &p_left, const std::string &p_right) {
	const auto lines = [](const std::string &p_text) {
		std::multiset<std::string> all;
		std::istringstream from(p_text);
		for (std::string line; std::getline(from, line);) {
			all.insert(line);
		}
		return all;
	};
	const std::multiset<std::string> left = lines(p_left);
	const std::multiset<std::string> right = lines(p_right);
	std::vector<std::string> gone;
	std::vector<std::string> made;
	std::set_difference(left.begin(), left.end(), right.begin(), right.end(), std::back_inserter(gone));
	std::set_difference(right.begin(), right.end(), left.begin(), left.end(), std::back_inserter(made));
	std::string text;
	for (const std::string &line : gone) {
		text += "\n- " + line;
	}
	for (const std::string &line : made) {
		text += "\n+ " + line;
	}
	return text;
}

} // namespace

TEST_CASE("after random edits the reports are those of a run from nothing" * doctest::test_suite("edit-reports")) {
	if (!lean_front()) {
		return;
	}
	const Steps steps;
	size_t lines = 0;
	front::Solver::Counts from_nothing;
	double most = 0;
	front::Solver::Counts after_edits;
	const auto check = [&](const std::string &folder) {
		CAPTURE(folder);
		Edits edits(files_in(folder), steps.seed);
		base::ProjectTables tables;
		const snapshot::InputStore inputs;
		const project::State::Shared shared{ &tables, &inputs };
		std::unique_ptr<project::State> now;
		front::Store kept;
		front::Store audited;
		front::Solver ordinary(lean_front(), kept);
		front::Solver checking(lean_front(), audited);
		checking.distrust_since();
		std::ostringstream done;
		double usual = 0;
		for (int step = 0; step <= steps.count; step++) {
			if (step > 0) {
				done << '\n'
					 << edits.step();
			}
			const std::string all = done.str();
			CAPTURE(all);
			auto next = std::make_unique<project::State>(shared, snapshot_of(edits.files(), tables), now.get());
			const project::State first(shared, snapshot_of(edits.files(), tables), nullptr);
			front::Store fresh;
			front::Solver reference(lean_front(), fresh);
			std::vector<uint32_t> files;
			for (const outline::Script &script : next->scripts()) {
				files.push_back(script.outline->file.index());
			}
			const auto run = [&](front::Solver &r_solver, const project::State &p_state) {
				front::Ended ended;
				REQUIRE(base::run_on_stack(PETRICHOR_FRONT_STACK, [&] {
					r_solver.set_state(p_state.facts(), p_state.inputs());
					ended = r_solver.files(files, GO);
				}));
				if (const front::Failed *failed = std::get_if<front::Failed>(&ended)) {
					FAIL_CHECK(failed->why);
				}
				CHECK(std::holds_alternative<front::Done>(ended));
			};
			run(reference, first);
			run(ordinary, *next);
			run(checking, *next);
			const std::string expected = reports_of(fresh, first, tables);
			for (const front::Store *store : { &kept, &audited }) {
				const std::string wrong = difference(expected, reports_of(*store, *next, tables));
				CHECK(wrong == "");
				for (const uint32_t file : files) {
					CHECK(store->file(file)->answer == fresh.file(file)->answer);
					CHECK(store->file(file)->said == fresh.file(file)->said);
				}
			}
			lines += size_t(std::count(expected.begin(), expected.end(), '\n'));
			from_nothing.calls += reference.counts().calls;
			// No edit makes the front end ask far more of the same project.
			const double questions = double(reference.counts().questions) / double(files.size());
			usual = step ? usual : questions;
			CHECK(questions < 3 * usual);
			most = std::max(most, questions / usual);
			now = std::move(next);
		}
		after_edits.calls += ordinary.counts().calls;
	};
	for (const std::string folder : PROJECTS) {
		SUBCASE(folder.c_str()) {
			check(folder);
		}
	}
	MESSAGE(lines << " reports; " << from_nothing.calls << " calls from nothing, " << after_edits.calls << " after edits; at most " << most << " times the questions of the start");
}
