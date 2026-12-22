// getenv() reads PETRICHOR_BODY_OUT here, without the warning MSVC gives in
// favour of its own _dupenv_s().
#define _CRT_SECURE_NO_WARNINGS

#include "base/support.h"
#include "compiler/body/check.h"
#include "compiler/body/project.h"
#include "compiler/names/global_names.h"
#include "compiler/outline/outline.h"
#include "compiler/snapshot/snapshot.h"
#include "doctest.h"

#include <algorithm>
#include <cstdlib>
#include <fstream>
#include <iterator>
#include <sstream>
#include <string>
#include <vector>

// The function body check (compiler/body/check.h) on scripts.
//
// The scripts of tests/compiler/body/inputs are compared whole: a script
// without errors with its Core-E in tests/core-e/body-<name>.e, which Lean's
// coree-test reads with its own cases, prints back byte for byte and lowers
// (lean/MainE.lean), so a Core-E text these tests expect is one Lean takes; a
// script with errors with <name>.expected next to it, its diagnostics and
// recovered entries. With PETRICHOR_BODY_OUT set to a directory, each script's
// text is also written there. The other cases assert what one rule decides.

namespace {

namespace base = petrichor::compiler::base;
namespace body = petrichor::compiler::body;
namespace core_e = petrichor::compiler::body::core_e;
namespace names = petrichor::compiler::names;
namespace outline = petrichor::compiler::outline;
namespace snapshot = petrichor::compiler::snapshot;
namespace syntax = petrichor::compiler::syntax;
namespace types = petrichor::compiler::types;
using petrichor::tests::Tables;

const char *const INPUTS = "tests/compiler/body/inputs/";
const char *const CORE_E = "tests/core-e/body-";

// The engine classes and members the scripts use, as the extension API of
// Godot 4.8 gives them (thirdparty/godot-cpp/gdextension/extension_api-4-8.json:
// Node.get_tree hash 2958820483, Node._ready 3218959716 virtual, Node.get_parent
// 3160264692, Node.is_inside_tree 36873697, Node.queue_free 3218959716,
// SceneTree.get_frame 3905245786; SceneTree inherits MainLoop; signals
// SceneTree.process_frame and SceneTree.node_added(node: Node)).
std::shared_ptr<const snapshot::EngineApiTable> engine_table() {
	const auto object = [](const char *p_class) {
		snapshot::EngineType type;
		type.variant = 24;
		type.class_name = p_class;
		return type;
	};
	const auto builtin = [](uint8_t p_variant) {
		snapshot::EngineType type;
		type.variant = p_variant;
		return type;
	};
	const auto method = [](const char *p_name, const char *p_owner, uint32_t p_hash, snapshot::EngineType p_result, bool p_virtual = false) {
		snapshot::EngineMethod m;
		m.name = p_name;
		m.owner = p_owner;
		m.hash = p_hash;
		m.return_type = p_result;
		m.is_virtual = p_virtual;
		return m;
	};
	std::vector<snapshot::EngineClass> classes(5);
	classes[0].name = "Object";
	classes[1].name = "RefCounted";
	classes[1].parent = "Object";
	classes[1].can_instantiate = true;
	classes[2].name = "Node";
	classes[2].parent = "Object";
	classes[2].can_instantiate = true;
	classes[2].methods = {
		method("get_tree", "Node", 2958820483u, object("SceneTree")),
		method("_ready", "Node", 3218959716u, builtin(0), true),
		method("get_parent", "Node", 3160264692u, object("Node")),
		method("is_inside_tree", "Node", 36873697u, builtin(1)),
		method("queue_free", "Node", 3218959716u, builtin(0)),
	};
	classes[3].name = "MainLoop";
	classes[3].parent = "Object";
	classes[4].name = "SceneTree";
	classes[4].parent = "MainLoop";
	classes[4].can_instantiate = true;
	classes[4].methods = { method("get_frame", "SceneTree", 3905245786u, builtin(2)) };
	snapshot::EngineSignal process_frame;
	process_frame.name = "process_frame";
	process_frame.owner = "SceneTree";
	snapshot::EngineSignal node_added;
	node_added.name = "node_added";
	node_added.owner = "SceneTree";
	node_added.params.push_back({ "node", object("Node"), "" });
	classes[4].signals = { process_frame, node_added };
	return std::make_shared<const snapshot::EngineApiTable>(std::move(classes));
}

std::string read_file(const std::string &p_path) {
	std::ifstream in(p_path, std::ios::binary);
	std::stringstream text;
	text << in.rdbuf();
	return text.str();
}

bool contains(const std::string &p_text, const std::string &p_part) {
	return p_text.find(p_part) != std::string::npos;
}

struct Script {
	std::string path;
	std::string text;
};

// Scripts of one project, checked as the first step of the vertical slice
// checks them: every member initializer and function body of each file
// class, then its creation and host bridges.
struct Checked {
	// Core-E, or the diagnostics and recovered entries. A diagnostic is
	// written line:column (after its file's path when there are several
	// files) and as the tokens of its body.
	std::string text;
	bool clean = false;
	std::vector<std::string> messages; // of every diagnostic, in the order of the text
	std::vector<core_e::Entry> entries; // those without holes, in the order printed
	// By function name, the facts of the files' function bodies.
	std::vector<std::pair<std::string, body::BodyFacts>> facts;
	std::vector<std::shared_ptr<const syntax::ParsedFile>> parsed;
	std::vector<std::shared_ptr<const outline::Outline>> outlines;
};

Checked check_scripts(const std::vector<Script> &p_scripts) {
	Checked result;
	Tables t;
	std::shared_ptr<const snapshot::EngineApiTable> engine = engine_table();
	snapshot::SnapshotBuilder builder(t.tables.paths, 1, snapshot::Snapshot::View::Disk, engine);
	for (const Script &script : p_scripts) {
		result.parsed.push_back(petrichor::tests::parse_text(t, script.text, script.path));
		result.outlines.push_back(outline::build_outline(*result.parsed.back(), t.tables));
		snapshot::FileEntry entry;
		entry.path = result.parsed.back()->file;
		entry.kind = snapshot::FileKind::Script;
		entry.text = result.parsed.back()->tokens.source_pointer();
		builder.set_file(entry);
	}
	std::shared_ptr<const snapshot::Snapshot> shot = builder.build();
	std::vector<std::shared_ptr<const names::FileClasses>> classes;
	std::vector<body::ProjectDeclarations::File> files;
	for (size_t i = 0; i < p_scripts.size(); i++) {
		classes.push_back(names::file_classes(*result.parsed[i], *result.outlines[i], t.tables));
		files.push_back({ result.parsed[i], result.outlines[i] });
	}
	std::shared_ptr<const names::GlobalNames> global = names::GlobalNames::build(*shot, classes, t.tables);
	types::TypeTable type_table(t.tables);
	body::ProjectDeclarations declarations(*engine, global, files, type_table, t.tables);
	const body::ProjectSpelling spelling(*engine, *global, t.tables);

	std::string problems;
	const auto position = [&](base::FileId p_file, uint32_t p_offset) {
		for (size_t i = 0; i < p_scripts.size(); i++) {
			const syntax::ParsedFile &parsed = *result.parsed[i];
			if (parsed.file == p_file) {
				const base::SourcePosition at = parsed.lines.position(parsed.text().text(), p_offset);
				return (p_scripts.size() > 1 ? p_scripts[i].path + " " : "") + std::to_string(at.line) + ":" + std::to_string(at.column);
			}
		}
		return std::string("?");
	};
	const auto problem = [&](const std::string &p_where, const std::string &p_message) {
		problems += p_where + ": " + p_message + "\n";
		result.messages.push_back(p_message);
	};
	// Each class's entries in the order they are listed: member initializers,
	// the creation, functions, host bridges.
	for (size_t f = 0; f < p_scripts.size(); f++) {
		const syntax::ParsedFile &parsed = *result.parsed[f];
		const outline::Outline &out = *result.outlines[f];
		for (const base::Diagnostic &diagnostic : parsed.diagnostics) {
			problem(position(parsed.file, diagnostic.location.span.begin), diagnostic.message);
		}
		std::vector<core_e::Entry> initializers, functions;
		for (uint32_t decl : out.children(0)) {
			const outline::Decl &d = out.decls[decl];
			for (uint32_t i = 0; i < d.body_count; i++) {
				const uint32_t index = d.first_body + i;
				const base::BodyRole role = out.bodies[index].id.role;
				const bool instance_initializer = d.kind == base::DeclKind::Var && !(d.flags & outline::STATIC) && role == base::BodyRole::Initializer;
				if (!instance_initializer && !(d.kind == base::DeclKind::Func && role == base::BodyRole::FuncBody)) {
					continue;
				}
				body::BodyInput input;
				input.file = &parsed;
				input.outline = &out;
				input.body = index;
				body::CheckOutcome outcome = body::check_body(input, declarations, type_table, t.tables);
				body::CheckedBody *checked = std::get_if<body::CheckedBody>(&outcome);
				REQUIRE(checked);
				// A diagnostic counts tokens from the first of the entry's body it is
				// in: the function's own, or a parameter's default value.
				const std::vector<base::BodyId> &bodies = std::visit([](const auto &p_code) -> const std::vector<base::BodyId> & { return p_code.head().bodies; }, checked->code);
				for (const body::BodyDiagnostic &diagnostic : checked->diagnostics) {
					const outline::BodyRef &from = *std::find_if(out.bodies.begin(), out.bodies.end(), [&](const outline::BodyRef &p_body) { return p_body.id == bodies[diagnostic.body]; });
					std::vector<syntax::TokenIndex> syntax_tokens;
					for (syntax::TokenIndex token = parsed.tree.begin_token(from.root); token < parsed.tokens.size(); token++) {
						if (!syntax::is_trivia(parsed.tokens.kind(token))) {
							syntax_tokens.push_back(token);
						}
					}
					const syntax::TokenIndex first = syntax_tokens[std::min<size_t>(diagnostic.first_token, syntax_tokens.size() - 1)];
					problem(position(parsed.file, parsed.tokens.offset(first)) + " L" + std::to_string(diagnostic.body) + "_" + std::to_string(diagnostic.first_token) + "_" + std::to_string(diagnostic.end_token), diagnostic.message);
				}
				if (d.kind == base::DeclKind::Func) {
					result.facts.emplace_back(std::string(t.tables.names.text(d.name)), checked->facts);
				}
				if (core_e::Entry *done = std::get_if<core_e::Entry>(&checked->code)) {
					(instance_initializer ? initializers : functions).push_back(std::move(*done));
				} else {
					problems += "\n" + core_e::dump(std::get<core_e::RecoveredEntry>(checked->code), type_table, t.tables, spelling) + "\n";
				}
			}
		}
		std::variant<body::ClassEntries, body::Waiting> made = body::class_entries(parsed, out, 0, declarations, type_table, t.tables);
		REQUIRE(std::holds_alternative<body::ClassEntries>(made));
		body::ClassEntries &class_made = std::get<body::ClassEntries>(made);
		for (const base::Diagnostic &diagnostic : class_made.diagnostics) {
			problem(position(diagnostic.location.file, diagnostic.location.span.begin), diagnostic.message);
		}
		std::vector<core_e::Entry> bridges;
		for (size_t i = 0; i < class_made.entries.size(); i++) {
			if (core_e::Entry *done = std::get_if<core_e::Entry>(&class_made.entries[i])) {
				(i == 0 ? initializers : bridges).push_back(std::move(*done));
			} else {
				problems += "\n" + core_e::dump(std::get<core_e::RecoveredEntry>(class_made.entries[i]), type_table, t.tables, spelling) + "\n";
			}
		}
		result.entries.insert(result.entries.end(), std::make_move_iterator(initializers.begin()), std::make_move_iterator(initializers.end()));
		result.entries.insert(result.entries.end(), std::make_move_iterator(functions.begin()), std::make_move_iterator(functions.end()));
		result.entries.insert(result.entries.end(), std::make_move_iterator(bridges.begin()), std::make_move_iterator(bridges.end()));
	}
	std::string declared;
	std::vector<std::string> declared_messages;
	for (const base::Diagnostic &diagnostic : declarations.diagnostics()) {
		declared += position(diagnostic.location.file, diagnostic.location.span.begin) + ": " + diagnostic.message + "\n";
		declared_messages.push_back(diagnostic.message);
	}
	result.messages.insert(result.messages.begin(), declared_messages.begin(), declared_messages.end());
	problems = declared + problems;
	if (!problems.empty()) {
		// One newline at the end, as the expected files keep it.
		while (problems.size() > 1 && problems.compare(problems.size() - 2, 2, "\n\n") == 0) {
			problems.pop_back();
		}
		result.text = problems;
		return result;
	}
	result.text = core_e::print(core_e::Program(result.entries), type_table, t.tables, spelling);
	result.clean = true;
	return result;
}

Checked check_script(const std::string &p_source) {
	return check_scripts({ { "res://test.pet", p_source } });
}

Checked check_input_checked(const std::string &p_name) {
	const std::string source = read_file(INPUTS + p_name + ".pet");
	REQUIRE(!source.empty());
	return check_script(source);
}

// Checks tests/compiler/body/inputs/<name>.pet and compares it whole.
void check_input(const std::string &p_name) {
	const Checked checked = check_input_checked(p_name);
	if (const char *out = std::getenv("PETRICHOR_BODY_OUT")) {
		std::ofstream(std::string(out) + "/" + p_name + (checked.clean ? ".e" : ".out"), std::ios::binary) << checked.text;
	}
	INFO(p_name);
	CHECK(checked.text == read_file(checked.clean ? CORE_E + p_name + ".e" : INPUTS + p_name + ".expected"));
}

} // namespace

TEST_CASE("the first step's script is checked into Core-E") {
	check_input("counter");
}

TEST_CASE("operators expand by the operation table, operands left to right") {
	check_input("s01-operators");
}

TEST_CASE("branches and loops join the locals they change") {
	check_input("s02-control");
}

TEST_CASE("members are read and written through their storage family") {
	check_input("s03-members");
}

TEST_CASE("engine methods are called by rows made from the snapshot") {
	check_input("s04-engine");
}

TEST_CASE("tasks are started, detached and wait for engine signals") {
	check_input("s05-tasks");
}

TEST_CASE("errors give the recovery representation and their positions") {
	check_input("e01-errors");
}

TEST_CASE("what the first step does not check is refused where it is written") {
	check_input("e02-not-yet");
}

TEST_CASE("names the compiler makes cannot be written, and a variable keeps its own") {
	check_input("s06-names");
}

TEST_CASE("identifiers keep their text, non-ASCII ones too") {
	check_input("s07-unicode");
}

TEST_CASE("evaluation order, joins and constant conditions give Core-E Lean takes") {
	check_input("s08-flow");
}

TEST_CASE("a class without extends is a RefCounted") {
	check_input("s09-no-extends");
}

// Each case below asserts what one rule decides.

namespace {

// A script of one class with one function `f` whose body is `p_body`, one
// statement per line.
std::string function_script(const std::string &p_body, const std::string &p_header = "async func f(a: bool) -> int:") {
	return "class_name Fz extends Node\n\nvar count: int = 0\n\n" + p_header + "\n\t" + p_body + "\n\treturn 1\n";
}

// The text of entry `p_name` in a printed program.
std::string entry_text(const std::string &p_text, const std::string &p_name) {
	const size_t begin = p_text.find("\n" + p_name + "(");
	REQUIRE(begin != std::string::npos);
	return p_text.substr(begin + 1, p_text.find("\n}\n", begin) + 2 - begin);
}

const body::BodyFacts &facts_of(const Checked &p_checked, const std::string &p_function) {
	const auto found = std::find_if(p_checked.facts.begin(), p_checked.facts.end(), [&](const auto &p_facts) { return p_facts.first == p_function; });
	REQUIRE(found != p_checked.facts.end());
	return found->second;
}

// The first node of kind `p_kind` in the body of function `p_function` of the
// first script whose source text is `p_text`, as its local index in that body.
uint32_t local_of(const Checked &p_checked, const std::string &p_function, syntax::NodeKind p_kind, const std::string &p_text, size_t p_skip = 0) {
	const syntax::ParsedFile &parsed = *p_checked.parsed[0];
	const outline::Outline &out = *p_checked.outlines[0];
	for (uint32_t decl : out.children(0)) {
		const outline::Decl &d = out.decls[decl];
		if (d.kind != base::DeclKind::Func || parsed.tokens.text(syntax::name_token(parsed.tree, parsed.tokens, d.node)) != p_function) {
			continue;
		}
		for (uint32_t i = 0; i < d.body_count; i++) {
			const outline::BodyRef &body = out.bodies[d.first_body + i];
			if (body.id.role != base::BodyRole::FuncBody) {
				continue;
			}
			for (syntax::NodeIndex at = body.root; at < body.root + parsed.tree.subtree_size(body.root); at++) {
				const base::Span span = parsed.tree.span(parsed.tokens, at);
				if (parsed.tree.kind(at) == p_kind && parsed.text().text().substr(span.begin, span.end - span.begin) == p_text && p_skip-- == 0) {
					return syntax::local_index(body.root, at);
				}
			}
		}
	}
	FAIL("no such node");
	return 0;
}

} // namespace

TEST_CASE("a member link without its name is the parser's error alone") {
	// Review cases z06, z07, y31-y36 and y38-y40 (C:/Petrichor/local/work/
	// 2026-12-21-front-review/raw/cases): each crashed the check at 9352baac.
	for (const char *statement : { "self.", "get_tree().", "self. = 1", "await self.", "await get_tree().", "count = self.", "var q := self.", "self.(1)", "get_tree().(1)", "self..count" }) {
		INFO(statement);
		const Checked checked = check_script(function_script(statement));
		REQUIRE(checked.messages.size() == 1);
		CHECK(contains(checked.messages[0], "Expected a member name"));
	}
}

TEST_CASE("a function with a rest parameter is refused where it is declared, and calls to it are not checked further") {
	// Review cases f03 and f06: the calls read past the parameters.
	for (const char *params : { "a: int, ...xs: Array[int]", "...xs: Array[int]" }) {
		INFO(params);
		const Checked checked = check_script(std::string("class_name Rest extends Node\n\nfunc f(") + params + ") -> int:\n\treturn 1\n\nfunc g() -> int:\n\treturn f(1, 2, 3)\n");
		CHECK(checked.messages == std::vector<std::string>{ "A rest parameter is not checked yet." });
	}
}

TEST_CASE("a name declared twice in a class is reported, and code that needs it is a hole") {
	// Review case b05: the function became a hole with no diagnostic.
	const Checked checked = check_script("class_name Dup extends Node\n\nvar foo: int = 1\n\nfunc foo() -> int:\n\treturn 2\n\nfunc bar() -> int:\n\treturn foo\n");
	CHECK(checked.messages == std::vector<std::string>{ "\"foo\" is already declared in this class." });
	CHECK(contains(checked.text, "5:6: \"foo\" is already declared in this class."));
	// `bar` reads `foo`: a recovered entry, which only an entry with a hole is.
	CHECK(contains(checked.text, "\nscript.Dup.bar("));
}

TEST_CASE("a call of a utility function's name is refused as not checked yet") {
	// Review case a05: `print` was reported as not declared.
	CHECK(check_script(function_script("print(1)", "func f(a: bool) -> int:")).messages == std::vector<std::string>{ "Calling the utility function \"print\" is not checked yet." });
	CHECK(check_script(function_script("var p := len", "func f(a: bool) -> int:")).messages == std::vector<std::string>{ "Using the utility function \"len\" as a value is not checked yet." });
	CHECK(check_script(function_script("var n := Node", "func f(a: bool) -> int:")).messages == std::vector<std::string>{ "Using the class \"Node\" as a value is not checked yet." });
}

TEST_CASE("a read of a local selects its declaration, and a conversion keeps the type the value is read with") {
	const Checked checked = check_script("class_name Sel extends Node\n\nfunc f(a: int) -> Object:\n\tvar x := a\n\tx += 1\n\treturn self\n");
	REQUIRE(checked.clean);
	const body::BodyFacts &facts = facts_of(checked, "f");
	const auto selection = [&](uint32_t p_local) {
		const body::NodeFacts *at = facts.at({ 0, p_local });
		REQUIRE(at);
		REQUIRE(std::holds_alternative<body::Settled<body::Reading>>(at->reading));
		return std::get<body::Settled<body::Reading>>(at->reading).value;
	};
	const uint32_t declaration = local_of(checked, "f", syntax::NodeKind::VarDecl, "var x := a");
	CHECK(selection(declaration).selection.kind == body::Selection::Kind::Local);
	CHECK(selection(declaration).selection.local == declaration);
	// The parameter `a` read in the initializer, and `x` written by `x += 1`.
	CHECK(selection(local_of(checked, "f", syntax::NodeKind::Name, "a")).selection.kind == body::Selection::Kind::Parameter);
	CHECK(selection(local_of(checked, "f", syntax::NodeKind::Name, "a")).selection.local == 0);
	CHECK(selection(local_of(checked, "f", syntax::NodeKind::Name, "x")).selection.local == declaration);
	// `self` is read as its class and taken to Object by an upcast.
	const body::Reading self = selection(local_of(checked, "f", syntax::NodeKind::SelfExpr, "self"));
	CHECK(self.conversion.kind == body::Conversion::Kind::Upcast);
	CHECK(self.type != *self.conversion.to);
	CHECK(self.type == *self.conversion.from);
}

TEST_CASE("the creation entry's sites are in the initializers it runs") {
	// Review finding 18: class.new wrote a site in a body it did not have.
	const Checked checked = check_input_checked("counter");
	const auto create = std::find_if(checked.entries.begin(), checked.entries.end(), [](const core_e::Entry &p_entry) { return p_entry.head().ref.role == core_e::EntryRef::Role::Create; });
	REQUIRE(create != checked.entries.end());
	REQUIRE(create->head().bodies.size() == 1);
	CHECK(create->head().bodies[0].role == base::BodyRole::Initializer);
	CHECK(contains(checked.text, "op[direct script.Counter.var.count](ctx, self) @count#init_0"));
}

TEST_CASE("op= runs its right side before it reads the slot") {
	// Review case a01: `count += bump()`, where bump() sets count to 10 and
	// gives 1, left count 1; spec §4.3.2 第 1 项 gives 11. Under Lean's Core-E
	// semantics the new text gives 11 (raw/fixes/stage-b/a01-run-lean-semantics.txt).
	const Checked checked = check_input_checked("s08-flow");
	REQUIRE(checked.clean);
	const std::string add = entry_text(checked.text, "script.Flow.add");
	REQUIRE(contains(add, "op[direct script.Flow.bump]"));
	CHECK(add.find("op[direct script.Flow.bump]") < add.find("op[load member.script.Flow.count]"));
}

TEST_CASE("a statement written into a jump is one no other argument reads") {
	// Review cases d01 and d02: `a = n + 1` went into the jump while `b = a * 2`
	// still read a, and Lean found a_2 bound nowhere.
	const Checked checked = check_input_checked("s08-flow");
	REQUIRE(checked.clean);
	CHECK(contains(entry_text(checked.text, "script.Flow.chain"), "let (a_2) = scope"));
	CHECK(contains(entry_text(checked.text, "script.Flow.branch"), "let (x_1) = 1 in"));
}

TEST_CASE("an if whose every branch leaves makes no join") {
	// Review case c05: `join { next() = values() }` with no jump to it.
	const Checked checked = check_input_checked("s08-flow");
	REQUIRE(checked.clean);
	CHECK_FALSE(contains(entry_text(checked.text, "script.Flow.early"), "join"));
	CHECK_FALSE(contains(entry_text(checked.text, "script.Flow.pick"), "join"));
}

TEST_CASE("a constant condition keeps only the exit it takes") {
	// Review case a04: `while true: pass` and `if true: return n` were taken to
	// miss a return (spec §3.7.1, §3.7.3).
	const Checked checked = check_input_checked("s08-flow");
	REQUIRE(checked.clean);
	CHECK_FALSE(contains(entry_text(checked.text, "script.Flow.forever"), "case"));
	CHECK(contains(entry_text(checked.text, "script.Flow.always"), "{\n    return(n_0)\n}"));
	CHECK(contains(entry_text(checked.text, "script.Flow.never"), "{\n    return(n_0)\n}"));
	// A condition whose evaluation fails is no constant.
	CHECK(check_script("class_name Fails extends Node\n\nfunc f() -> int:\n\tif 1 / 0 == 0:\n\t\treturn 2\n").messages == std::vector<std::string>{ "This function does not return a value on every path." });
}

TEST_CASE("code after a return is checked all the same") {
	// Review case a02: the errors below were not reported (spec §3.7.1, §8.2.1).
	const Checked checked = check_script("class_name Dead extends Node\n\nfunc f(a: int) -> int:\n\treturn a\n\tvar b: bool = a\n\treturn missing\n");
	CHECK(checked.messages == std::vector<std::string>{ "A value of type \"int\" cannot be used as \"bool\".", "\"missing\" is not declared." });
}

TEST_CASE("a local declared twice in one block is reported, a parameter's block included") {
	// Review case a03 (spec §2.3 第 2 项); an inner block may shadow.
	const Checked checked = check_script("class_name Redecl extends Node\n\nfunc f() -> int:\n\tvar x := 1\n\tvar x := 2\n\treturn x\n\nfunc g(a: int) -> int:\n\tvar a := 5\n\treturn a\n\nfunc h(a: int) -> int:\n\tif a > 0:\n\t\tvar a := 1\n\t\treturn a\n\treturn a\n");
	CHECK(checked.messages == std::vector<std::string>{ "\"x\" is already declared in this block.", "\"a\" is already declared in this block." });
}

TEST_CASE("a type outside the first step's is refused where it is declared or met") {
	// Review cases b01, b02, e01 and e02: these reached Core-E, which Lean
	// does not read (lean/CoreK/Check.lean Program.subsetTy).
	const Checked checked = check_script(
			"class_name Subset extends Node\n\n"
			"var speed: float = 1.0\n"
			"var ratio := 0.5\n\n"
			"func a(x) -> int:\n\treturn 1\n\n"
			"func b(v: Variant) -> int:\n\treturn 1\n\n"
			"func c() -> Node?:\n\tpass\n\n"
			"func d() -> int:\n\tvar p := get_parent()\n\tvar f: float = 1\n\treturn 1\n\n"
			"func e() -> Task[float]:\n\tpass\n");
	INFO(checked.text);
	CHECK(checked.messages == std::vector<std::string>{
									  "The type \"float\" is not checked yet.",
									  "The type \"float\" is not checked yet.",
									  "A parameter without a written type is not checked yet.",
									  "The type \"Variant\" is not checked yet.",
									  "The type \"Node?\" is not checked yet.",
									  "The type \"Task[float]\" is not checked yet.",
									  // The initializers' own: a float literal.
									  "This literal is not checked yet.",
									  "This literal is not checked yet.",
									  "Calling \"get_parent\" is not checked yet: it can return null.",
									  "The type \"float\" is not checked yet.",
							  });
	// The creation cannot fill the slots of speed and ratio.
	CHECK(contains(checked.text, "script.Subset.class.new(ctx: Ctx, self: script.Subset) -> () {\n    seq(\n        scope s_0 {\n            hole#"));
}

TEST_CASE("every source name prints with an ordinal, parameters too, so none is a keyword of the text") {
	// Review case b07: a parameter named seq printed as seq, which Lean reads
	// as the keyword. Only the compiler's ctx and self print bare.
	const Checked checked = check_input_checked("s06-names");
	REQUIRE(checked.clean);
	CHECK(contains(checked.text, "script.in.res_3a_2f_2ftest_2epet.words(ctx: Ctx, self: script.in.res_3a_2f_2ftest_2epet, seq_0: int, values_0: int, scope_0: int, op_0: int, join_0: int, case_0: int, let_0: int, fail_0: int, jump_0: int, ctx_0: int) -> (int) {"));
}

TEST_CASE("a parameter's default is checked with the body and sees the parameters before it") {
	// Review case b06: `a: int = true` was not reported. A diagnostic in a
	// default is placed in its own body, the entry's second.
	const Checked checked = check_script("class_name Defaults extends Node\n\nfunc f(a: int = true) -> int:\n\treturn a\n\nfunc g(a: int, b: int = a + 1) -> int:\n\treturn b\n\nfunc h(a: int = b, b: int = 1) -> int:\n\treturn a\n");
	CHECK(checked.messages == std::vector<std::string>{ "A value of type \"bool\" cannot be used as \"int\".", "\"b\" is not declared." });
	CHECK(contains(checked.text, "3:17 L1_0_1: A value of type \"bool\" cannot be used as \"int\"."));
	CHECK(contains(checked.text, "9:17 L1_0_1: \"b\" is not declared."));
}

TEST_CASE("a call of a script function checks the receiver's binding once its operands have run") {
	// Spec §4.2.2 第 2 点; the S2 finding of the review. The family of the
	// receiver's class checks the binding the receiver carries (spec §8.2.2),
	// and a binding that has ended fails with BindingTerminated.
	const Checked counter = check_input_checked("counter");
	REQUIRE(counter.clean);
	const std::string tick = entry_text(counter.text, "script.Counter.tick");
	CHECK(contains(tick, "case op[load rt.binding_live.script.Counter](self) @tick#func_10 {\n                    false() -> fail @tick#func_10 (op[ask rt.fail.BindingTerminated](tick#func_10) @tick#func_10)\n                    true() -> op[direct script.Counter.step](ctx, self, 10) @tick#func_10\n"));
	CHECK(contains(counter.text, "storage rt.binding_live.script.Counter(script.Counter): bool ro shared empty BindingTerminated\n"));
	// Another object, of another script: the receiver, a member's content,
	// and the argument run first.
	const Checked other = check_scripts({ { "res://other.pet", "class_name Other extends Node\n\nfunc ping(n: int) -> int:\n\treturn n\n" },
			{ "res://user.pet", "class_name User extends Node\n\nvar other: Other\n\nfunc use(n: int) -> int:\n\treturn other.ping(n + 1)\n" } });
	INFO(other.text);
	REQUIRE(other.clean);
	const std::string use = entry_text(other.text, "script.User.use");
	CHECK(contains(use, "let (t_0) = op[load member.script.User.other](self) @use#func_3 in\n"));
	CHECK(contains(use, "let (t_1) = op[addInt](n_0, 1) @use#func_6_0 in\n"));
	CHECK(contains(use, "case op[load rt.binding_live.script.Other](t_0) @use#func_5 {"));
	CHECK(contains(use, "true() -> op[direct script.Other.ping](ctx, t_0, t_1) @use#func_5"));
}

TEST_CASE("an object that a reference keeps alive is no argument of a script's function yet") {
	// Handed over, it would go when the callee returns, not at the end of the
	// statement (spec §4.3.1 第 1 点).
	const Checked checked = check_script("class_name T extends RefCounted\n\nfunc make() -> RefCounted:\n\treturn self\n\nfunc take(r: RefCounted) -> int:\n\treturn 1\n\nfunc demo() -> int:\n\treturn take(make())\n");
	CHECK(checked.messages == std::vector<std::string>{ "Passing a RefCounted object or a task to a script's function is not checked yet." });
}

TEST_CASE("the base of a class without extends is written out as RefCounted") {
	// Spec §2.1 第 1 项.
	const Checked checked = check_input_checked("s09-no-extends");
	REQUIRE(checked.clean);
	CHECK(contains(checked.text, "type RefCounted = class extends Object\ntype script.Plain = class extends RefCounted bound\n"));
}

TEST_CASE("a class that extends a script class is refused at its extends, and none of its entries is made") {
	// Review case m01: the derived class's creation ran none of the base's
	// initializers, and its calls on self went to the base's functions.
	const Checked checked = check_scripts({ { "res://base.pet", "class_name Base extends Node\n\nvar m: int = 1\n\nfunc step() -> int:\n\treturn m\n" },
			{ "res://derived.pet", "class_name Derived extends Base\n\nvar k: int = 2\n\nfunc step() -> int:\n\treturn k\n\nfunc run() -> int:\n\tm += 1\n\treturn step()\n" } });
	INFO(checked.text);
	CHECK(checked.messages == std::vector<std::string>{ "Extending a script class is not checked yet." });
	CHECK(contains(checked.text, "res://derived.pet 1:20: Extending a script class is not checked yet.\n"));
	for (const char *entry : { "script.Derived.var.k", "script.Derived.class.new", "script.Derived.step", "script.Derived.run" }) {
		CHECK(contains(entry_text(checked.text, entry), "hole#"));
	}
}

TEST_CASE("an override of an engine method is synchronous and matches it") {
	// Review cases b04, c01 and c02 (spec §2.2, §6.2): the bridge was left out
	// for an async override and made for one the host cannot call.
	const auto override_of = [](const std::string &p_function) {
		return check_script("class_name Over extends Node\n\n" + p_function + "\n");
	};
	CHECK(override_of("async func _ready() -> void:\n\tpass").messages == std::vector<std::string>{ "\"_ready\" overrides the engine method Node._ready() -> void, so it cannot be async." });
	CHECK(override_of("func _ready() -> int:\n\treturn 1").messages == std::vector<std::string>{ "\"_ready\" overrides the engine method Node._ready() -> void and must match it." });
	CHECK(override_of("func _ready(x: int) -> void:\n\tpass").messages == std::vector<std::string>{ "\"_ready\" overrides the engine method Node._ready() -> void and must match it." });
	const Checked fine = override_of("func _ready() -> void:\n\tpass");
	REQUIRE(fine.clean);
	CHECK(contains(fine.text, "script.Over.extends._ready(ctx: Ctx, self: script.Over) -> () {\n    op[direct script.Over._ready](ctx, self) @\u2113\n}"));
}

TEST_CASE("the creation calls _init with no arguments, which a synchronous instance _init returning void takes") {
	// Review case b03: `_init(x: int)` was called as direct _init(ctx, self).
	const auto with_init = [](const std::string &p_init) {
		return check_script("class_name Made extends Node\n\n" + p_init + "\n");
	};
	CHECK(with_init("func _init(x: int) -> void:\n\tpass").messages == std::vector<std::string>{ "An _init that takes parameters is not checked yet." });
	CHECK(with_init("func _init(x: int = 1) -> void:\n\tpass").messages == std::vector<std::string>{ "An _init that takes parameters is not checked yet." });
	CHECK(with_init("func _init() -> int:\n\treturn 1").messages == std::vector<std::string>{ "\"_init\" must return void." });
	CHECK(with_init("async func _init() -> void:\n\tpass").messages == std::vector<std::string>{ "\"_init\" cannot be async." });
	CHECK(with_init("static func _init() -> void:\n\tpass").messages == std::vector<std::string>{ "\"_init\" cannot be static." });
	const Checked fine = with_init("func _init() -> void:\n\tpass");
	REQUIRE(fine.clean);
	CHECK(contains(fine.text, "op[direct script.Made._init](ctx, self)"));
}

TEST_CASE("a short-circuit is a constant by the arm it takes, whatever the other would give") {
	// Second review, cases g03 and g15 (spec §3.6.3 第 1 项): both conditions
	// are the constant true, so the loops have no exit, though 1 / 0 fails.
	const Checked checked = check_input_checked("s08-flow");
	INFO(checked.text);
	REQUIRE(checked.clean);
	for (const char *entry : { "script.Flow.short_or", "script.Flow.short_and" }) {
		CHECK_FALSE(contains(entry_text(checked.text, entry), "case"));
	}
	// The other arm decides where the left does not.
	CHECK(check_script("class_name Arm extends Node\n\nfunc f() -> int:\n\twhile false or 1 / 0 == 0:\n\t\tpass\n").messages == std::vector<std::string>{ "This function does not return a value on every path." });
}

TEST_CASE("what follows from code whose error is reported is not concluded") {
	// Second review, case g18: a condition not checked yet might be a
	// constant, and a statement not checked yet might leave, so no missing
	// return is derived past them.
	const auto messages = [](const std::string &p_body) {
		return check_script("class_name Doubt extends Node\n\nconst K := true\n\nfunc f(n: int) -> int:\n" + p_body + "\n").messages;
	};
	CHECK(messages("\twhile K:\n\t\tpass") == std::vector<std::string>{ "Using \"K\" is not checked yet." });
	CHECK(messages("\tif K:\n\t\treturn 1") == std::vector<std::string>{ "Using \"K\" is not checked yet." });
	CHECK(messages("\twhile n:\n\t\tpass") == std::vector<std::string>{ "A condition is a bool, not \"int\"." });
	CHECK(messages("\tfor i in n:\n\t\treturn i") == std::vector<std::string>{ "The statement \"for\" is not checked yet." });
	// Where every path is known, the missing return is still found.
	CHECK(messages("\tif n > 0:\n\t\treturn 1") == std::vector<std::string>{ "This function does not return a value on every path." });
}

TEST_CASE("a construct not checked yet is named as the source writes it") {
	// Second review, case g06: the message named the node kind BreakStmt.
	const Checked loop = check_script("class_name Words extends Node\n\nfunc f() -> void:\n\twhile true:\n\t\tbreak\n");
	CHECK(loop.messages == std::vector<std::string>{ "The statement \"break\" is not checked yet." });
	const Checked array = check_script("class_name Words extends Node\n\nfunc f() -> void:\n\tvar a := [1]\n");
	CHECK(array.messages == std::vector<std::string>{ "The expression [...] is not checked yet." });
}
