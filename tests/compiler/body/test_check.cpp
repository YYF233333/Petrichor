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

// The function body check (compiler/body/check.h) on the scripts of
// tests/compiler/body/inputs: each script's Core-E as Lean reads it
// (lean/CoreE/Text.lean), or, where the script has errors, its diagnostics and
// recovered entries. The expected text is the script's .expected file next to
// it. With PETRICHOR_BODY_OUT set to a directory, each script's text is also
// written there, for the round trip through Lean's `fmt` and `lower`.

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

// One script, checked as the first step of the vertical slice checks it:
// every member initializer and function body of the file class, then its
// creation and host bridges.
struct Checked {
	std::string text; // Core-E, or the diagnostics and recovered entries
	bool clean = false;
};

Checked check_script(const std::string &p_source) {
	Tables t;
	std::shared_ptr<const snapshot::EngineApiTable> engine = engine_table();
	std::shared_ptr<const syntax::ParsedFile> parsed = petrichor::tests::parse_text(t, p_source);
	std::shared_ptr<const outline::Outline> outline = outline::build_outline(*parsed, t.tables);
	snapshot::SnapshotBuilder builder(t.tables.paths, 1, snapshot::Snapshot::View::Disk, engine);
	snapshot::FileEntry entry;
	entry.path = parsed->file;
	entry.kind = snapshot::FileKind::Script;
	entry.text = parsed->tokens.source_pointer();
	builder.set_file(entry);
	std::shared_ptr<const snapshot::Snapshot> shot = builder.build();
	std::shared_ptr<const names::GlobalNames> global = names::GlobalNames::build(*shot, { names::file_classes(*parsed, *outline, t.tables) }, t.tables);
	types::TypeTable type_table(t.tables);
	body::ProjectDeclarations declarations(*engine, global, { { parsed, outline } }, type_table, t.tables);
	const body::ProjectSpelling spelling(*engine, *global, t.tables);

	// The entries in the order a class's are listed: member initializers, the
	// creation, functions, host bridges.
	std::vector<core_e::Entry> initializers, functions;
	std::string problems;
	const auto position = [&](uint32_t p_offset) {
		const base::SourcePosition at = parsed->lines.position(parsed->text().text(), p_offset);
		return std::to_string(at.line) + ":" + std::to_string(at.column);
	};
	for (const base::Diagnostic &diagnostic : parsed->diagnostics) {
		problems += position(diagnostic.location.span.begin) + ": " + diagnostic.message + "\n";
	}
	for (uint32_t decl : outline->children(0)) {
		const outline::Decl &d = outline->decls[decl];
		for (uint32_t i = 0; i < d.body_count; i++) {
			const uint32_t index = d.first_body + i;
			const base::BodyRole role = outline->bodies[index].id.role;
			const bool instance_initializer = d.kind == base::DeclKind::Var && !(d.flags & outline::STATIC) && role == base::BodyRole::Initializer;
			if (!instance_initializer && !(d.kind == base::DeclKind::Func && role == base::BodyRole::FuncBody)) {
				continue;
			}
			body::BodyInput input;
			input.file = parsed.get();
			input.outline = outline.get();
			input.body = index;
			body::CheckOutcome outcome = body::check_body(input, declarations, type_table, t.tables);
			body::CheckedBody *checked = std::get_if<body::CheckedBody>(&outcome);
			REQUIRE(checked);
			// The body's first syntax token, from which its diagnostics count.
			std::vector<syntax::TokenIndex> syntax_tokens;
			for (syntax::TokenIndex token = parsed->tree.begin_token(outline->bodies[index].root); token < parsed->tokens.size(); token++) {
				if (!syntax::is_trivia(parsed->tokens.kind(token))) {
					syntax_tokens.push_back(token);
				}
			}
			// Each diagnostic as line:column and as the body's own position, which
			// a hole of its recovered entry shows too.
			for (const body::BodyDiagnostic &diagnostic : checked->diagnostics) {
				const syntax::TokenIndex first = syntax_tokens[std::min<size_t>(diagnostic.first_token, syntax_tokens.size() - 1)];
				problems += position(parsed->tokens.offset(first)) + " L0_" + std::to_string(diagnostic.first_token) + "_" + std::to_string(diagnostic.end_token) + ": " + diagnostic.message + "\n";
			}
			if (core_e::Entry *done = std::get_if<core_e::Entry>(&checked->code)) {
				(instance_initializer ? initializers : functions).push_back(std::move(*done));
			} else {
				problems += "\n" + core_e::dump(std::get<core_e::RecoveredEntry>(checked->code), type_table, t.tables, spelling) + "\n";
			}
		}
	}
	std::variant<body::ClassEntries, body::Waiting> made = body::class_entries(*parsed, *outline, 0, declarations, type_table, t.tables);
	REQUIRE(std::holds_alternative<body::ClassEntries>(made));
	std::vector<core_e::Entry> &class_made = std::get<body::ClassEntries>(made).entries;
	std::vector<core_e::Entry> entries = std::move(initializers);
	entries.push_back(std::move(class_made.front()));
	entries.insert(entries.end(), std::make_move_iterator(functions.begin()), std::make_move_iterator(functions.end()));
	entries.insert(entries.end(), std::make_move_iterator(class_made.begin() + 1), std::make_move_iterator(class_made.end()));
	for (const base::Diagnostic &diagnostic : declarations.diagnostics()) {
		problems = position(diagnostic.location.span.begin) + ": " + diagnostic.message + "\n" + problems;
	}
	if (!problems.empty()) {
		// One newline at the end, as the expected files keep it.
		while (problems.size() > 1 && problems.compare(problems.size() - 2, 2, "\n\n") == 0) {
			problems.pop_back();
		}
		return { problems, false };
	}
	return { core_e::print(core_e::Program(std::move(entries)), type_table, t.tables, spelling), true };
}

void check_input(const std::string &p_name) {
	const std::string source = read_file(INPUTS + p_name + ".pet");
	REQUIRE(!source.empty());
	const Checked checked = check_script(source);
	if (const char *out = std::getenv("PETRICHOR_BODY_OUT")) {
		std::ofstream(std::string(out) + "/" + p_name + (checked.clean ? ".e" : ".out"), std::ios::binary) << checked.text;
	}
	INFO(p_name);
	CHECK(checked.text == read_file(INPUTS + p_name + ".expected"));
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

TEST_CASE("names the compiler makes cannot be written, and no variable prints as a position") {
	check_input("s06-names");
}

TEST_CASE("identifiers keep their text, non-ASCII ones too") {
	check_input("s07-unicode");
}
