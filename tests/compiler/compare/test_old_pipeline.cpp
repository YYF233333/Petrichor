#include "adapter/editor/snapshot_format.h"
#include "adapter/editor/snapshot_json.h"
#include "compare/observations.h"
#include "compare/old_render.h"
#include "compare/pipeline.h"
#include "compare/snapshot_dir.h"
#include "compare/test_support.h"
#include "compiler/analysis.h"
#include "compiler/workspace.h"
#include "doctest.h"
#include "helpers.h"

#include <algorithm>
#include <iterator>
#include <memory>
#include <set>
#include <string>
#include <vector>

using namespace petrichor;
using namespace petrichor::tests;

// The old compiler run on a snapshot as pet check runs it in the editor, and
// the editor's own check read from the snapshot (tests/compare/format.md §6).

namespace {

using compare::Record;
using compare::RecordKind;

std::unique_ptr<compare::SnapshotDir> snapshot_of(const FakeProject &p_project, const std::string &p_name) {
	const std::string dir = compare::testing::scratch_dir("old-pipeline-" + p_name);
	std::string error;
	REQUIRE_MESSAGE(compare::testing::write_fake_snapshot(p_project, dir, error), error);
	std::unique_ptr<compare::SnapshotDir> snapshot = compare::SnapshotDir::open(dir, error);
	REQUIRE_MESSAGE(snapshot != nullptr, error);
	return snapshot;
}

compare::Observations old_run(const compare::SnapshotDir &p_snapshot, uint64_t p_seed = 0) {
	compare::Observations observations;
	compare::RunOptions options;
	options.seed = p_seed;
	CHECK_MESSAGE(compare::make_old_pipeline()->run(p_snapshot, options, observations), joined(observations.notes));
	observations.sort();
	return observations;
}

// One record a line, as the observations file has them, for messages.
std::string lines(const std::vector<Record> &p_records) {
	std::string text;
	for (const Record &record : p_records) {
		text += std::string(compare::kind_name(record.kind)) + "\t" + record.file;
		for (const std::string &field : record.fields) {
			text += "\t" + field;
		}
		text += "\n";
	}
	return text;
}

std::vector<Record> of_kind(const std::vector<Record> &p_records, RecordKind p_kind) {
	std::vector<Record> found;
	std::copy_if(p_records.begin(), p_records.end(), std::back_inserter(found), [&](const Record &p_record) { return p_record.kind == p_kind; });
	return found;
}

// A record's line, as lines() gives it, from fields written out.
std::string line(RecordKind p_kind, const std::string &p_file, const std::vector<std::string> &p_fields) {
	std::string text = std::string(compare::kind_name(p_kind)) + "\t" + p_file;
	for (const std::string &field : p_fields) {
		text += "\t" + field;
	}
	return text + "\n";
}

// The records of `p_project` without a snapshot, rendered as the old pipeline
// renders its results: each script of this language compiled alone by the
// facade on the project itself, then the scenes checked together as the build
// checks them. A script here fails to load only when verify() refuses it.
std::vector<Record> direct_records(const FakeProject &p_project) {
	std::vector<Record> records;
	int64_t scripts = 0;
	int64_t failed = 0;
	for (const auto &[path, source] : p_project.sources) {
		if (path.size() < 4 || path.compare(path.size() - 4, 4, ".pet") != 0) {
			continue;
		}
		scripts++;
		compiler::CompileOptions options;
		options.path = path;
		options.project = &p_project;
		const compiler::CompileResult result = compiler::compile(source, fake_engine(), options);
		std::vector<compiler::Diagnostic> found = result.errors;
		std::string problem;
		if (found.empty() && !bytecode::verify(result.module, problem)) {
			found.emplace_back().message = "internal compiler error: " + problem;
		}
		failed += !found.empty();
		found.insert(found.end(), result.warnings.begin(), result.warnings.end());
		for (const compiler::Diagnostic &each : found) {
			records.push_back(compare::diagnostic_record(path, compare::diagnostic_fields(each)));
		}
		compare::add_compiled_records(path, source, result, p_project, records);
	}
	compiler::Workspace workspace(p_project);
	compiler::Analysis analysis(fake_engine(), workspace);
	const compiler::Analysis::Pass pass(analysis);
	const std::vector<std::string> scenes = p_project.scene_paths();
	const std::vector<std::shared_ptr<const compiler::CompileResult>> results = analysis.check_scenes(scenes);
	int64_t scene_files = 0;
	for (size_t i = 0; i < scenes.size(); i++) {
		failed += !results[i]->errors.empty();
		for (const compiler::Diagnostic &error : results[i]->errors) {
			records.push_back(compare::diagnostic_record(error.file, compare::diagnostic_fields(error)));
		}
		compare::add_scene_records(scenes[i], *results[i], p_project, records);
		scene_files += scenes[i].size() > 5 && (scenes[i].compare(scenes[i].size() - 5, 5, ".tscn") == 0 || scenes[i].compare(scenes[i].size() - 4, 4, ".scn") == 0);
	}
	records.push_back(compare::summary_record(scripts, scene_files, int64_t(scenes.size()) - scene_files, failed));
	std::sort(records.begin(), records.end());
	return records;
}

// Scripts and scenes that give records of every kind: a global class with
// inner classes and a lambda, a script extending another, a node path and a
// scene connection, a hint, and errors in a script and in a scene's check.
FakeProject everything() {
	FakeProject project;
	project.add_script("res://shapes.pet", "class_name Shapes\nextends Node\n\n@abstract class Shape:\n\t@abstract func area() -> float\n\nclass Square extends Shape:\n\tfunc area() -> float:\n\t\treturn 1.0\n\nfunc f() -> void:\n\tvar checks: Array[func(int) -> bool] = []\n\tchecks.append(func(n): return n < 10)\n", "Shapes");
	project.add_script("res://base.pet", "extends Node\n\npub func greet() -> String:\n\treturn \"hi\"\n");
	project.add_script("res://derived.pet", "extends \"res://base.pet\"\n\nfunc f() -> String:\n\tvar s := \"\xC3\xA9\xF0\x9F\x98\x80\"\n\treturn greet() + s\n");
	project.add_script("res://enemy.pet", "extends Node3D\n\n@onready var timer: Timer = $Timer\n\npub func _on_timer_timeout():\n\tpass\n");
	project.add_script("res://door.pet", "extends Node3D\n");
	project.add_script("res://broken.pet", "extends Node\n\nfunc f() -> void:\n\tvar x: int = \"text\"\n");
	project.add_script("res://hinted.pet", "extends Node\n\n@warning_ignore(\"modified_copy\")\nfunc f() -> void:\n\tpass\n");
	compiler::Scene enemy;
	enemy.path = "res://enemy.tscn";
	enemy.nodes = { { ".", "Node3D", "res://enemy.pet" }, { "Timer", "Timer", "" } };
	enemy.connections = { { "timeout", "Timer", ".", "_on_timer_timeout" } };
	compiler::Scene door = enemy;
	door.path = "res://door.tscn";
	door.nodes[0].script = "res://door.pet";
	door.connections[0].method = "_on_missing";
	compiler::Scene items;
	items.path = "res://items.tres";
	project.scenes = { enemy, door, items };
	return project;
}

} // namespace

TEST_CASE("a diagnostic is rendered as pet check prints it: its line and column, or its line, or none") {
	const auto rendered = [](int p_line, int p_column, compiler::Severity p_severity, const std::string &p_warning, const std::string &p_message) {
		compiler::Diagnostic diagnostic;
		diagnostic.line = p_line;
		diagnostic.column = p_column;
		diagnostic.severity = p_severity;
		diagnostic.warning = p_warning;
		diagnostic.message = p_message;
		return lines({ compare::diagnostic_record("res://a.pet", compare::diagnostic_fields(diagnostic)) });
	};
	CHECK(rendered(3, 7, compiler::Severity::Error, "", "Identifier \"x\" is not declared.") == "diagnostic\tres://a.pet\t3:7\terror\tIdentifier \"x\" is not declared.\t\n");
	CHECK(rendered(4, 2, compiler::Severity::Warning, "unused_variable", "unused") == "diagnostic\tres://a.pet\t4:2\twarning\tunused\tunused_variable\n");
	CHECK(rendered(2, 0, compiler::Severity::Hint, "unused_ignore", "ignores nothing") == "diagnostic\tres://a.pet\t2\thint\tignores nothing\tunused_ignore\n");
	CHECK(rendered(0, 0, compiler::Severity::Error, "", "Base script res://b.pet could not be compiled.") == "diagnostic\tres://a.pet\t-\terror\tBase script res://b.pet could not be compiled.\t\n");
}

TEST_CASE("a script's references and node paths are rendered at their places in its text, and those in a scene without places") {
	using Kind = compiler::DeclId::Kind;
	// Offsets 19 "f", 37 "s :=", 48 "print", 54 "s)"; é is 2 bytes, one column.
	const std::string source = "extends Node\n\nfunc f() -> void:\n\tvar s := \"\xC3\xA9\"\n\tprint(s)\n";
	FakeProject project;
	project.sources["res://b.pet"] = "ab\ncd";
	compiler::Reference declared;
	declared.target = { Kind::Local, "res://a.pet", "37" };
	declared.declares = compiler::SymbolKind::Local;
	declared.type = "String";
	declared.begin = 37;
	declared.end = 38;
	compiler::Reference used;
	used.target = declared.target;
	used.begin = 54;
	used.end = 55;
	compiler::Reference print;
	print.target = { Kind::Engine, "@GlobalScope", "print" };
	print.begin = 48;
	print.end = 53;
	compiler::Reference method;
	method.target = { Kind::Script, "res://a.pet", "f" };
	method.declares = compiler::SymbolKind::Method;
	method.overrides = compiler::DeclId{ Kind::Engine, "Node", "_ready" };
	method.begin = 19;
	method.end = 20;
	// A local of another file, at offset 3 of its text.
	compiler::Reference elsewhere;
	elsewhere.target = { Kind::Local, "res://b.pet", "3" };
	elsewhere.begin = 54;
	elsewhere.end = 55;
	compiler::Reference connected;
	connected.target = method.target;
	connected.scene = "res://a.tscn";
	connected.node = ".";
	connected.connection = { "timeout", "Timer", ".", "f" };
	compiler::Reference named;
	named.target = { Kind::Script, "res://a.pet", "frame" };
	named.scene = "res://a.tscn";
	named.node = "Sprite";
	named.resource = "res://a.tscn::Animation_1";
	named.property = "tracks/0/path";
	named.named.from = ".";
	named.named.animation = "idle";
	named.named.node = "Sprite";
	named.named.name = "frame";
	named.value_path = { 1, 3 };
	compiler::NodePathWalk walk;
	walk.begin = 48;
	walk.end = 53;
	walk.text = "Timer";
	walk.scene = "res://a.tscn";
	walk.from = { ".", { { "res://inner.tscn", "." }, { "res://a.tscn", "Inner" } } };
	walk.to = { "Timer", { { "res://a.tscn", "." } } };
	compiler::CompileResult compiled;
	// With an error, so without a module.
	compiled.errors.emplace_back();
	compiled.references = { declared, used, print, method, elsewhere, connected, named };
	compiled.node_paths = { walk };
	std::vector<Record> records;
	compare::add_compiled_records("res://a.pet", source, compiled, project, records);
	const auto reference = [](const std::string &p_file, const std::vector<std::string> &p_fields) { return line(RecordKind::Reference, p_file, p_fields); };
	CHECK(lines(records) == reference("res://a.pet", { "4:6", "4:7", "compile", "Local|res://a.pet|4:6", "Local", "-", "String", "", "", "", "", "", "", "" }) + reference("res://a.pet", { "5:8", "5:9", "compile", "Local|res://a.pet|4:6", "-", "-", "", "", "", "", "", "", "", "" }) + reference("res://a.pet", { "5:2", "5:7", "compile", "Engine|@GlobalScope|print", "-", "-", "", "", "", "", "", "", "", "" }) + reference("res://a.pet", { "3:6", "3:7", "compile", "Script|res://a.pet|f", "Method", "Engine|Node|_ready", "", "", "", "", "", "", "", "" }) + reference("res://a.pet", { "5:8", "5:9", "compile", "Local|res://b.pet|2:1", "-", "-", "", "", "", "", "", "", "", "" }) + reference("res://a.pet", { "-", "-", "compile", "Script|res://a.pet|f", "-", "-", "", "res://a.tscn", ".", "", "", "timeout|Timer|.|f", "", "" }) + reference("res://a.pet", { "-", "-", "compile", "Script|res://a.pet|frame", "-", "-", "", "res://a.tscn", "Sprite", "res://a.tscn::Animation_1", "tracks/0/path", "", ".|idle|Sprite|frame|property", "1,3" }) + line(RecordKind::NodePath, "res://a.pet", { "5:2", "5:7", "Timer", "res://a.tscn", ".;res://inner.tscn@.;res://a.tscn@Inner", "Timer;res://a.tscn@." }));

	compiler::CompileResult checked;
	checked.references = { connected, named };
	records.clear();
	compare::add_scene_records("res://a.tscn", checked, project, records);
	CHECK(lines(records) == reference("res://a.tscn", { "-", "-", "scene:res://a.tscn", "Script|res://a.pet|f", "-", "-", "", "res://a.tscn", ".", "", "", "timeout|Timer|.|f", "", "" }) + reference("res://a.tscn", { "-", "-", "scene:res://a.tscn", "Script|res://a.pet|frame", "-", "-", "", "res://a.tscn", "Sprite", "res://a.tscn::Animation_1", "tracks/0/path", "", ".|idle|Sprite|frame|property", "1,3" }));
}

TEST_CASE("a module is rendered class by class: a function by its flags and signature, the lambdas by their count") {
	bytecode::TypeDesc void_type;
	bytecode::TypeDesc int_type;
	int_type.value = bytecode::ValueType::Int;
	bytecode::Function fire;
	fire.name = "fire";
	fire.is_async = true;
	fire.is_pub = true;
	fire.params = { { "power", 1 }, { "times", 1 } };
	fire.defaults = { -1 };
	fire.result.type = 1;
	fire.base_signature = "1s|v2|v2->v2";
	bytecode::Function lambda;
	lambda.name = "@lambda";
	lambda.is_lambda = true;
	bytecode::Function hit;
	hit.name = "hit";
	hit.is_static = true;
	hit.is_vararg = true;
	hit.is_override = true;
	hit.is_abstract = true;
	hit.is_inherited = true;
	bytecode::Module shot;
	shot.name = "Shot";
	shot.base_script = "res://player.pet::Base";
	shot.is_abstract = true;
	shot.types = { void_type };
	shot.functions = { hit };
	bytecode::Module player;
	player.global_name = "Player";
	player.base_class = "Node2D";
	player.is_tool = true;
	player.types = { void_type, int_type };
	player.functions = { fire, lambda, lambda };
	player.inner_classes = { shot };
	std::vector<Record> records;
	compare::add_module_records("res://player.pet", player, records);
	// A type by bytecode::type_key(): "v" and the ValueType, Int being 2.
	const auto module = [](const std::vector<std::string> &p_fields) { return line(RecordKind::Module, "res://player.pet", p_fields); };
	CHECK(lines(records) == module({ "res://player.pet", "class", "Player", "Node2D", "", "true", "false" }) + module({ "res://player.pet", "function fire", "async,pub", "power:v2,times:v2", "v2", "1", "1s|v2|v2->v2" }) + module({ "res://player.pet", "lambdas", "2" }) + module({ "res://player.pet::Shot", "class", "", "", "res://player.pet::Base", "false", "true" }) + module({ "res://player.pet::Shot", "function hit", "static,vararg,override,abstract,inherited", "", "v0", "0", "" }) + module({ "res://player.pet::Shot", "lambdas", "0" }));

	// verify() of a module that compiled, and of one that it refuses
	// (src/bytecode/verify.cpp:1425-1427).
	compiler::CompileResult result = compiler::compile("extends Node\n", fake_engine());
	REQUIRE(result.errors.empty());
	CHECK(lines({ compare::verify_record("res://a.pet", result.module) }) == "verify\tres://a.pet\tok\n");
	result.module.inner_classes.emplace_back();
	CHECK(lines({ compare::verify_record("res://a.pet", result.module) }) == "verify\tres://a.pet\tfail\tan inner class without a name\n");
}

TEST_CASE("the old pipeline gives on a snapshot the records that the facade gives on the project it was written from") {
	const FakeProject project = everything();
	const std::unique_ptr<compare::SnapshotDir> snapshot = snapshot_of(project, "facade");
	const compare::Observations run = old_run(*snapshot);
	CHECK(run.pipeline == "old");
	CHECK(run.snapshot == snapshot->dir());
	CHECK(run.kinds.size() == 6);
	CHECK(lines(run.records) == lines(direct_records(project)));
	for (const RecordKind kind : { RecordKind::Summary, RecordKind::Diagnostic, RecordKind::Reference, RecordKind::NodePath, RecordKind::Module, RecordKind::Verify }) {
		CHECK_MESSAGE(!of_kind(run.records, kind).empty(), compare::kind_name(kind));
	}
	const std::vector<Record> summary = of_kind(run.records, RecordKind::Summary);
	REQUIRE(summary.size() == 1);
	CHECK(std::vector<std::string>(summary[0].fields.begin(), summary[0].fields.begin() + 3) == std::vector<std::string>{ "scripts=7", "scenes=2", "resources=1" });

	// Only the kinds asked for.
	compare::Observations diagnostics;
	compare::RunOptions options;
	options.kinds = { RecordKind::Summary, RecordKind::Diagnostic };
	CHECK(compare::make_old_pipeline()->run(*snapshot, options, diagnostics));
	diagnostics.sort();
	CHECK(diagnostics.kinds == options.kinds);
	std::vector<Record> expected = of_kind(run.records, RecordKind::Summary);
	const std::vector<Record> printed = of_kind(run.records, RecordKind::Diagnostic);
	expected.insert(expected.end(), printed.begin(), printed.end());
	CHECK(lines(diagnostics.records) == lines(expected));
}

TEST_CASE("the old pipeline gives the same records twice on a snapshot, and on this one in a shuffled order too") {
	const std::unique_ptr<compare::SnapshotDir> snapshot = snapshot_of(everything(), "twice");
	const compare::Observations first = old_run(*snapshot);
	const compare::Observations second = old_run(*snapshot);
	CHECK(lines(second.records) == lines(first.records));
	CHECK(second.notes == first.notes);
	const compare::Observations shuffled = old_run(*snapshot, 3);
	CHECK(shuffled.seed == 3);
	CHECK(lines(shuffled.records) == lines(first.records));
}

TEST_CASE("a script whose base script has errors gets the load error the editor gives it") {
	// Its own check reads only the base's declarations, which have no error.
	FakeProject project;
	project.add_script("res://base.pet", "extends Node\n\nfunc f() -> void:\n\tvar x: int = \"text\"\n");
	project.add_script("res://derived.pet", "extends \"res://base.pet\"\n");
	const compare::Observations run = old_run(*snapshot_of(project, "base"));
	std::vector<Record> derived;
	for (const Record &record : of_kind(run.records, RecordKind::Diagnostic)) {
		if (record.file == "res://derived.pet") {
			derived.push_back(record);
		}
	}
	// src/adapter/editor/script_compiler.cpp:147, printed without a line.
	const compare::DiagnosticFields load_error{ "-", "error", "Base script res://base.pet could not be compiled.", "" };
	CHECK(lines(derived) == lines({ compare::diagnostic_record("res://derived.pet", load_error) }));
	CHECK(lines(of_kind(run.records, RecordKind::Summary)) == lines({ compare::summary_record(2, 0, 0, 2) }));
}

TEST_CASE("the old pipeline does not run on a snapshot that another build of the compiler exported") {
	const std::string dir = compare::testing::scratch_dir("old-pipeline-other-compiler");
	std::string error;
	REQUIRE_MESSAGE(compare::testing::write_fake_snapshot(everything(), dir, error), error);
	const std::string path = dir + "/" + snapshot_io::MANIFEST_FILE;
	snapshot_io::JsonValue value;
	REQUIRE_MESSAGE(snapshot_io::parse_json(snapshot_io::read_file(path).value_or(std::string()), value, error), error);
	snapshot_io::Manifest manifest;
	snapshot_io::JsonErrors errors;
	REQUIRE_MESSAGE(snapshot_io::read_manifest(value, manifest, errors), joined(errors.messages));
	CHECK(manifest.compiler_id == compiler::compiler_id());
	manifest.compiler_id ^= 1;
	REQUIRE_MESSAGE(snapshot_io::write_file(path, snapshot_io::write_manifest(manifest), error), error);
	const std::unique_ptr<compare::SnapshotDir> snapshot = compare::SnapshotDir::open(dir, error);
	REQUIRE_MESSAGE(snapshot != nullptr, error);

	compare::Observations run;
	CHECK_FALSE(compare::make_old_pipeline()->run(*snapshot, compare::RunOptions(), run));
	CHECK(run.records.empty());
	REQUIRE(run.notes.size() == 1);
	CHECK(contains(run.notes[0], "not run"));
}

TEST_CASE("the editor's check becomes its summary and a record for each line pet check printed, with the line and column it printed") {
	const std::string dir = compare::testing::scratch_dir("godot-observations");
	std::string error;
	REQUIRE_MESSAGE(compare::testing::write_fake_snapshot(FakeProject(), dir, error), error);
	// Written as the exporter writes what build_project(false, true) reports
	// (tests/compare/format.md §2): a compile error and a warning, a load
	// error the adapter made, without a line, an error of a scene's check in
	// the script it is in, and one with a line and no column.
	const std::string check = R"({"diagnostics": [
{"file": "res://a.pet", "begin": 40, "end": 49, "line": 4, "column": 8, "severity": "error", "warning": "", "message": "Identifier \"missing\" is not declared.", "scene": "", "node": "", "runs": false},
{"file": "res://a.pet", "begin": 60, "end": 61, "line": 6, "column": 6, "severity": "warning", "warning": "unused_variable", "message": "unused", "scene": "", "node": "", "runs": false},
{"file": "res://b.pet", "begin": 0, "end": 0, "line": 0, "column": 0, "severity": "error", "warning": "", "message": "Base script res://a.pet could not be compiled.", "scene": "", "node": "", "runs": false},
{"file": "res://a.pet", "begin": 0, "end": 7, "line": 1, "column": 1, "severity": "error", "warning": "", "message": "res://main.tscn: the signal \"timeout\" of Timer is connected to _on_missing(), which this class does not declare.", "scene": "res://main.tscn", "node": ".", "runs": false},
{"file": "res://c.pet", "begin": 9, "end": 9, "line": 2, "column": 0, "severity": "hint", "warning": "unused_ignore", "message": "ignores nothing", "scene": "", "node": "", "runs": false}
], "failed": 3, "resources": 0, "scenes": 1, "scripts": 3})";
	REQUIRE_MESSAGE(snapshot_io::write_file(dir + "/" + snapshot_io::CHECK_FILE, check, error), error);
	const std::unique_ptr<compare::SnapshotDir> snapshot = compare::SnapshotDir::open(dir, error);
	REQUIRE_MESSAGE(snapshot != nullptr, error);

	compare::Observations godot;
	CHECK_MESSAGE(compare::godot_observations(*snapshot, godot, error), error);
	CHECK(godot.pipeline == "godot");
	CHECK(godot.kinds == std::set<RecordKind>{ RecordKind::Summary, RecordKind::Diagnostic });
	godot.sort();
	std::vector<Record> expected = {
		compare::summary_record(3, 1, 0, 3),
		compare::diagnostic_record("res://a.pet", { "4:8", "error", "Identifier \"missing\" is not declared.", "" }),
		compare::diagnostic_record("res://a.pet", { "6:6", "warning", "unused", "unused_variable" }),
		compare::diagnostic_record("res://b.pet", { "-", "error", "Base script res://a.pet could not be compiled.", "" }),
		compare::diagnostic_record("res://a.pet", { "1:1", "error", "res://main.tscn: the signal \"timeout\" of Timer is connected to _on_missing(), which this class does not declare.", "" }),
		compare::diagnostic_record("res://c.pet", { "2", "hint", "ignores nothing", "unused_ignore" }),
	};
	std::sort(expected.begin(), expected.end());
	CHECK(lines(godot.records) == lines(expected));
}

TEST_CASE("a shuffled order is Fisher-Yates driven by splitmix64 from the seed, the same on every platform") {
	// Computed apart with splitmix64 as Vigna's splitmix64.c, whose first
	// output from seed 0 is 0xE220A8397B1DCDAF.
	const std::vector<std::string> items = { "a", "b", "c", "d", "e", "f", "g", "h" };
	const auto order = [&](uint64_t p_seed) {
		std::string text;
		for (const std::string &item : compare::shuffled(items, p_seed)) {
			text += item;
		}
		return text;
	};
	CHECK(order(1) == "edchfgab");
	CHECK(order(2) == "fchebdag");
	CHECK(order(3) == "habecgdf");
	CHECK(order(18446744073709551615ull) == "hdfecgba");
	// Two items swap when the first output is even: 0xE220A8397B1DCDAF from
	// seed 0 is odd, so the last item swaps with itself.
	CHECK(compare::shuffled({ "a", "b" }, 0) == std::vector<std::string>{ "a", "b" });
	CHECK(compare::shuffled({ "a", "b" }, 2) == std::vector<std::string>{ "b", "a" });
	CHECK(compare::shuffled({}, 1).empty());
}
