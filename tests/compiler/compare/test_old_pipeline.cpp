#include "adapter/editor/snapshot_format.h"
#include "adapter/editor/snapshot_json.h"
#include "compare/observations.h"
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

compare::DiagnosticFields diagnostic_fields(const compiler::Diagnostic &p_diagnostic) {
	const char *const SEVERITIES[] = { "error", "warning", "hint" };
	compare::DiagnosticFields fields;
	if (p_diagnostic.line > 0) {
		fields.start = std::to_string(p_diagnostic.line) + (p_diagnostic.column > 0 ? ":" + std::to_string(p_diagnostic.column) : std::string());
	}
	fields.severity = SEVERITIES[size_t(p_diagnostic.severity)];
	fields.message = p_diagnostic.message;
	fields.warning = p_diagnostic.warning;
	return fields;
}

std::string target(const compiler::DeclId &p_id, const std::string *p_text) {
	const char *const KINDS[] = { "Script", "Foreign", "Engine", "Language", "Local", "Node", "Autoload", "Unresolved" };
	const bool local = p_id.kind == compiler::DeclId::Kind::Local;
	return std::string(KINDS[size_t(p_id.kind)]) + "|" + p_id.scope + "|" + (local ? compare::position(p_text ? *p_text : std::string(), p_id.local_offset()) : p_id.name);
}

void add_references(const std::string &p_file, const std::string &p_via, const compiler::CompileResult &p_result, const std::string *p_text, std::vector<Record> &r_records) {
	const char *const DECLARES[] = { "Class", "Constant", "Property", "Method", "Signal", "Enum", "Local", "LocalConstant" };
	for (const compiler::Reference &reference : p_result.references) {
		compare::ReferenceFields fields;
		if (p_text && reference.scene.empty()) {
			fields.start = compare::position(*p_text, reference.begin);
			fields.end = compare::position(*p_text, reference.end);
		}
		fields.via = p_via;
		fields.target = target(reference.target, p_text);
		if (reference.declares) {
			fields.declares = DECLARES[size_t(*reference.declares)];
		}
		if (reference.overrides) {
			fields.overrides = target(*reference.overrides, p_text);
		}
		fields.type = reference.type;
		fields.scene = reference.scene;
		fields.node = reference.node;
		fields.resource = reference.resource;
		fields.property = reference.property;
		const compiler::SceneConnection &connection = reference.connection;
		if (!connection.signal.empty() || !connection.source.empty() || !connection.target.empty() || !connection.method.empty()) {
			fields.connection = connection.signal + "|" + connection.source + "|" + connection.target + "|" + connection.method;
		}
		const compiler::SceneNamedMember &named = reference.named;
		if (!named.from.empty() || !named.animation.empty() || !named.node.empty() || !named.name.empty()) {
			fields.named = named.from + "|" + named.animation + "|" + named.node + "|" + named.name + "|" + (named.method ? "method" : "property");
		}
		for (const int index : reference.value_path) {
			fields.value_path += (fields.value_path.empty() ? "" : ",") + std::to_string(index);
		}
		r_records.push_back(compare::reference_record(p_file, fields));
	}
}

std::string walked(const compiler::NodePathWalk::Node &p_node) {
	std::string text = p_node.path;
	for (const auto &[scene, path] : p_node.scenes) {
		text += ";" + scene + "@" + path;
	}
	return text;
}

// The records of tests/compare/format.md §6 for `p_project` without a
// snapshot: each script of this language compiled alone by the facade on the
// project itself, then the scenes checked together as the build checks them.
// A script here fails to load only when verify() refuses it.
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
			records.push_back(compare::diagnostic_record(path, diagnostic_fields(each)));
		}
		add_references(path, "compile", result, &source, records);
		for (const compiler::NodePathWalk &walk : result.node_paths) {
			records.push_back(compare::node_path_record(path, { compare::position(source, walk.begin), compare::position(source, walk.end), walk.text, walk.scene, walked(walk.from), walked(walk.to) }));
		}
		if (result.errors.empty()) {
			compare::add_module_records(path, result.module, records);
			records.push_back(compare::verify_record(path, result.module));
		}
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
			records.push_back(compare::diagnostic_record(error.file, diagnostic_fields(error)));
		}
		add_references(scenes[i], "scene:" + scenes[i], *results[i], nullptr, records);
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
	CHECK(compare::shuffled({ "a", "b" }, 0) == std::vector<std::string>{ "b", "a" });
	CHECK(compare::shuffled({}, 1).empty());
}
