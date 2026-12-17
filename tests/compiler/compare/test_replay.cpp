#include "adapter/editor/snapshot_facts.h"
#include "adapter/editor/snapshot_format.h"
#include "adapter/editor/snapshot_json.h"
#include "compare/replay.h"
#include "compare/snapshot_dir.h"
#include "compare/test_support.h"
#include "compiler/analysis.h"
#include "compiler/workspace.h"
#include "doctest.h"
#include "helpers.h"

#include <algorithm>
#include <map>
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <utility>
#include <vector>

using namespace petrichor;
using namespace petrichor::tests;

// Opening a snapshot's directory, and the old compiler's ProjectApi and
// EngineApi replayed from it (tests/compare/format.md §1, §4): the replay
// answers as the project and the engine that the snapshot was written from.

namespace {

using compiler::EngineMethod;
using compiler::EngineProperty;
using compiler::Scene;
using compiler::SceneValue;
using compiler::Type;
using compiler::TypeKind;

// Every field of an answer, which == does not compare for a Type
// (compiler/types.h:141).
template <typename T>
std::string encoded(const T &p_value) {
	snapshot_io::JsonWriter writer;
	snapshot_io::write_value(writer, p_value);
	return writer.take();
}

template <typename T>
std::string encoded(const std::optional<T> &p_value) {
	return p_value ? encoded(*p_value) : std::string("none");
}

std::vector<std::string> sorted(std::vector<std::string> p_names) {
	std::sort(p_names.begin(), p_names.end());
	return p_names;
}

// A project written as the editor's exporter writes one, with fake_engine(),
// and read back through its directory.
struct Replayed {
	std::unique_ptr<compare::SnapshotDir> snapshot;
	std::unique_ptr<compare::ReplayProject> project;
	std::unique_ptr<compare::ReplayEngine> engine;
};

Replayed replayed(const FakeProject &p_project, const std::string &p_name) {
	Replayed result;
	const std::string dir = compare::testing::scratch_dir("replay-" + p_name);
	std::string error;
	REQUIRE_MESSAGE(compare::testing::write_fake_snapshot(p_project, dir, error), error);
	result.snapshot = compare::SnapshotDir::open(dir, error);
	REQUIRE_MESSAGE(result.snapshot != nullptr, error);
	const std::shared_ptr<snapshot_io::ProjectFacts> project = std::make_shared<snapshot_io::ProjectFacts>();
	const std::shared_ptr<snapshot_io::EngineFacts> engine = std::make_shared<snapshot_io::EngineFacts>();
	snapshot_io::JsonErrors errors;
	REQUIRE_MESSAGE(result.snapshot->project_facts(*project, errors), joined(errors.messages));
	REQUIRE_MESSAGE(result.snapshot->engine_facts(*engine, errors), joined(errors.messages));
	result.project = std::make_unique<compare::ReplayProject>(project);
	result.engine = std::make_unique<compare::ReplayEngine>(engine);
	return result;
}

// M2's project: a script on a node of hud.tscn reaches a node of bar.tscn,
// which hud.tscn instances.
FakeProject instancing_project() {
	FakeProject project;
	Scene hud;
	hud.path = "res://hud.tscn";
	hud.nodes = { { ".", "Control", "res://hud.pet" }, { "Other", "Node", "res://other.pet" }, { "Bar", "Control", "", true, "", false, {}, "res://bar.tscn" } };
	Scene bar;
	bar.path = "res://bar.tscn";
	bar.nodes = { { ".", "Control", "" }, { "Fill", "Label", "" } };
	project.scenes = { hud, bar };
	project.add_script("res://hud.pet", "extends Control\n\nfunc f():\n\t$Bar/Fill.text = \"a\"\n");
	project.add_script("res://other.pet", "extends Node\n\nfunc g():\n\t$\"../Bar/Fill\".text = \"b\"\n");
	return project;
}

// M5's project: an autoload of a GDScript class and one of this language.
FakeProject autoload_project() {
	FakeProject project;
	project.sources["res://export_manager.gd"] = "extends Node\nclass_name ExportManager\n";
	compiler::ForeignClass manager;
	manager.name = "ExportManager";
	manager.native = "Node";
	project.foreign["res://export_manager.gd"] = manager;
	project.global_classes["ExportManager"] = "res://export_manager.gd";
	project.autoloads["Export"] = "res://export_manager.gd";
	project.add_script("res://manager.pet", "class_name Manager\nextends Node\n", "Manager");
	project.autoloads["Mgr"] = "res://manager.pet";
	return project;
}

SceneValue integer(int64_t p_value) {
	SceneValue value{ "int" };
	value.integer = p_value;
	return value;
}

// Resource files, uids, dependencies, a scene that a file embeds, an inherited
// scene, a GDScript class with members and one the engine fails to load, and
// values with every field set.
FakeProject resource_project() {
	FakeProject project;
	project.add_script("res://weapon.pet", "class_name Weapon\nextends Resource\n@export pub var damage := 1\n", "Weapon");
	project.add_script("res://level.pet", "extends Node3D\n\nconst RIFLE = preload(\"res://rifle.tres\")\n");
	project.sources["res://meter.gd"] = "extends Control\nclass_name Meter\n\nsignal filled(amount: float)\nconst MAX = 10\nvar level := 0\n\nfunc fill(amount: float) -> void:\n\tpass\n";
	project.sources["res://broken.gd"] = "extends Label\n\nfunc (\n";

	compiler::ForeignClass meter;
	meter.native = "Control";
	EngineMethod fill;
	fill.name = "fill";
	fill.owner = "res://meter.gd";
	fill.params = { { "amount", Type::of(TypeKind::Float), "1.0" } };
	fill.default_count = 1;
	fill.return_type = Type::of(TypeKind::Void);
	meter.methods = { fill };
	EngineMethod filled = fill;
	filled.name = "filled";
	filled.default_count = 0;
	filled.params[0].default_value.clear();
	meter.signals = { filled };
	meter.properties = { { "level", Type::of(TypeKind::Int), true, "res://meter.gd" } };
	meter.constants = { { "MAX", Type::of(TypeKind::Int), false, "res://meter.gd" } };
	project.foreign["res://meter.gd"] = meter;
	project.global_classes["Meter"] = "res://meter.gd";
	project.autoloads["Gauge"] = "res://meter.gd";
	compiler::ForeignClass broken;
	broken.native = "Label";
	project.foreign["res://broken.gd"] = broken;
	project.unloadable.insert("res://broken.gd");

	project.resources["res://icon.png"] = { "CompressedTexture2D", "" };
	project.resources["res://rifle.tres"] = { "Resource", "Weapon" };
	project.uids["uid://b4icon"] = "res://icon.png";
	project.uids["uid://c7level"] = "res://level.tscn";
	project.loads["res://level.tscn"] = { "res://level.pet", "res://enemy.tscn", "res://icon.png" };
	project.loads["res://rifle.tres"] = { "res://weapon.pet" };

	Scene enemy;
	enemy.path = "res://enemy.tscn";
	enemy.nodes = { { ".", "Node3D", "" }, { "Meter", "Control", "res://meter.gd", false, "", true } };
	Scene boss;
	boss.path = "res://boss.tscn";
	boss.base = enemy.path;
	boss.nodes = enemy.nodes;
	SceneValue path{ "NodePath" };
	path.text = "Enemy";
	path.to_nodes = true;
	SceneValue scenes{ "Array" };
	scenes.typed = { { "Object", "PackedScene" } };
	scenes.items = { { "Object", "PackedScene", "", 0, false, "", {}, "res://enemy.tscn" } };
	SceneValue speed{ "float" };
	speed.integer = 2;
	speed.whole = true;
	Scene level;
	level.path = "res://level.tscn";
	level.nodes = { { ".", "Node3D", "res://level.pet" }, { "Enemy", "Node3D", "", true, "res://level.pet", false, {}, "res://enemy.tscn" }, { "AnimationPlayer", "AnimationPlayer", "" } };
	level.nodes[0].properties = { { "target", path }, { "waves", scenes }, { "speed", speed } };
	level.connections = { { "ready", "Enemy", ".", "_on_enemy_ready", { integer(3) }, 1, "res://level.tscn" } };
	level.named_members = { { "AnimationPlayer", "hit", "..", "speed", false, { { "res://level.tscn::Animation_a1", 2, 1 } } } };
	level.resources = { { "res://level.tscn::Resource_w1", "res://weapon.pet", { { "damage", integer(3) } } } };
	Scene embedded;
	embedded.path = "res://level.tscn::PackedScene_x1";
	embedded.nodes = { { ".", "Node", "" } };
	Scene rifle;
	rifle.path = "res://rifle.tres";
	rifle.resources = { { rifle.path, "res://weapon.pet", { { "damage", integer(7) } }, true } };
	project.scenes = { enemy, boss, level, embedded, rifle };

	project.files = { "res://boss.tscn", "res://broken.gd", "res://enemy.tscn", "res://icon.png", "res://level.pet", "res://level.tscn", "res://meter.gd", "res://rifle.tres", "res://weapon.pet" };
	project.actions = { "jump", "fire" };
	project.main = level.path;
	return project;
}

bool has(const std::vector<std::string> &p_list, const std::string &p_item) {
	return std::find(p_list.begin(), p_list.end(), p_item) != p_list.end();
}

// Each method of the replay on each key of the snapshot's domain answers as
// the project did, and the domain has every key whose answer is not empty.
void check_same_answers(const FakeProject &p_project, const compare::ReplayProject &p_replay) {
	const snapshot_io::ProjectDomain domain = compare::testing::domain_of(p_project);
	for (const Scene &scene : p_project.scenes) {
		CHECK_MESSAGE((has(domain.files, scene.path) || has(domain.embedded_scenes, scene.path)), scene.path);
	}
	for (const auto &entry : p_project.resources) {
		CHECK_MESSAGE(has(domain.files, entry.first), entry.first);
	}
	for (const auto &entry : p_project.loads) {
		CHECK_MESSAGE(has(domain.files, entry.first), entry.first);
	}
	for (const auto &entry : p_project.sources) {
		CHECK_MESSAGE(has(domain.scripts, entry.first), entry.first);
	}
	for (const auto &entry : p_project.foreign) {
		CHECK_MESSAGE((has(domain.scripts, entry.first) && has(domain.foreign_scripts, entry.first)), entry.first);
	}
	for (const auto &entry : p_project.uids) {
		CHECK_MESSAGE(has(domain.uids, entry.first), entry.first);
	}
	for (const auto &entry : p_project.autoloads) {
		CHECK_MESSAGE(has(domain.autoloads, entry.first), entry.first);
	}

	CHECK(p_replay.scene_paths() == p_project.scene_paths());
	CHECK(p_replay.main_scene() == p_project.main_scene());
	CHECK(p_replay.global_class_paths() == p_project.global_class_paths());
	CHECK(p_replay.autoload_names() == p_project.autoload_names());
	CHECK(p_replay.resource_files() == p_project.resource_files());
	CHECK(p_replay.input_actions() == p_project.input_actions());
	CHECK(p_replay.script_paths() == p_project.script_paths());
	for (const std::vector<std::string> *paths : { &domain.files, &domain.embedded_scenes }) {
		for (const std::string &path : *paths) {
			CHECK_MESSAGE(encoded(p_replay.scene(path)) == encoded(p_project.scene(path)), path);
		}
	}
	for (const std::string &path : domain.files) {
		CHECK_MESSAGE(encoded(p_replay.resource(path)) == encoded(p_project.resource(path)), path);
		CHECK_MESSAGE(p_replay.dependencies(path) == p_project.dependencies(path), path);
	}
	for (const std::string &path : domain.scripts) {
		CHECK_MESSAGE(p_replay.script_source(path) == p_project.script_source(path), path);
		CHECK_MESSAGE(encoded(p_replay.foreign_class(path, false)) == encoded(p_project.foreign_class(path, false)), path);
	}
	for (const std::string &path : domain.foreign_scripts) {
		CHECK_MESSAGE(encoded(p_replay.foreign_class(path, true)) == encoded(p_project.foreign_class(path, true)), path);
	}
	for (const std::string &uid : domain.uids) {
		CHECK_MESSAGE(p_replay.uid_path(uid) == p_project.uid_path(uid), uid);
	}
	for (const std::string &name : domain.autoloads) {
		CHECK_MESSAGE(p_replay.autoload_path(name) == p_project.autoload_path(name), name);
	}
	for (const auto &entry : p_project.global_classes) {
		CHECK_MESSAGE(p_replay.global_class_path(entry.first) == p_project.global_class_path(entry.first), entry.first);
	}
	CHECK(p_replay.misses().total() == 0);
}

} // namespace

TEST_CASE("a snapshot's directory opens by its manifest, and not with another format or a manifest it cannot read") {
	const FakeProject project = instancing_project();
	const std::string dir = compare::testing::scratch_dir("replay-open");
	std::string error;
	REQUIRE_MESSAGE(compare::testing::write_fake_snapshot(project, dir, error), error);
	const std::unique_ptr<compare::SnapshotDir> snapshot = compare::SnapshotDir::open(dir, error);
	REQUIRE_MESSAGE(snapshot != nullptr, error);
	CHECK(snapshot->dir() == dir);
	CHECK(snapshot->manifest().pet_order == std::vector<std::string>{ "res://hud.pet", "res://other.pet" });
	const snapshot_io::SnapshotFile *hud = snapshot->file("res://hud.pet");
	CHECK(hud != nullptr);
	CHECK((hud && hud->copy == snapshot_io::copy_path("res://hud.pet")));
	CHECK(snapshot->bytes("res://hud.pet") == project.script_source("res://hud.pet"));
	CHECK(snapshot->file("res://nowhere.pet") == nullptr);
	CHECK(!snapshot->bytes("res://nowhere.pet"));
	snapshot_io::GodotCheck check;
	snapshot_io::JsonErrors errors;
	CHECK_MESSAGE(snapshot->godot_check(check, errors), joined(errors.messages));
	CHECK(check.diagnostics.empty());
	snapshot_io::JsonValue lists;
	CHECK_MESSAGE(snapshot->document("project_api/lists.json", lists, error), error);
	CHECK(lists.is(snapshot_io::JsonKind::Object));
	CHECK(!snapshot->document("project_api/nowhere.json", lists, error));
	CHECK(contains(error, "project_api/nowhere.json"));

	// Another format is refused by its number, before its fields are read.
	const std::string manifest = dir + "/" + snapshot_io::MANIFEST_FILE;
	REQUIRE_MESSAGE(snapshot_io::write_file(manifest, "{\"format\": 2, \"files\": \"elsewhere\"}", error), error);
	CHECK(compare::SnapshotDir::open(dir, error) == nullptr);
	CHECK(contains(error, "manifest.json: format: is 2"));
	// Without a number, which says how to read the rest.
	REQUIRE_MESSAGE(snapshot_io::write_file(manifest, "{\"build\": \"abc\"}", error), error);
	CHECK(compare::SnapshotDir::open(dir, error) == nullptr);
	CHECK(contains(error, "manifest.json: format: is missing"));
	// A field this reader does not know, which it names.
	std::string unknown = snapshot_io::write_manifest(snapshot->manifest());
	unknown.insert(unknown.rfind('}'), ",\"renamed_field\":1");
	REQUIRE_MESSAGE(snapshot_io::write_file(manifest, unknown, error), error);
	CHECK(compare::SnapshotDir::open(dir, error) == nullptr);
	CHECK(contains(error, "renamed_field"));
	// None at all, as while the exporter still writes.
	const std::string empty = compare::testing::scratch_dir("replay-open-empty");
	CHECK(compare::SnapshotDir::open(empty, error) == nullptr);
	CHECK(contains(error, "manifest.json: not found"));
}

TEST_CASE("the replayed project answers as the project it was written from, and a key outside its domain as a file that is not there") {
	const std::vector<std::pair<std::string, FakeProject>> projects = { { "instancing", instancing_project() }, { "autoload", autoload_project() }, { "resources", resource_project() } };
	for (const auto &entry : projects) {
		INFO(entry.first);
		const Replayed replay = replayed(entry.second, "project-" + entry.first);
		check_same_answers(entry.second, *replay.project);
	}

	const FakeProject project = resource_project();
	const Replayed replay = replayed(project, "project-misses");
	const compare::ReplayProject &again = *replay.project;
	// The domain holds the cases that differ from the empty answer.
	const snapshot_io::ProjectDomain domain = compare::testing::domain_of(project);
	CHECK(has(domain.embedded_scenes, "res://level.tscn::PackedScene_x1"));
	CHECK(has(domain.foreign_scripts, "res://broken.gd"));
	CHECK(!again.foreign_class("res://broken.gd", true));
	CHECK(again.foreign_class("res://broken.gd", false));
	CHECK(again.uid_path("uid://c7level") == "res://level.tscn");
	CHECK(again.dependencies("res://rifle.tres") == std::vector<std::string>{ "res://weapon.pet" });

	// Each as the project answers it.
	CHECK(!again.scene("res://nowhere.tscn"));
	CHECK(!again.scene("res://level.tscn::PackedScene_none"));
	CHECK(!again.resource("res://nowhere.png"));
	CHECK(again.dependencies("res://nowhere.tscn").empty());
	CHECK(again.uid_path("uid://nowhere").empty());
	CHECK(!again.script_source("res://nowhere.pet"));
	CHECK(!again.foreign_class("res://nowhere.gd", false));
	CHECK(!again.foreign_class("res://nowhere.gd", true));
	// A name outside the settings or the class list has no answer to miss.
	CHECK(again.autoload_path("Nowhere").empty());
	CHECK(again.global_class_path("Nowhere").empty());
	const compare::Misses misses = again.misses();
	CHECK(misses.counts == std::map<std::string, uint64_t>{ { "dependencies", 1 }, { "foreign_class", 1 }, { "foreign_class(members)", 1 }, { "resource", 1 }, { "scene", 2 }, { "script_source", 1 }, { "uid_path", 1 } });
	CHECK(misses.total() == 8);
	CHECK(misses.examples.at("scene") == std::vector<std::string>{ "res://nowhere.tscn", "res://level.tscn::PackedScene_none" });
	// Each time asked is counted; a key is an example once, the first 20 kept.
	for (int i = 0; i < 25; i++) {
		again.uid_path("uid://nowhere");
		again.uid_path("uid://nowhere" + std::to_string(i));
	}
	const compare::Misses more = again.misses();
	CHECK(more.counts.at("uid_path") == 51);
	REQUIRE(more.examples.at("uid_path").size() == 20);
	CHECK(more.examples.at("uid_path")[0] == "uid://nowhere");
	CHECK(more.examples.at("uid_path")[19] == "uid://nowhere18");
}

TEST_CASE("the replayed engine answers as the engine it was written from, for a class's own names and those of its parents") {
	const Replayed replay = replayed(FakeProject(), "engine");
	const compiler::EngineApi &engine = fake_engine();
	const compare::ReplayEngine &again = *replay.engine;
	const snapshot_io::EngineDomain domain = compare::testing::domain_of(engine);
	std::set<std::string> names;
	for (const auto &entry : domain.classes) {
		for (const std::vector<std::string> *own : { &entry.second.methods, &entry.second.properties, &entry.second.signals, &entry.second.constants, &entry.second.enums }) {
			names.insert(own->begin(), own->end());
		}
	}
	std::vector<std::string> classes = engine.class_list();
	CHECK(domain.classes.size() == classes.size());
	CHECK(again.class_list() == sorted(classes));
	classes.push_back("Nowhere");
	for (const std::string &cls : classes) {
		INFO(cls);
		CHECK(again.class_exists(cls) == engine.class_exists(cls));
		CHECK(again.parent_class(cls) == engine.parent_class(cls));
		CHECK(again.can_instantiate(cls) == engine.can_instantiate(cls));
		CHECK(again.is_singleton(cls) == engine.is_singleton(cls));
		// For completion, in another order.
		CHECK(sorted(again.member_names(cls)) == sorted(engine.member_names(cls)));
		CHECK(sorted(again.enum_names(cls)) == sorted(engine.enum_names(cls)));
		for (const std::string &name : names) {
			INFO(name);
			CHECK(encoded(again.find_method(cls, name)) == encoded(engine.find_method(cls, name)));
			CHECK(encoded(again.find_property(cls, name)) == encoded(engine.find_property(cls, name)));
			CHECK(encoded(again.find_signal(cls, name)) == encoded(engine.find_signal(cls, name)));
			CHECK(again.find_constant(cls, name) == engine.find_constant(cls, name));
			CHECK(encoded(again.find_enum(cls, name)) == encoded(engine.find_enum(cls, name)));
			CHECK(encoded(again.constant_type(cls, name)) == encoded(engine.constant_type(cls, name)));
		}
	}

	// Up the parents, owned where declared: FileDialog extends Window.
	const std::optional<EngineMethod> parent = again.find_method("Label", "get_parent");
	REQUIRE(parent);
	CHECK(parent->owner == "Node");
	const std::optional<EngineProperty> z_index = again.find_property("Label", "z_index");
	REQUIRE(z_index);
	CHECK(z_index->owner == "CanvasItem");
	const std::optional<EngineMethod> ready = again.find_signal("Label", "ready");
	REQUIRE(ready);
	CHECK(ready->owner == "Node");
	CHECK(again.find_constant("FileDialog", "MODE_MINIMIZED") == 1);
	CHECK(again.constant_type("FileDialog", "MODE_MINIMIZED").name == "Window.Mode");
	const std::optional<Type> mode = again.find_enum("FileDialog", "Mode");
	REQUIRE(mode);
	CHECK(mode->name == "Window.Mode");
	CHECK(again.constant_type("FileDialog", "NOTIFICATION_PREDELETE").kind == TypeKind::Int);
}

namespace {

// What the facade gives res://test.pet of a project, and the checks of the
// project's scenes, each as described() writes it.
std::string compiled(const std::string &p_source, const compiler::ProjectApi &p_project, const compiler::EngineApi &p_engine) {
	compiler::CompileOptions options;
	options.path = "res://test.pet";
	options.project = &p_project;
	std::string text = described(compiler::compile(p_source, p_engine, options));
	compiler::Workspace workspace(p_project);
	compiler::Analysis analysis(p_engine, workspace);
	const compiler::Analysis::Pass pass(analysis);
	for (const std::shared_ptr<const compiler::CompileResult> &checked : analysis.check_scenes(p_project.scene_paths())) {
		text += described(*checked);
	}
	return text;
}

// A script and its project from the tests of scenes and exports, and what the
// facade reports there, which shows that the input reaches what it covers.
struct FacadeInput {
	std::string name;
	FakeProject project;
	std::string source;
	std::string reported;
};

// test_scenes.cpp hud_scene(): main.tscn of the FPS starter kit, cut down.
FakeProject hud_scene() {
	FakeProject project;
	Scene scene;
	scene.path = "res://main.tscn";
	scene.nodes = {
		{ ".", "Node3D", "" },
		{ "Player", "Node3D", "", true },
		{ "HUD", "CanvasLayer", "res://test.pet" },
		{ "HUD/Crosshair", "TextureRect", "" },
		{ "HUD/Health", "Label", "" },
	};
	project.scenes = { scene };
	project.main = scene.path;
	return project;
}

std::string hud_function(const std::string &p_body) {
	return "extends CanvasLayer\n\nfunc f():\n\t" + p_body + "\n";
}

std::vector<FacadeInput> facade_inputs() {
	std::vector<FacadeInput> inputs;

	// test_scenes.cpp: $X by the scene's nodes.
	inputs.push_back({ "hud", hud_scene(), "extends CanvasLayer\n\nfunc _on_health_updated(health: int):\n\t$Health.text = str(health) + \"%\"\n", "" });
	inputs.push_back({ "hud-errors", hud_scene(), hud_function("$Crosshair.text = \"\"\n\tvar n: Node3D = $Health"), "TextureRect has no property \"text\"" });
	{
		FakeProject project = hud_scene();
		project.add_script("res://bar.pet", "extends Control\nclass_name Bar\n\npub func fill(x: float):\n\tpass\n", "Bar");
		project.scenes[0].nodes.push_back({ "HUD/Bar", "Control", "res://bar.pet" });
		inputs.push_back({ "hud-script", project, hud_function("$Bar.fill(0.5)\n\t$Bar.fill(\"full\")"), "Cannot pass a value of type String as float" });
	}
	// A node with a GDScript script, and one that cannot be read.
	{
		FakeProject project = hud_scene();
		compiler::ForeignClass meter;
		meter.native = "Control";
		EngineMethod fill;
		fill.name = "fill";
		fill.owner = "res://meter.gd";
		fill.params = { { "amount", Type::of(TypeKind::Float) } };
		fill.return_type = Type::of(TypeKind::Void);
		meter.methods = { fill };
		project.foreign["res://meter.gd"] = meter;
		project.global_classes["Meter"] = "res://meter.gd";
		project.scenes[0].nodes.push_back({ "HUD/Meter", "Control", "res://meter.gd" });
		project.scenes[0].nodes.push_back({ "HUD/Broken", "Label", "res://broken.gd" });
		inputs.push_back({ "hud-gdscript", project, hud_function("$Meter.fill(0.5)\n\tvar m: Meter = $Meter\n\tvar c: Control = $Meter\n\t$Broken.text = \"\"\n\t$Meter.fill(\"full\")"), "Cannot pass a value of type String as float" });
	}
	// preload() of scenes and other resources, by path and by uid.
	{
		FakeProject project;
		project.add_script("res://objects/impact.pet", "extends Node3D\n\npub func play_shot():\n\tpass\n");
		project.scenes = { { "res://objects/impact.tscn", { { ".", "Node3D", "res://objects/impact.pet" } } }, { "res://objects/platform.tscn", { { ".", "Node3D", "" } } }, { "res://objects/flat.tscn", { { ".", "Node2D", "" } } } };
		project.resources["res://icon.png"] = { "Texture2D", "" };
		project.resources["res://odd.bin"] = { "", "" };
		project.add_script("res://weapon.pet", "class_name Weapon\nextends Resource\n@export pub var damage := 1\n", "Weapon");
		project.resources["res://rifle.tres"] = { "Resource", "Weapon" };
		project.uids["uid://b4icon"] = "res://icon.png";
		const std::string body = "var shot := preload(\"res://objects/impact.tscn\").instantiate()\n\tshot.play_shot()\n"
								 "\tvar s := [preload(\"res://objects/impact.tscn\"), preload(\"res://objects/flat.tscn\")]\n\tvar t: Array[PackedScene[Node]] = s\n"
								 "\tvar p: PackedScene[Node3D] = preload(\"./objects/../objects/platform.tscn\")\n"
								 "\tvar i: Texture2D = preload(\"res://icon.png\")\n\tvar w: int = preload(\"res://rifle.tres\").damage\n\tvar u: Texture2D = preload(\"uid://b4icon\")\n"
								 "\tvar n: Label = preload(\"res://objects/impact.tscn\").instantiate()\n\tvar m := preload(\"res://missing.tscn\")\n"
								 "\tvar o := preload(\"res://odd.bin\")\n\tvar q := preload(\"uid://nope\")\n\tvar g := preload(\"res://missing.gd\")";
		inputs.push_back({ "preload", project, "extends Node\n\nfunc f(path: String):\n\t" + body + "\n", "There is no scene at res://missing.tscn." });
	}
	// load() of a literal path, typed as preload() types it.
	{
		FakeProject project;
		project.add_script("res://objects/impact.pet", "extends Node3D\n\npub func play_shot():\n\tpass\n");
		project.scenes = { { "res://objects/impact.tscn", { { ".", "Node3D", "res://objects/impact.pet" } } } };
		project.resources["res://icon.png"] = { "Texture2D", "" };
		project.resources["res://units/unit.gd"] = { "GDScript", "" };
		inputs.push_back({ "load", project, "extends Node\n\nfunc f(path: String):\n\tload(\"res://objects/impact.tscn\").instantiate().play_shot()\n\tvar t: Texture2D = load(\"icon.png\")\n\tvar s: GDScript = load(\"res://units/unit.gd\")\n\tvar m: PackedScene = load(\"res://missing.tscn\")\n", "Cannot assign a value of type Resource? as PackedScene" });
	}
	// A scene known statically, and the exports its file stores.
	{
		FakeProject project;
		project.add_script("res://battle.pet", "class_name Battle\nextends Node2D\n@export pub var stats: Resource\n@export pub var music: Resource\n@export pub var relics: Node\npub var target: Node\n", "Battle");
		Scene battle{ "res://battle.tscn", { { ".", "Node2D", "res://battle.pet" } } };
		battle.nodes[0].properties = { { "music", SceneValue{ "Object", "Resource" } } };
		project.scenes = { battle };
		inputs.push_back({ "battle", project, "extends Node\nconst BATTLE := preload(\"res://battle.tscn\")\n\nfunc change(scene: PackedScene) -> void:\n\tprint(scene)\n\nfunc f(s: PackedScene[Battle]) -> void:\n\tchange(BATTLE)\n", "res://battle.tscn leaves \"stats\", \"relics\" and \"target\" to instantiate()" });
	}
	// A connection a scene saves, with a bound argument.
	{
		FakeProject project;
		Scene scene{ "res://enemy.tscn", { { ".", "Node3D", "res://test.pet" }, { "Timer", "Timer", "" } } };
		scene.connections = { { "timeout", "Timer", ".", "_on_timer_timeout", { integer(3) } } };
		project.scenes = { scene };
		inputs.push_back({ "connection", project, "extends Node3D\n\npub func _on_timer_timeout():\n\tpass\n", "which passes 1 argument(s); _on_timer_timeout() takes 0." });
	}
	// A signal of another script of this language, which an instanced scene has.
	{
		FakeProject project = hud_scene();
		project.add_script("res://player.pet", "extends Node3D\nsignal health_updated(health: int)\n");
		project.scenes[0].nodes[1].instance_script = "res://player.pet";
		project.scenes[0].connections = { { "health_updated", "Player", "HUD", "_on_health_updated" } };
		inputs.push_back({ "signal", project, "extends CanvasLayer\n\npub func _on_health_updated(health: int):\n\tpass\n", "but that signal is not pub" });
	}
	// The members that animation tracks and synchronized properties name.
	{
		FakeProject project;
		Scene scene{ "res://enemy.tscn", { { ".", "Node2D", "res://test.pet" }, { "AnimationPlayer", "AnimationPlayer", "" }, { "MultiplayerSynchronizer", "MultiplayerSynchronizer", "" } } };
		scene.named_members = {
			{ "AnimationPlayer", "hit", "..", "flash_amount", false },
			{ "AnimationPlayer", "hit", "..", "flash", true },
			{ "MultiplayerSynchronizer", "", "../.", "health", false },
			{ "AnimationPlayer", "hit", "..", "position", false },
			{ "AnimationPlayer", "hit", "..", "queue_free", true },
			{ "AnimationPlayer", "hit", "..", "_process", true },
		};
		project.scenes = { scene };
		inputs.push_back({ "named", project, "extends Node2D\n\nvar flash_amount := 0.0\nvar health := 3\n\nfunc flash():\n\tpass\n\nfunc _process(delta: float):\n\tpass\n", "res://enemy.tscn: the animation \"hit\" of AnimationPlayer animates \"flash_amount\" of the root, which is not pub; the engine finds only pub properties by name." });
	}
	// test_exports.cpp: an export that must be assigned, up the instances
	// from the main scene.
	{
		SceneValue path{ "NodePath" };
		path.text = ".";
		path.to_nodes = true;
		FakeProject project;
		Scene enemy{ "res://enemy.tscn", { { ".", "Node3D", "res://test.pet" } } };
		Scene level{ "res://level.tscn", { { ".", "Node3D", "" }, { "Near", "Node3D", "", true, "res://test.pet" }, { "Far", "Node3D", "", true, "res://test.pet" } } };
		level.nodes[1].instance = level.nodes[2].instance = enemy.path;
		level.nodes[1].properties = { { "player", path } };
		Scene game{ "res://game.tscn", { { ".", "Node", "" }, { "Level", "Node3D", "", true }, { "Level/Far", "", "" } } };
		game.nodes[1].instance = level.path;
		project.scenes = { enemy, level, game };
		project.main = game.path;
		inputs.push_back({ "must-assign", project, "extends Node3D\n@export pub var player: Node3D\n", "res://game.tscn: Level/Far has no value for \"player\"" });
	}
	// What a resource file and a scene's resource store for a class with
	// structs and enums, and an exported scene.
	{
		SceneValue damage{ "String" };
		damage.text = "5";
		SceneValue hit{ "Dictionary" };
		hit.items = { SceneValue{ "String", "", "", 0, false, "damage" }, damage };
		SceneValue order{ "Dictionary" };
		order.items = { SceneValue{ "String", "", "", 0, false, "$variant" }, SceneValue{ "String", "", "", 0, false, "RUN" } };
		SceneValue model{ "Object", "PackedScene" };
		model.path = "res://enemy.tscn";
		FakeProject project;
		project.add_script("res://enemy.pet", "extends Node3D\n\npub var target: Node3D\n");
		Scene enemy{ model.path, { { ".", "Node3D", "res://enemy.pet" } } };
		Scene loadout;
		loadout.path = "res://loadout.tres";
		loadout.resources = { { loadout.path, "res://test.pet", { { "hit", hit }, { "order", order }, { "model", model } } } };
		Scene level{ "res://level.tscn", { { ".", "Node", "" } } };
		level.resources = { { "res://level.tscn::Resource_a1", "res://test.pet", { { "hit", hit }, { "model", model } } } };
		project.scenes = { enemy, loadout, level };
		inputs.push_back({ "resources", project, "class_name Loadout\nextends Resource\n\npub struct Hit:\n\tvar damage: int\n\npub enum Order { WAIT, MOVE(target: Vector3) }\n\n@export pub var hit: Hit?\n@export pub var order := Order.WAIT\n@export pub var model: PackedScene[Node3D]\n", "Loadout.Hit.damage: expected int, found String." });
	}
	// A stored node and resource of classes that stay GDScript.
	{
		FakeProject project;
		compiler::ForeignClass blackboard;
		blackboard.native = "Node";
		project.foreign["res://addons/beehave/blackboard.gd"] = blackboard;
		project.global_classes["Blackboard"] = "res://addons/beehave/blackboard.gd";
		compiler::ForeignClass reference;
		reference.native = "Resource";
		project.foreign["res://card_reference.gd"] = reference;
		project.global_classes["ResourceCardReference"] = "res://card_reference.gd";
		SceneValue path{ "NodePath" };
		path.text = "Blackboard";
		path.to_nodes = true;
		Scene scene{ "res://enemy.tscn", { { ".", "Node", "res://test.pet" }, { "Blackboard", "Node", "res://addons/beehave/blackboard.gd" } } };
		scene.nodes[0].properties = { { "blackboard", path }, { "card", SceneValue{ "Object", "Resource", "res://card_reference.gd" } } };
		project.scenes = { scene };
		inputs.push_back({ "stored-gdscript", project, "extends Node\n\n@export pub var blackboard: Blackboard\n@export pub var card: ResourceCardReference\n", "" });
	}
	// A resource file without values its class must be given.
	{
		FakeProject project;
		project.add_script("res://knife.pet", "extends \"res://test.pet\"\n\nfunc _init():\n\tholder = RefCounted.new()\n");
		Scene knife;
		knife.path = "res://knife.tres";
		knife.resources = { { knife.path, "res://test.pet", {} } };
		Scene sword;
		sword.path = "res://sword.tres";
		sword.resources = { { sword.path, "res://knife.pet", {}, true } };
		project.scenes = { knife, sword };
		inputs.push_back({ "resource-file", project, "extends Resource\n\n@export pub var icon: Texture2D\n@export pub var cost := 1\npub var holder: RefCounted\n", "the resource has no value for \"holder\"" });
	}
	// test_scenes.cpp: a path from the root to an autoload of this language.
	{
		FakeProject project = hud_scene();
		project.autoloads["Music"] = "res://music.pet";
		project.add_script("res://music.pet", "extends Node\n\n\npub func play() -> void:\n\tpass\n");
		inputs.push_back({ "autoload", project, hud_function("$\"/root/Music\".play()\n\tvar n: Label = $\"/root/Music\"\n\tvar m = $\"../Music/Player\""), "Music is an autoload; write Music.get_node(\"Player\")." });
	}
	// M5: an autoload's name and its GDScript class's name as types.
	inputs.push_back({ "autoload-gdscript", autoload_project(), "extends Node\n\nfunc g(e: Export) -> ExportManager:\n\treturn e\n\nfunc f(a: Array[Export]) -> Array[ExportManager]:\n\treturn a\n\nfunc k(m: Mgr) -> Manager:\n\treturn m\n", "" });
	return inputs;
}

} // namespace

TEST_CASE("the facade compiles a script and checks the scenes alike on a project and on its replay") {
	std::vector<FacadeInput> inputs = facade_inputs();
	for (FacadeInput &input : inputs) {
		INFO(input.name);
		input.project.add_script("res://test.pet", input.source);
		const Replayed replay = replayed(input.project, "facade-" + input.name);
		const std::string direct = compiled(input.source, input.project, fake_engine());
		CHECK_MESSAGE(contains(direct, input.reported), direct);
		CHECK(compiled(input.source, *replay.project, *replay.engine) == direct);
	}
}
