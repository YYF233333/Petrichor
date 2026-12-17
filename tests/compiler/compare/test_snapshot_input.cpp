#include "adapter/editor/snapshot_format.h"
#include "adapter/editor/snapshot_json.h"
#include "compare/snapshot_dir.h"
#include "compare/snapshot_input.h"
#include "compare/test_support.h"
#include "compiler/base/fingerprint.h"
#include "compiler/scene/scene_model.h"
#include "compiler/snapshot/engine_api.h"
#include "compiler/snapshot/foreign.h"
#include "doctest.h"

#include <algorithm>
#include <map>
#include <memory>
#include <ostream>
#include <string>
#include <vector>

namespace {

namespace base = petrichor::compiler::base;
namespace compare = petrichor::compare;
namespace scene = petrichor::compiler::scene;
namespace snapshot = petrichor::compiler::snapshot;
namespace snapshot_io = petrichor::snapshot_io;
using snapshot::FileKind;

// One file of the editor's file system, as the manifest lists it. The
// exporter copies the scripts and text scenes and resources
// (tests/compare/format.md §1).
struct Listed {
	std::string path;
	std::string type;
	FileKind kind; // what tests/compare/format.md §5 makes of it
	bool copied = false;
	std::string bytes;
	std::string import_sha256;
};

// The new pipeline reads the bytes as they are: the byte order mark and the
// CRLF stay.
const char *const ENEMY_GD = "\xEF\xBB\xBF# Enemy\r\nclass_name Enemy\r\nextends Node\r\n";

std::vector<Listed> listed_files() {
	return {
		{ "res://a.pet", "PetScript", FileKind::Script, true, "class_name Hero\nextends Node\n", "" },
		{ "res://b.gd", "GDScript", FileKind::GDScript, true, ENEMY_GD, "" },
		{ "res://c.cs", "CSharpScript", FileKind::CSharp, true, "using Godot;\npublic partial class C : Node {}\n", "" },
		// LuaScript derives from Script through ScriptExtension in engine.json.
		{ "res://d.lua", "LuaScript", FileKind::OtherScript, true, "-- extends res://b.gd\n", "" },
		{ "res://e.tscn", "PackedScene", FileKind::TextScene, true, "[gd_scene format=3 uid=\"uid://cb8c3gq0n7xvk\"]\n\n[node name=\"E\" type=\"Node\"]\n", "" },
		{ "res://f.tres", "Resource", FileKind::TextResource, true, "[gd_resource type=\"Resource\" script_class=\"Stats\" format=3]\n\n[resource]\n", "" },
		{ "res://g.scn", "PackedScene", FileKind::BinaryScene, false, "", "" },
		{ "res://h.glb", "PackedScene", FileKind::BinaryScene, false, "", "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef" },
		// A scene saved as .res is a scene: the PackedScene rule comes first.
		{ "res://i.res", "PackedScene", FileKind::BinaryScene, false, "", "" },
		{ "res://j.res", "Resource", FileKind::BinaryResource, false, "", "" },
		// A type the engine's table does not have.
		{ "res://k.png", "CompressedTexture2D", FileKind::Other, false, "", "fedcba9876543210fedcba9876543210fedcba9876543210fedcba9876543210" },
		{ "res://l.gd", "GDScript", FileKind::GDScript, true, "extends Node\nfunc broken(:\n", "" },
		{ "res://m.txt", "", FileKind::Other, false, "", "" },
		// The extension is after the last slash (String::get_extension(),
		// core/string/ustring.cpp:5049-5056, 6b1d992).
		{ "res://notes.tscn/readme", "", FileKind::Other, false, "", "" },
		// The engine's loaders take an extension in any case
		// (core/io/resource_loader.cpp:77, 6b1d992).
		{ "res://Upper.TSCN", "PackedScene", FileKind::TextScene, true, "[gd_scene format=3]\n\n[node name=\"Up\" type=\"Node\"]\n", "" },
	};
}

std::string sha256_of(size_t p_index) {
	return std::string(64, "0123456789abcdef"[p_index % 16]);
}

// FileEntry::content of a file without text (tests/compare/format.md §5).
base::Fingerprint content_of(const std::string &p_sha256, const std::string &p_import_sha256) {
	base::FingerprintBuilder builder;
	builder.add_string(p_sha256);
	builder.add_string(p_import_sha256);
	return builder.finish();
}

std::map<std::string, std::string> documents() {
	return {
		{ "project_api/lists.json", R"json({"scene_paths": ["res://Upper.TSCN", "res://e.tscn"], "main_scene": "res://e.tscn",
"global_class_paths": {"Enemy": "res://b.gd", "Hero": "res://a.pet"}, "autoload_names": ["Music", "Level"],
"input_actions": ["jump", "ui_accept"], "script_paths": ["res://a.pet", "res://b.gd"]})json" },
		{ "project_api/resources.json", R"json({"res://Upper.TSCN": {"type": "PackedScene"}, "res://a.pet": null,
"res://f.tres": {"type": "Resource", "script_class": "Stats"}, "res://g.scn": {"type": "PackedScene"},
"res://k.png": {"type": "CompressedTexture2D"}})json" },
		{ "project_api/uids.json", R"json({"uid://cb8c3gq0n7xvk": "res://e.tscn", "uid://gone": ""})json" },
		{ "project_api/foreign.json", R"json({"res://a.pet": {"plain": {"name": "Hero", "native": "Node"}},
"res://b.gd": {"plain": {"name": "Enemy", "native": "Node"}, "members": {"name": "Enemy", "native": "Node", "members_known": true}},
"res://c.cs": {"plain": null, "members": null},
"res://d.lua": {"plain": {"native": "Node", "base": "res://b.gd"}},
"res://l.gd": {"plain": {"native": "Node"}}})json" },
		{ "inputs/settings.json", R"json({"autoloads": [
{"name": "Music", "path": "res://e.tscn", "singleton": true},
{"name": "Hud", "path": "res://b.gd"},
{"name": "Level", "path": "res://g.scn", "singleton": true}]})json" },
		{ "inputs/global_classes.json", R"json({"classes": [
{"class": "Enemy", "path": "res://b.gd", "language": "GDScript", "base": "Node", "icon": "res://enemy.svg", "is_abstract": false, "is_tool": true},
{"class": "Hero", "path": "res://a.pet", "language": "Petrichor", "base": "Node", "icon": "", "is_abstract": true}]})json" },
		{ "inputs/engine.json", R"json({"classes": [
{"name": "Camera2D", "parent": "Node", "can_instantiate": true,
 "properties": [{"name": "limit_left", "type": {"variant": 2, "usage": 6}, "owner": "Camera2D", "getter": "get_limit", "setter": "set_limit", "index": 0}]},
{"name": "Input", "parent": "Object", "is_singleton": true},
{"name": "LuaScript", "parent": "ScriptExtension", "can_instantiate": true},
{"name": "Node", "parent": "Object", "can_instantiate": true,
 "methods": [
  {"name": "add_child", "owner": "Node", "params": [
    {"name": "node", "type": {"variant": 24, "class_name": "Node", "usage": 6}},
    {"name": "force_readable_name", "type": {"variant": 1, "usage": 6}, "default_value": "false"},
    {"name": "internal", "type": {"variant": 2, "class_name": "Node.InternalMode", "usage": 65542}, "default_value": "0"}],
   "default_count": 2, "return_type": {"usage": 6}, "hash": 3070154285},
  {"name": "_ready", "owner": "Node", "is_virtual": true},
  {"name": "rpc", "owner": "Node", "params": [{"name": "method", "type": {"variant": 21, "usage": 6}}],
   "return_type": {"variant": 2, "class_name": "Error", "usage": 65542}, "is_vararg": true, "hash": 4047867050},
  {"name": "print_orphan_nodes", "owner": "Node", "return_type": {"usage": 6}, "is_static": true, "hash": 3218959716}],
 "properties": [
  {"name": "multiplayer", "type": {"variant": 24, "class_name": "MultiplayerAPI", "hint": 17, "hint_string": "MultiplayerAPI", "usage": 0},
   "owner": "Node", "writable": false, "getter": "get_multiplayer"},
  {"name": "process_mode", "type": {"variant": 2, "class_name": "Node.ProcessMode", "hint": 2, "hint_string": "Inherit,Pausable,When Paused,Always,Disabled", "usage": 65542},
   "owner": "Node", "getter": "get_process_mode", "setter": "set_process_mode"}],
 "signals": [
  {"name": "child_entered_tree", "owner": "Node", "params": [{"name": "node", "type": {"variant": 24, "class_name": "Node", "usage": 6}}]},
  {"name": "ready", "owner": "Node"}],
 "constants": [
  {"name": "NOTIFICATION_READY", "value": 13},
  {"name": "PROCESS_MODE_INHERIT", "enum_name": "ProcessMode"},
  {"name": "PROCESS_MODE_PAUSABLE", "value": 1, "enum_name": "ProcessMode"}],
 "enums": [
  {"name": "ProcessMode", "values": [["PROCESS_MODE_INHERIT", 0], ["PROCESS_MODE_PAUSABLE", 1]]},
  {"name": "ProcessThreadMessages", "is_bitfield": true, "values": [["FLAG_PROCESS_THREAD_MESSAGES", 1], ["FLAG_PROCESS_THREAD_MESSAGES_PHYSICS", 2]]}]},
{"name": "Object", "can_instantiate": true},
{"name": "PetScript", "parent": "ScriptExtension", "can_instantiate": true},
{"name": "RefCounted", "parent": "Object", "can_instantiate": true},
{"name": "Resource", "parent": "RefCounted", "can_instantiate": true},
{"name": "Script", "parent": "Resource"},
{"name": "ScriptExtension", "parent": "Script", "can_instantiate": true}]})json" },
		{ "inputs/foreign.json", R"json({"res://b.gd": {
 "properties": [{"name": "health", "type": {"variant": 2, "usage": 4102}}],
 "methods": [
  {"name": "hit", "params": [{"name": "amount", "type": {"variant": 2}, "has_default": true}], "return_type": {"variant": 1}},
  {"name": "make", "return_type": {"variant": 24, "class_name": "Enemy"}, "is_static": true},
  {"name": "log", "is_vararg": true}],
 "signals": [{"name": "died", "params": [{"name": "by", "type": {"variant": 24, "class_name": "Node"}}]}],
 "constants": [
  {"name": "MAX", "type": {"variant": 2}, "value_text": "3"},
  {"name": "Kind", "type": {"variant": 27}, "value_text": "{\n\"A\": 0\n}"}]},
"res://d.lua": {"compiled": true},
"res://l.gd": {"compiled": false}})json" },
		{ "inputs/models.json", R"json({"res://h.glb": "inputs/models/0.json"})json" },
		{ "inputs/models/0.json", R"json({"nodes": [
 {"name": "Root", "type": "Node3D", "groups": ["level", "lit"], "script": {"state": "set", "path": "res://b.gd"}},
 {"name": "Door", "parent": ".", "instance": "res://e.tscn", "script": {"state": "set", "path": "res://d.lua"}, "index": 2},
 {"name": "Door2", "parent": ".", "instance": "res://e.tscn", "script": {"state": "cleared"}},
 {"name": "Mesh", "parent": "Door", "type": "MeshInstance3D", "script": {"state": "inherited"}, "groups": ["lit"]},
 {"name": "Later", "parent": ".", "instance_placeholder": "res://g.scn"}],
"connections": [
 {"signal": "ready", "from": ".", "to": "Door", "method": "open", "flags": 3, "unbinds": 1},
 {"signal": "tree_exiting", "from": "Door2", "to": ".", "method": "_on_exit"}]})json" },
	};
}

// The whole snapshot that the new pipeline's reader reads: the manifest, the
// copied files and `p_documents`.
void write_snapshot(const std::string &p_dir, const std::map<std::string, std::string> &p_documents) {
	std::vector<Listed> files = listed_files();
	std::sort(files.begin(), files.end(), [](const Listed &p_a, const Listed &p_b) { return p_a.path < p_b.path; });
	snapshot_io::Manifest manifest;
	manifest.build = "test";
	manifest.compiler_id = 1;
	manifest.godot = "4.8.stable.official";
	manifest.project = "test";
	manifest.exported_at = "2026-12-18T00:00:00Z";
	manifest.pet_order = { "res://a.pet" };
	std::string error;
	for (size_t i = 0; i < files.size(); i++) {
		snapshot_io::SnapshotFile &file = manifest.files.emplace_back();
		file.path = files[i].path;
		file.type = files[i].type;
		file.sha256 = sha256_of(i);
		file.import_sha256 = files[i].import_sha256;
		if (files[i].copied) {
			file.copy = snapshot_io::copy_path(file.path);
			CHECK_MESSAGE(snapshot_io::write_file(p_dir + "/" + file.copy, files[i].bytes, error), error);
		}
	}
	for (const auto &[relative, text] : p_documents) {
		CHECK_MESSAGE(snapshot_io::write_file(p_dir + "/" + relative, text, error), error);
	}
	CHECK_MESSAGE(snapshot_io::write_file(p_dir + "/" + snapshot_io::MANIFEST_FILE, snapshot_io::write_manifest(manifest), error), error);
}

std::string joined(const snapshot_io::JsonErrors &p_errors) {
	std::string text;
	for (const std::string &message : p_errors.messages) {
		text += message + "\n";
	}
	return text;
}

compare::SnapshotInput load(const std::string &p_name, const std::map<std::string, std::string> &p_documents, base::ProjectTables &r_tables, snapshot_io::JsonErrors &r_errors) {
	const std::string dir = compare::testing::scratch_dir(p_name);
	write_snapshot(dir, p_documents);
	std::string error;
	const std::unique_ptr<compare::SnapshotDir> opened = compare::SnapshotDir::open(dir, error);
	CHECK_MESSAGE(opened != nullptr, error);
	if (!opened) {
		return compare::SnapshotInput();
	}
	return compare::load_snapshot_input(*opened, r_tables, r_errors);
}

// The snapshot of `documents()`, which decodes without errors.
compare::SnapshotInput load_valid(const std::string &p_name, base::ProjectTables &r_tables) {
	snapshot_io::JsonErrors errors;
	compare::SnapshotInput input = load(p_name, documents(), r_tables, errors);
	CHECK_MESSAGE(errors.empty(), joined(errors));
	CHECK(input.snapshot != nullptr);
	CHECK(input.store != nullptr);
	return input;
}

std::string replaced(const std::string &p_text, const std::string &p_from, const std::string &p_to) {
	const size_t at = p_text.find(p_from);
	CHECK_MESSAGE(at != std::string::npos, p_from);
	return at == std::string::npos ? p_text : p_text.substr(0, at) + p_to + p_text.substr(at + p_from.size());
}

} // namespace

TEST_CASE("A snapshot's input has every listed file with its kind, and the copied bytes or the listed hashes") {
	base::ProjectTables tables;
	const compare::SnapshotInput input = load_valid("input-files", tables);
	if (!input.snapshot) {
		return;
	}
	const snapshot::Snapshot &snapshot = *input.snapshot;
	CHECK(snapshot.revision() == 1);
	CHECK(snapshot.view() == snapshot::Snapshot::View::Disk);

	std::vector<Listed> files = listed_files();
	std::sort(files.begin(), files.end(), [](const Listed &p_a, const Listed &p_b) { return p_a.path < p_b.path; });
	std::vector<std::string> listed;
	for (base::FileId path : snapshot.files()) {
		listed.push_back(std::string(tables.paths.text(path)));
	}
	std::vector<std::string> expected;
	for (const Listed &file : files) {
		expected.push_back(file.path);
	}
	CHECK(listed == expected);

	for (size_t i = 0; i < files.size(); i++) {
		INFO(files[i].path);
		const snapshot::FileEntry *entry = snapshot.file(tables.paths.find(files[i].path));
		CHECK(entry != nullptr);
		if (!entry) {
			continue;
		}
		CHECK(entry->kind == files[i].kind);
		CHECK(entry->state == snapshot::FileState::Present);
		CHECK_FALSE(entry->unsaved);
		if (files[i].copied) {
			CHECK(entry->text != nullptr);
			if (entry->text) {
				CHECK(entry->text->text() == files[i].bytes);
			}
			CHECK(entry->fingerprint() == base::fingerprint_of(files[i].bytes));
		} else {
			CHECK(entry->text == nullptr);
			CHECK(entry->content == content_of(sha256_of(i), files[i].import_sha256));
		}
	}
	CHECK(snapshot.file(tables.paths.intern("res://not_listed.gd")) == nullptr);
}

TEST_CASE("A snapshot's input has the project's settings, global classes, other languages' classes, resources and uids") {
	base::ProjectTables tables;
	const compare::SnapshotInput input = load_valid("input-project", tables);
	if (!input.snapshot) {
		return;
	}
	const snapshot::Snapshot &snapshot = *input.snapshot;
	const auto path = [&](const char *p_path) { return tables.paths.intern(p_path); };
	const auto name = [&](const char *p_name) { return tables.names.intern(p_name); };

	const snapshot::ProjectSettings &settings = snapshot.settings();
	CHECK(settings.main_scene == path("res://e.tscn"));
	CHECK(settings.input_actions == std::vector<std::string>{ "jump", "ui_accept" });
	// In the order of the settings; `is_scene` by the extension.
	CHECK(settings.autoloads.size() == 3);
	if (settings.autoloads.size() == 3) {
		CHECK(settings.autoloads[0].name == name("Music"));
		CHECK(settings.autoloads[0].path == path("res://e.tscn"));
		CHECK(settings.autoloads[0].singleton);
		CHECK(settings.autoloads[0].is_scene);
		CHECK(settings.autoloads[1].name == name("Hud"));
		CHECK(settings.autoloads[1].path == path("res://b.gd"));
		CHECK_FALSE(settings.autoloads[1].singleton);
		CHECK_FALSE(settings.autoloads[1].is_scene);
		CHECK(settings.autoloads[2].name == name("Level"));
		CHECK(settings.autoloads[2].is_scene);
	}

	CHECK(snapshot.global_classes().size() == 2);
	const snapshot::GlobalClass *enemy = snapshot.global_class(name("Enemy"));
	CHECK(enemy != nullptr);
	if (enemy) {
		CHECK(enemy->path == path("res://b.gd"));
		CHECK(enemy->language == "GDScript");
		CHECK(enemy->base == "Node");
		CHECK(enemy->icon == "res://enemy.svg");
		CHECK_FALSE(enemy->is_abstract);
		CHECK(enemy->is_tool);
	}
	const snapshot::GlobalClass *hero = snapshot.global_class(name("Hero"));
	CHECK(hero != nullptr);
	if (hero) {
		CHECK(hero->path == path("res://a.pet"));
		CHECK(hero->language == "Petrichor");
		CHECK(hero->icon.empty());
		CHECK(hero->is_abstract);
		CHECK_FALSE(hero->is_tool);
	}
	CHECK(snapshot.global_class(name("Stats")) == nullptr);

	// Only of other languages: this language's classes come from the outlines.
	const snapshot::ScriptClassInfo *b = snapshot.script_class(path("res://b.gd"));
	CHECK(b != nullptr);
	if (b) {
		CHECK(b->path == path("res://b.gd"));
		CHECK(b->global_name == name("Enemy"));
		CHECK_FALSE(b->base_script.is_valid());
		CHECK(b->native_base == "Node");
	}
	const snapshot::ScriptClassInfo *d = snapshot.script_class(path("res://d.lua"));
	CHECK(d != nullptr);
	if (d) {
		CHECK_FALSE(d->global_name.is_valid());
		CHECK(d->base_script == path("res://b.gd"));
		CHECK(d->native_base == "Node");
	}
	CHECK(snapshot.script_class(path("res://a.pet")) == nullptr);
	CHECK(snapshot.script_class(path("res://c.cs")) == nullptr);

	const snapshot::ResourceInfo *stats = snapshot.resource(path("res://f.tres"));
	CHECK(stats != nullptr);
	if (stats) {
		CHECK(stats->type == "Resource");
		CHECK(stats->script_class == "Stats");
	}
	const snapshot::ResourceInfo *texture = snapshot.resource(path("res://k.png"));
	CHECK(texture != nullptr);
	if (texture) {
		CHECK(texture->type == "CompressedTexture2D");
		CHECK(texture->script_class.empty());
	}
	CHECK(snapshot.resource(path("res://a.pet")) == nullptr);
	CHECK(snapshot.resource(path("res://j.res")) == nullptr);

	CHECK(snapshot.uid_path("uid://cb8c3gq0n7xvk") == path("res://e.tscn"));
	CHECK_FALSE(snapshot.uid_path("uid://gone").is_valid());
	CHECK_FALSE(snapshot.uid_path("uid://other").is_valid());
}

TEST_CASE("A snapshot's input has the engine's classes with their types as the engine reports them") {
	base::ProjectTables tables;
	const compare::SnapshotInput input = load_valid("input-engine", tables);
	if (!input.snapshot) {
		return;
	}
	const snapshot::EngineApiTable &engine = input.snapshot->engine();
	CHECK(engine.classes().size() == 10);
	CHECK(engine.find_class("Node2D") == nullptr);

	const snapshot::EngineClass *object = engine.find_class("Object");
	CHECK(object != nullptr);
	if (object) {
		CHECK(object->parent.empty());
		CHECK(object->can_instantiate);
	}
	const snapshot::EngineClass *input_class = engine.find_class("Input");
	CHECK(input_class != nullptr);
	if (input_class) {
		CHECK(input_class->is_singleton);
		CHECK_FALSE(input_class->can_instantiate);
	}

	const snapshot::EngineClass *node = engine.find_class("Node");
	CHECK(node != nullptr);
	if (!node) {
		return;
	}
	CHECK(node->parent == "Object");
	CHECK(node->can_instantiate);
	CHECK_FALSE(node->is_singleton);

	CHECK(node->methods.size() == 4);
	if (node->methods.size() == 4) {
		const snapshot::EngineMethod &add_child = node->methods[0];
		CHECK(add_child.name == "add_child");
		CHECK(add_child.owner == "Node");
		CHECK(add_child.default_count == 2);
		CHECK(add_child.hash == 3070154285u);
		CHECK(add_child.return_type == snapshot::EngineType{ 0, "", 0, "", 6 });
		CHECK_FALSE(add_child.is_vararg);
		CHECK_FALSE(add_child.is_static);
		CHECK_FALSE(add_child.is_virtual);
		CHECK(add_child.params.size() == 3);
		if (add_child.params.size() == 3) {
			CHECK(add_child.params[0].name == "node");
			CHECK(add_child.params[0].type == snapshot::EngineType{ 24, "Node", 0, "", 6 });
			CHECK(add_child.params[0].default_value.empty());
			CHECK(add_child.params[1].default_value == "false");
			CHECK(add_child.params[2].name == "internal");
			CHECK(add_child.params[2].type == snapshot::EngineType{ 2, "Node.InternalMode", 0, "", 65542 });
			CHECK(add_child.params[2].default_value == "0");
		}
		const snapshot::EngineMethod &ready = node->methods[1];
		CHECK(ready.name == "_ready");
		CHECK(ready.is_virtual);
		CHECK(ready.hash == 0);
		CHECK(ready.return_type == snapshot::EngineType());
		const snapshot::EngineMethod &rpc = node->methods[2];
		CHECK(rpc.is_vararg);
		CHECK(rpc.hash == 4047867050u);
		CHECK(rpc.return_type == snapshot::EngineType{ 2, "Error", 0, "", 65542 });
		CHECK(node->methods[3].is_static);
	}

	CHECK(node->properties.size() == 2);
	if (node->properties.size() == 2) {
		const snapshot::EngineProperty &multiplayer = node->properties[0];
		CHECK(multiplayer.name == "multiplayer");
		CHECK(multiplayer.owner == "Node");
		CHECK(multiplayer.type == snapshot::EngineType{ 24, "MultiplayerAPI", 17, "MultiplayerAPI", 0 });
		CHECK_FALSE(multiplayer.writable);
		CHECK(multiplayer.getter == "get_multiplayer");
		CHECK(multiplayer.setter.empty());
		CHECK(multiplayer.index == -1);
		const snapshot::EngineProperty &process_mode = node->properties[1];
		CHECK(process_mode.type == snapshot::EngineType{ 2, "Node.ProcessMode", 2, "Inherit,Pausable,When Paused,Always,Disabled", 65542 });
		CHECK(process_mode.writable);
		CHECK(process_mode.setter == "set_process_mode");
	}
	const snapshot::EngineClass *camera = engine.find_class("Camera2D");
	CHECK(camera != nullptr);
	if (camera && camera->properties.size() == 1) {
		CHECK(camera->properties[0].index == 0);
		CHECK(camera->properties[0].getter == "get_limit");
	}

	CHECK(node->signals.size() == 2);
	if (node->signals.size() == 2) {
		CHECK(node->signals[0].name == "child_entered_tree");
		CHECK(node->signals[0].owner == "Node");
		CHECK(node->signals[0].params.size() == 1);
		if (node->signals[0].params.size() == 1) {
			CHECK(node->signals[0].params[0].type == snapshot::EngineType{ 24, "Node", 0, "", 6 });
		}
		CHECK(node->signals[1].params.empty());
	}

	CHECK(node->constants.size() == 3);
	if (node->constants.size() == 3) {
		CHECK(node->constants[0].name == "NOTIFICATION_READY");
		CHECK(node->constants[0].value == 13);
		CHECK(node->constants[0].enum_name.empty());
		CHECK(node->constants[1].value == 0);
		CHECK(node->constants[1].enum_name == "ProcessMode");
	}

	CHECK(node->enums.size() == 2);
	if (node->enums.size() == 2) {
		CHECK(node->enums[0].name == "ProcessMode");
		CHECK_FALSE(node->enums[0].is_bitfield);
		const std::vector<std::pair<std::string, int64_t>> process_modes = { { "PROCESS_MODE_INHERIT", 0 }, { "PROCESS_MODE_PAUSABLE", 1 } };
		CHECK(node->enums[0].values == process_modes);
		CHECK(node->enums[1].is_bitfield);
		CHECK(node->enums[1].values.size() == 2);
	}
}

TEST_CASE("An imported scene's model is carried as the engine read it, with ext_resources for what its nodes instance and attach") {
	base::ProjectTables tables;
	const compare::SnapshotInput input = load_valid("input-models", tables);
	if (!input.snapshot) {
		return;
	}
	const base::FileId glb = tables.paths.intern("res://h.glb");
	// No model for a text scene: this language's reader makes it.
	CHECK(input.snapshot->scene_model(scene::SceneKey{ tables.paths.intern("res://e.tscn"), "" }) == nullptr);
	const std::shared_ptr<const scene::SceneModel> model = input.snapshot->scene_model(scene::SceneKey{ glb, "" });
	CHECK(model != nullptr);
	if (!model) {
		return;
	}
	const auto text = [&](uint32_t p_index) { return p_index == scene::NONE ? std::string("<none>") : model->string(p_index); };

	CHECK(model->key.path == glb);
	CHECK(model->key.embedded.empty());
	const snapshot::FileEntry *entry = input.snapshot->file(glb);
	CHECK(entry != nullptr);
	if (entry) {
		CHECK(model->content == entry->fingerprint());
	}
	CHECK(model->origin == scene::Origin::Engine);
	CHECK(model->kind == scene::ModelKind::Scene);
	CHECK(text(model->type) == "PackedScene");
	CHECK(model->script_class == scene::NONE);
	CHECK(model->diagnostics.empty());

	// Numbered as first referred to, each scene and script once.
	CHECK(model->ext_resources.size() == 3);
	if (model->ext_resources.size() == 3) {
		const char *const expected[3][3] = { { "1", "Script", "res://b.gd" }, { "2", "PackedScene", "res://e.tscn" }, { "3", "Script", "res://d.lua" } };
		for (size_t i = 0; i < 3; i++) {
			INFO(i);
			CHECK(text(model->ext_resources[i].id) == expected[i][0]);
			CHECK(text(model->ext_resources[i].type) == expected[i][1]);
			CHECK(text(model->ext_resources[i].path) == expected[i][2]);
			CHECK(model->ext_resources[i].uid == scene::NONE);
		}
	}
	const auto script_id = [&](const scene::Node &p_node) {
		if (p_node.script_setting != scene::ScriptSetting::Set || p_node.script >= model->values.size()) {
			return std::string("<none>");
		}
		const scene::Value &value = model->values[p_node.script];
		return value.kind == scene::ValueKind::ExtResource ? text(value.text) : std::string("<not an ext_resource>");
	};

	CHECK(model->nodes.size() == 5);
	if (model->nodes.size() != 5) {
		return;
	}
	for (const scene::Node &node : model->nodes) {
		CHECK_FALSE(node.converted);
		CHECK(node.property_count == 0);
	}
	const scene::Node &root = model->nodes[0];
	CHECK(text(root.name) == "Root");
	CHECK(root.parent_path == scene::NONE);
	CHECK(text(root.type) == "Node3D");
	CHECK(root.instance == scene::NONE);
	CHECK(script_id(root) == "1");
	CHECK(root.groups.size() == 2);
	if (root.groups.size() == 2) {
		CHECK(text(root.groups[0]) == "level");
		CHECK(text(root.groups[1]) == "lit");
	}
	CHECK(root.index == -1);

	const scene::Node &door = model->nodes[1];
	CHECK(text(door.parent_path) == ".");
	CHECK(door.type == scene::NONE);
	CHECK(text(door.instance) == "2");
	CHECK(script_id(door) == "3");
	CHECK(door.index == 2);

	const scene::Node &door2 = model->nodes[2];
	CHECK(text(door2.instance) == "2");
	CHECK(door2.script_setting == scene::ScriptSetting::Cleared);

	const scene::Node &mesh = model->nodes[3];
	CHECK(text(mesh.parent_path) == "Door");
	CHECK(text(mesh.type) == "MeshInstance3D");
	CHECK(mesh.script_setting == scene::ScriptSetting::Inherited);

	const scene::Node &later = model->nodes[4];
	CHECK(text(later.instance_placeholder) == "res://g.scn");
	CHECK(later.instance == scene::NONE);
	CHECK(later.script_setting == scene::ScriptSetting::Inherited);

	CHECK(model->connections.size() == 2);
	if (model->connections.size() == 2) {
		const scene::Connection &ready = model->connections[0];
		CHECK(text(ready.signal) == "ready");
		CHECK(text(ready.from) == ".");
		CHECK(text(ready.to) == "Door");
		CHECK(text(ready.method) == "open");
		CHECK(ready.flags == 3);
		CHECK(ready.unbinds == 1);
		CHECK(ready.binds.empty());
		CHECK(model->connections[1].flags == 0);
		CHECK(model->connections[1].unbinds == 0);
	}
}

TEST_CASE("The input store answers for an other language's members by the fingerprint of the script's text") {
	base::ProjectTables tables;
	const compare::SnapshotInput input = load_valid("input-store", tables);
	if (!input.store) {
		return;
	}
	const snapshot::InputStore &store = *input.store;
	const base::FileId b = tables.paths.intern("res://b.gd");
	const std::shared_ptr<const snapshot::ForeignMembers> members = store.foreign_members(b, base::fingerprint_of(ENEMY_GD));
	CHECK(members != nullptr);
	if (members) {
		CHECK(members->script == b);
		CHECK(members->compiled);
		CHECK(members->properties.size() == 1);
		if (members->properties.size() == 1) {
			CHECK(members->properties[0].name == "health");
			CHECK(members->properties[0].type == snapshot::EngineType{ 2, "", 0, "", 4102 });
		}
		CHECK(members->methods.size() == 3);
		if (members->methods.size() == 3) {
			const snapshot::ForeignMethod &hit = members->methods[0];
			CHECK(hit.name == "hit");
			CHECK(hit.params.size() == 1);
			if (hit.params.size() == 1) {
				CHECK(hit.params[0].name == "amount");
				CHECK(hit.params[0].type.variant == 2);
				CHECK(hit.params[0].has_default);
			}
			CHECK(hit.return_type.variant == 1);
			CHECK_FALSE(hit.is_static);
			CHECK(members->methods[1].is_static);
			CHECK(members->methods[1].return_type == snapshot::EngineType{ 24, "Enemy", 0, "", 0 });
			CHECK(members->methods[2].is_vararg);
			CHECK(members->methods[2].return_type == snapshot::EngineType());
		}
		CHECK(members->signals.size() == 1);
		if (members->signals.size() == 1) {
			CHECK(members->signals[0].name == "died");
			CHECK(members->signals[0].params.size() == 1);
		}
		CHECK(members->constants.size() == 2);
		if (members->constants.size() == 2) {
			CHECK(members->constants[0].value_text == "3");
			CHECK(members->constants[1].type.variant == 27);
			CHECK(members->constants[1].value_text == "{\n\"A\": 0\n}");
		}
	}
	// Another version of the script's text has not been fetched.
	CHECK(store.foreign_members(b, base::fingerprint_of("extends Node\n")) == nullptr);

	const std::shared_ptr<const snapshot::ForeignMembers> broken = store.foreign_members(tables.paths.intern("res://l.gd"), base::fingerprint_of("extends Node\nfunc broken(:\n"));
	CHECK(broken != nullptr);
	if (broken) {
		CHECK_FALSE(broken->compiled);
		CHECK(broken->methods.empty());
	}
	const std::shared_ptr<const snapshot::ForeignMembers> lua = store.foreign_members(tables.paths.intern("res://d.lua"), base::fingerprint_of("-- extends res://b.gd\n"));
	CHECK(lua != nullptr);
	if (lua) {
		CHECK(lua->compiled);
	}
	CHECK(store.foreign_members(tables.paths.intern("res://a.pet"), base::fingerprint_of("class_name Hero\nextends Node\n")) == nullptr);
}

TEST_CASE("A snapshot's input that does not decode gives no snapshot and says where") {
	struct Broken {
		const char *document;
		const char *from;
		const char *to; // null: the document is missing
		const char *named; // in an error
	};
	const Broken cases[] = {
		{ "inputs/engine.json", "\"hash\": 3070154285", "\"hash\": 3070154285, \"bogus\": 1", "bogus" },
		{ "inputs/engine.json", "\"hash\": 3070154285", "\"hash\": 4294967296", "hash" },
		// Godot 4.6's node ids, which the format leaves out.
		{ "inputs/models/0.json", "\"index\": 2", "\"index\": 2, \"unique_id\": 7", "unique_id" },
		{ "inputs/models/0.json", "{\"state\": \"cleared\"}", "{\"state\": \"removed\"}", "state" },
		{ "inputs/settings.json", "\"singleton\": true}", "\"singleton\": \"yes\"}", "singleton" },
		// A member of the old compiler's ForeignClass.
		{ "inputs/foreign.json", "\"compiled\": false", "\"compiled\": false, \"members_known\": true", "members_known" },
		{ "inputs/foreign.json", "\"res://d.lua\"", "\"res://a.pet\": {}, \"res://d.lua\"", "res://a.pet" },
		// A text scene's model is this language's reader's.
		{ "inputs/models.json", "\"res://h.glb\"", "\"res://e.tscn\": \"inputs/models/0.json\", \"res://h.glb\"", "res://e.tscn" },
		{ "inputs/global_classes.json", nullptr, nullptr, "global_classes.json" },
	};
	for (const Broken &broken : cases) {
		INFO(broken.document, " ", broken.named);
		std::map<std::string, std::string> written = documents();
		if (broken.to) {
			written[broken.document] = replaced(written[broken.document], broken.from, broken.to);
		} else {
			written.erase(broken.document);
		}
		base::ProjectTables tables;
		snapshot_io::JsonErrors errors;
		errors.add("before", "an error of the caller's");
		const compare::SnapshotInput input = load("input-broken", written, tables, errors);
		CHECK(input.snapshot == nullptr);
		CHECK(input.store == nullptr);
		CHECK(errors.messages.size() > 1);
		const bool named = std::any_of(errors.messages.begin() + 1, errors.messages.end(), [&](const std::string &p_message) { return p_message.find(broken.named) != std::string::npos; });
		CHECK_MESSAGE(named, joined(errors));
	}
}
