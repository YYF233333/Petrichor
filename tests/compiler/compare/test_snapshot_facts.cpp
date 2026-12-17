#include "adapter/editor/snapshot_facts.h"
#include "adapter/editor/snapshot_format.h"
#include "compare/test_support.h"
#include "helpers.h"

#include <algorithm>
#include <cstdint>
#include <limits>
#include <map>
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <vector>

using namespace petrichor;
using compare::testing::domain_of;
using compare::testing::scratch_dir;
using compiler::EngineMethod;
using compiler::EngineProperty;
using compiler::EnumValues;
using compiler::ForeignClass;
using compiler::ResourceInfo;
using compiler::Scene;
using compiler::SceneConnection;
using compiler::SceneNamedMember;
using compiler::SceneNode;
using compiler::ScenePlace;
using compiler::SceneResource;
using compiler::SceneValue;
using compiler::Type;
using compiler::TypeKind;
using snapshot_io::JsonErrors;
using snapshot_io::JsonValue;
using snapshot_io::JsonWriter;
using tests::FakeProject;

namespace {

template <typename T>
std::string encoded(const T &p_value) {
	JsonWriter writer;
	snapshot_io::write_value(writer, p_value);
	return writer.take();
}

template <typename T>
std::string encoded(const std::optional<T> &p_value) {
	return p_value ? encoded(*p_value) : "null";
}

JsonValue parsed(const std::string &p_text) {
	JsonValue value;
	std::string error;
	CHECK_MESSAGE(snapshot_io::parse_json(p_text, value, error), error);
	return value;
}

// Written, parsed and read: what comes back, after checking that it writes
// the same bytes.
template <typename T>
T round_trip(const T &p_value) {
	const std::string text = encoded(p_value);
	JsonErrors errors;
	T read;
	CHECK_MESSAGE(snapshot_io::read_value(parsed(text), "value", read, errors), tests::joined(errors.messages));
	CHECK(encoded(read) == text);
	return read;
}

// Each value below sets every field to something other than its default, so
// that a field one side leaves out does not come back.

Type full_type() {
	Type type = Type::object("Enemy", true);
	type.args = { Type::builtin("Vector2"), Type::of(TypeKind::Int) };
	type.script = "res://enemy.pet";
	type.base = "Node2D";
	type.is_interface = true;
	type.is_async = true;
	type.optional_params = 2;
	const std::shared_ptr<EnumValues> values = std::make_shared<EnumValues>();
	values->list = { { "LOW", std::numeric_limits<int64_t>::min() }, { "HIGH", 7 } };
	values->is_engine = true;
	type.values = values;
	type.names = { "a", "b" };
	return type;
}

EngineMethod full_method() {
	EngineMethod method;
	method.name = "move_to";
	method.owner = "Node2D";
	method.params = { { "to", full_type(), "Vector2(0, 0)" } };
	method.default_count = 1;
	method.return_type = full_type();
	method.is_vararg = true;
	method.is_static = true;
	method.is_virtual = true;
	method.hash = std::numeric_limits<uint32_t>::max();
	return method;
}

EngineProperty full_property() {
	EngineProperty property;
	property.name = "position";
	property.type = full_type();
	property.writable = false;
	property.owner = "Node2D";
	property.getter = full_method();
	property.setter = full_method();
	property.setter->name = "set_position";
	property.index = 3;
	return property;
}

SceneValue full_scene_value() {
	SceneValue inner;
	inner.type = "int";
	inner.integer = -3;
	SceneValue value;
	value.type = "Array";
	value.class_name = "PackedScene";
	value.script = "res://value.pet";
	value.integer = std::numeric_limits<int64_t>::min();
	value.whole = true;
	value.text = "text";
	value.items = { inner };
	value.path = "res://value.tscn";
	value.typed = { inner };
	value.to_nodes = true;
	return value;
}

Scene full_scene() {
	SceneNode node;
	node.path = "Head/Camera";
	node.type = "Camera3D";
	node.script = "res://camera.pet";
	node.is_instance = true;
	node.instance_script = "res://camera_base.pet";
	node.unique = true;
	node.properties = { { "fov", full_scene_value() } };
	node.instance = "res://camera.tscn";
	SceneConnection connection;
	connection.signal = "pressed";
	connection.source = "Button";
	connection.target = ".";
	connection.method = "on_pressed";
	connection.binds = { full_scene_value() };
	connection.unbinds = 2;
	connection.file = "res://base.tscn";
	ScenePlace place;
	place.resource = "res://walk.tres::Animation_1";
	place.index = 4;
	place.key = 5;
	SceneNamedMember member;
	member.from = "AnimationPlayer";
	member.animation = "walk";
	member.node = "..";
	member.name = "speed";
	member.method = true;
	member.places = { place };
	SceneResource resource;
	resource.path = "res://level.tscn::Resource_x1";
	resource.script = "res://stats.pet";
	resource.properties = { { "health", full_scene_value() } };
	resource.unread = true;
	Scene scene;
	scene.path = "res://level.tscn";
	scene.nodes = { node };
	scene.connections = { connection };
	scene.base = "res://base.tscn";
	scene.named_members = { member };
	scene.resources = { resource };
	return scene;
}

ForeignClass full_foreign() {
	ForeignClass foreign;
	foreign.name = "Enemy";
	foreign.native = "Node2D";
	foreign.base = "res://base_enemy.gd";
	foreign.members_known = true;
	foreign.properties = { full_property() };
	foreign.methods = { full_method() };
	foreign.signals = { full_method() };
	foreign.constants = { full_property() };
	return foreign;
}

// The project of M2 (inside/measure/cases/measure_cases.cpp:130-142 of the
// rewrite's research, with Fill a TextureRect).
FakeProject m2_project() {
	FakeProject project;
	Scene hud;
	hud.path = "res://hud.tscn";
	hud.nodes = { { ".", "Control", "res://hud.pet" }, { "Other", "Node", "res://other.pet" }, { "Bar", "Control", "", true, "", false, {}, "res://bar.tscn" } };
	Scene bar;
	bar.path = "res://bar.tscn";
	bar.nodes = { { ".", "Control", "" }, { "Fill", "TextureRect", "" } };
	project.scenes = { hud, bar };
	project.add_script("res://hud.pet", "extends Control\n\nfunc f():\n\t$Bar/Fill.text = \"a\"\n");
	project.add_script("res://other.pet", "extends Node\n\nfunc g():\n\t$\"../Bar/Fill\".text = \"b\"\n");
	return project;
}

// The project of M5 (measure_cases.cpp:266-275).
FakeProject m5_project() {
	FakeProject project;
	project.sources["res://export_manager.gd"] = "extends Node\nclass_name ExportManager\n";
	ForeignClass manager;
	manager.name = "ExportManager";
	manager.native = "Node";
	project.foreign["res://export_manager.gd"] = manager;
	project.global_classes["ExportManager"] = "res://export_manager.gd";
	project.autoloads["Export"] = "res://export_manager.gd";
	project.add_script("res://manager.pet", "class_name Manager\nextends Node\n", "Manager");
	project.autoloads["Mgr"] = "res://manager.pet";
	return project;
}

// Resources, uids, dependencies, an embedded scene and a script of another
// language that does not load.
FakeProject other_project() {
	FakeProject project;
	project.add_script("res://player.pet", "extends Node2D\n\nvar stats: Stats\n", "Player");
	project.add_script("res://stats.pet", "class_name Stats\nextends Resource\n\npub var health := 3\n", "Stats");
	project.sources["res://enemy.gd"] = "extends Node2D\nclass_name Enemy\n";
	project.foreign["res://enemy.gd"] = full_foreign();
	project.global_classes["Enemy"] = "res://enemy.gd";
	project.sources["res://broken.gd"] = "extends Node\nfunc (\n";
	ForeignClass broken;
	broken.native = "Node";
	project.foreign["res://broken.gd"] = broken;
	project.unloadable.insert("res://broken.gd");
	project.resources["res://icon.png"] = { "CompressedTexture2D", "" };
	project.resources["res://stats.tres"] = { "Resource", "Stats" };
	project.uids["uid://b1level"] = "res://level.tscn";
	project.uids["uid://b2gone"] = "";
	project.loads["res://level.tscn"] = { "res://player.pet", "res://icon.png", "res://stats.tres" };
	project.files = { "res://icon.png", "res://level.tscn", "res://notes.txt", "res://stats.tres" };
	project.actions = { "jump", "fire" };
	project.main = "res://level.tscn";
	project.autoloads["Game"] = "res://player.pet";
	Scene embedded;
	embedded.path = "res://level.tscn::PackedScene_x2";
	embedded.nodes = { { ".", "Node2D", "res://player.pet" } };
	project.scenes = { full_scene(), embedded };
	return project;
}

template <typename Map>
const typename Map::mapped_type *answer(const Map &p_map, const std::string &p_key) {
	const auto found = p_map.find(p_key);
	return found == p_map.end() ? nullptr : &found->second;
}

void check_project_round_trip(const FakeProject &p_project, const std::string &p_name) {
	INFO(p_name);
	const std::string dir = scratch_dir(p_name);
	const snapshot_io::ProjectDomain domain = domain_of(p_project);
	std::string error;
	CHECK_MESSAGE(snapshot_io::write_project_facts(p_project, domain, dir, error), error);
	snapshot_io::ProjectFacts facts;
	JsonErrors errors;
	CHECK_MESSAGE(snapshot_io::read_project_facts(dir, facts, errors), tests::joined(errors.messages));

	CHECK(facts.scene_paths == p_project.scene_paths());
	CHECK(facts.main_scene == p_project.main_scene());
	CHECK(facts.global_class_paths == p_project.global_class_paths());
	CHECK(facts.autoload_names == p_project.autoload_names());
	CHECK(facts.resource_files == p_project.resource_files());
	CHECK(facts.input_actions == p_project.input_actions());
	CHECK(facts.script_paths == p_project.script_paths());
	CHECK(facts.files == std::set<std::string>(domain.files.begin(), domain.files.end()));

	// Every key of the domain has the answer FakeProject gives, and no other
	// key has one.
	CHECK(facts.scenes.size() == domain.files.size() + domain.embedded_scenes.size());
	CHECK(facts.resources.size() == domain.files.size());
	CHECK(facts.dependencies.size() == domain.files.size());
	CHECK(facts.sources.size() == domain.scripts.size());
	CHECK(facts.foreign_plain.size() == domain.scripts.size());
	CHECK(facts.foreign_members.size() == domain.foreign_scripts.size());
	CHECK(facts.uid_paths.size() == domain.uids.size());
	CHECK(facts.autoload_paths.size() == domain.autoloads.size());
	std::vector<std::string> scene_keys = domain.files;
	scene_keys.insert(scene_keys.end(), domain.embedded_scenes.begin(), domain.embedded_scenes.end());
	for (const std::string &path : scene_keys) {
		INFO(path);
		const auto *scene = answer(facts.scenes, path);
		CHECK((scene && encoded(*scene) == encoded(p_project.scene(path))));
	}
	for (const std::string &path : domain.files) {
		INFO(path);
		const auto *resource = answer(facts.resources, path);
		CHECK((resource && encoded(*resource) == encoded(p_project.resource(path))));
		const auto *dependencies = answer(facts.dependencies, path);
		CHECK((dependencies && *dependencies == p_project.dependencies(path)));
	}
	for (const std::string &path : domain.scripts) {
		INFO(path);
		const auto *source = answer(facts.sources, path);
		CHECK((source && *source == p_project.script_source(path)));
		const auto *plain = answer(facts.foreign_plain, path);
		CHECK((plain && encoded(*plain) == encoded(p_project.foreign_class(path, false))));
	}
	for (const std::string &path : domain.foreign_scripts) {
		INFO(path);
		const auto *members = answer(facts.foreign_members, path);
		CHECK((members && encoded(*members) == encoded(p_project.foreign_class(path, true))));
	}
	for (const std::string &uid : domain.uids) {
		INFO(uid);
		const auto *path = answer(facts.uid_paths, uid);
		CHECK((path && *path == p_project.uid_path(uid)));
	}
	for (const std::string &name : domain.autoloads) {
		INFO(name);
		const auto *path = answer(facts.autoload_paths, name);
		CHECK((path && *path == p_project.autoload_path(name)));
	}
}

bool has(const std::vector<std::string> &p_names, const std::string &p_name) {
	return std::find(p_names.begin(), p_names.end(), p_name) != p_names.end();
}

} // namespace

TEST_CASE("A value of each of the old compiler's types reads back with every field as written") {
	const Type type = full_type();
	const Type type_read = round_trip(type);
	CHECK(type_read == type);
	// Type's operator== leaves these out (src/compiler/types.h:141-143).
	CHECK(type_read.base == type.base);
	CHECK(type_read.names == type.names);
	CHECK((type_read.values && type_read.values->list == type.values->list && type_read.values->is_engine));
	CHECK(round_trip(full_method()) == full_method());
	CHECK(round_trip(full_property()) == full_property());
	CHECK(round_trip(full_scene()) == full_scene());
	CHECK(round_trip(full_foreign()) == full_foreign());
	const ResourceInfo info = { "CompressedTexture2D", "Stats" };
	CHECK(round_trip(info) == info);
}

TEST_CASE("A manifest and a check read back as written and write the same bytes again") {
	snapshot_io::Manifest manifest;
	manifest.build = "0.6.0-dev+0123abc";
	manifest.compiler_id = 0x0123456789abcdefull;
	manifest.godot = "4.8.stable.official.6b1d9928d";
	manifest.project = "C:/games/\xc3\xa9t\xc3\xa9";
	manifest.exported_at = "2026-12-18T04:00:00Z";
	manifest.files = { { "res://a.pet", "PetScript", "files/a.pet", "ab01", "" }, { "res://b.glb", "PackedScene", "", "cd02", "ef03" } };
	manifest.pet_order = { "res://a.pet" };
	manifest.limits = { "engine scene models: nodes only" };
	const std::string manifest_text = snapshot_io::write_manifest(manifest);
	snapshot_io::Manifest manifest_read;
	JsonErrors errors;
	CHECK_MESSAGE(snapshot_io::read_manifest(parsed(manifest_text), manifest_read, errors), tests::joined(errors.messages));
	CHECK(snapshot_io::write_manifest(manifest_read) == manifest_text);
	CHECK(manifest_read.format == snapshot_io::SNAPSHOT_FORMAT);
	CHECK(manifest_read.build == manifest.build);
	CHECK(manifest_read.compiler_id == manifest.compiler_id);
	CHECK(manifest_read.godot == manifest.godot);
	CHECK(manifest_read.project == manifest.project);
	CHECK(manifest_read.exported_at == manifest.exported_at);
	CHECK(manifest_read.files.size() == manifest.files.size());
	for (size_t i = 0; i < manifest.files.size() && i < manifest_read.files.size(); i++) {
		const snapshot_io::SnapshotFile &file = manifest.files[i];
		const snapshot_io::SnapshotFile &read = manifest_read.files[i];
		CHECK((read.path == file.path && read.type == file.type && read.copy == file.copy && read.sha256 == file.sha256 && read.import_sha256 == file.import_sha256));
	}
	CHECK(manifest_read.pet_order == manifest.pet_order);
	CHECK(manifest_read.limits == manifest.limits);

	snapshot_io::GodotCheck check;
	check.scripts = 3;
	check.scenes = 2;
	check.resources = 1;
	check.failed = 2;
	snapshot_io::CheckDiagnostic diagnostic;
	diagnostic.file = "res://a.pet";
	diagnostic.begin = 4;
	diagnostic.end = std::numeric_limits<uint32_t>::max();
	diagnostic.line = 2;
	diagnostic.column = 7;
	diagnostic.severity = "warning";
	diagnostic.warning = "unused_variable";
	diagnostic.message = "The local variable \"x\" is never used.";
	diagnostic.scene = "res://b.tscn";
	diagnostic.node = "Player";
	diagnostic.runs = true;
	snapshot_io::CheckDiagnostic load = diagnostic;
	load.line = 0;
	load.severity = "error";
	check.diagnostics = { diagnostic, load };
	const std::string check_text = snapshot_io::write_check(check);
	snapshot_io::GodotCheck check_read;
	CHECK_MESSAGE(snapshot_io::read_check(parsed(check_text), check_read, errors), tests::joined(errors.messages));
	CHECK(snapshot_io::write_check(check_read) == check_text);
	CHECK((check_read.scripts == 3 && check_read.scenes == 2 && check_read.resources == 1 && check_read.failed == 2));
	CHECK(check_read.diagnostics.size() == 2);
	if (!check_read.diagnostics.empty()) {
		const snapshot_io::CheckDiagnostic &read = check_read.diagnostics.front();
		CHECK((read.file == diagnostic.file && read.begin == diagnostic.begin && read.end == diagnostic.end && read.line == diagnostic.line && read.column == diagnostic.column));
		CHECK((read.severity == diagnostic.severity && read.warning == diagnostic.warning && read.message == diagnostic.message && read.scene == diagnostic.scene && read.node == diagnostic.node && read.runs));
	}
}

TEST_CASE("A project's facts read back give its answer for every key of the domain") {
	check_project_round_trip(m2_project(), "facts-m2");
	check_project_round_trip(m5_project(), "facts-m5");
	const FakeProject other = other_project();
	const snapshot_io::ProjectDomain domain = domain_of(other);
	CHECK(domain.embedded_scenes == std::vector<std::string>{ "res://level.tscn::PackedScene_x2" });
	CHECK(domain.foreign_scripts == std::vector<std::string>{ "res://broken.gd", "res://enemy.gd" });
	check_project_round_trip(other, "facts-other");
}

TEST_CASE("The engine's facts read back give fake_engine()'s answer for each name each class declares") {
	const compiler::EngineApi &engine = tests::fake_engine();
	const snapshot_io::EngineDomain domain = domain_of(engine);
	// What a class declares itself, not what it inherits.
	const auto object = domain.classes.find("Object");
	const auto node = domain.classes.find("Node");
	CHECK((object != domain.classes.end() && has(object->second.methods, "connect")));
	CHECK((node != domain.classes.end() && !has(node->second.methods, "connect") && has(node->second.methods, "get_node")));

	const std::string dir = scratch_dir("facts-engine");
	std::string error;
	CHECK_MESSAGE(snapshot_io::write_engine_facts(engine, domain, dir, error), error);
	snapshot_io::EngineFacts facts;
	JsonErrors errors;
	CHECK_MESSAGE(snapshot_io::read_engine_facts(dir, facts, errors), tests::joined(errors.messages));

	std::set<std::string> singletons;
	for (const std::string &name : engine.class_list()) {
		if (engine.is_singleton(name)) {
			singletons.insert(name);
		}
	}
	CHECK(facts.singletons == singletons);
	CHECK(facts.classes.size() == domain.classes.size());
	for (const auto &entry : domain.classes) {
		const std::string &name = entry.first;
		const snapshot_io::EngineDomain::Own &own = entry.second;
		INFO(name);
		const snapshot_io::EngineFacts::Class *read = answer(facts.classes, name);
		CHECK(read);
		if (!read) {
			continue;
		}
		CHECK(read->parent == engine.parent_class(name));
		CHECK(read->can_instantiate == engine.can_instantiate(name));
		CHECK(read->methods.size() == own.methods.size());
		for (const std::string &member : own.methods) {
			INFO(member);
			const EngineMethod *method = answer(read->methods, member);
			CHECK((method && encoded(*method) == encoded(engine.find_method(name, member))));
		}
		CHECK(read->properties.size() == own.properties.size());
		for (const std::string &member : own.properties) {
			INFO(member);
			const EngineProperty *property = answer(read->properties, member);
			CHECK((property && encoded(*property) == encoded(engine.find_property(name, member))));
		}
		CHECK(read->signals.size() == own.signals.size());
		for (const std::string &member : own.signals) {
			INFO(member);
			const EngineMethod *signal = answer(read->signals, member);
			CHECK((signal && encoded(*signal) == encoded(engine.find_signal(name, member))));
		}
		CHECK(read->constants.size() == own.constants.size());
		for (const std::string &member : own.constants) {
			INFO(member);
			const std::pair<int64_t, Type> *constant = answer(read->constants, member);
			CHECK((constant && std::optional<int64_t>(constant->first) == engine.find_constant(name, member) && encoded(constant->second) == encoded(engine.constant_type(name, member))));
		}
		CHECK(read->enums.size() == own.enums.size());
		for (const std::string &member : own.enums) {
			INFO(member);
			const std::optional<Type> *found = answer(read->enums, member);
			CHECK((found && encoded(*found) == encoded(engine.find_enum(name, member))));
		}
	}
}
