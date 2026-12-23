#include "compiler/scene/scene_model.h"
#include "compiler/snapshot/engine_api.h"
#include "compiler/snapshot/foreign.h"
#include "compiler/snapshot/input.h"
#include "compiler/snapshot/snapshot.h"
#include "doctest.h"

#include <algorithm>
#include <functional>
#include <ostream>
#include <random>
#include <string>
#include <thread>
#include <vector>

using namespace petrichor::compiler;
using snapshot::FileEntry;
using snapshot::FileKind;
using snapshot::Snapshot;
using snapshot::SnapshotBuilder;

namespace {

std::shared_ptr<const snapshot::EngineApiTable> no_engine() {
	return std::make_shared<const snapshot::EngineApiTable>(std::vector<snapshot::EngineClass>());
}

FileEntry text_file(base::FileId p_path, FileKind p_kind, std::string p_text, bool p_unsaved = false) {
	FileEntry entry;
	entry.path = p_path;
	entry.kind = p_kind;
	entry.text = base::SourceText::make(std::move(p_text));
	entry.unsaved = p_unsaved;
	return entry;
}

FileEntry hashed_file(base::FileId p_path, FileKind p_kind, std::string_view p_bytes) {
	FileEntry entry;
	entry.path = p_path;
	entry.kind = p_kind;
	entry.content = base::fingerprint_of(p_bytes);
	return entry;
}

std::shared_ptr<scene::SceneModel> scene_model(scene::SceneKey p_key, base::Fingerprint p_content, scene::Origin p_origin) {
	auto model = std::make_shared<scene::SceneModel>();
	model->key = std::move(p_key);
	model->content = p_content;
	model->origin = p_origin;
	model->strings = { "Level", "Node2D" };
	scene::Node root;
	root.name = 0;
	root.type = 1;
	model->nodes.push_back(root);
	return model;
}

} // namespace

TEST_CASE("A snapshot lists its files by path text, whatever order the paths were interned and the files added in") {
	base::ProjectTables tables;
	// Interned in an order unlike the text's. "." (0x2E) sorts before "/"
	// (0x2F), and UTF-8's lead bytes after every ASCII byte whether char is
	// signed or not.
	const base::FileId z = tables.paths.intern("res://z.pet");
	const base::FileId accented = tables.paths.intern("res://\xC3\xA9"
													  "cole.pet");
	const base::FileId nested = tables.paths.intern("res://b/c.pet");
	const base::FileId a = tables.paths.intern("res://a.tscn");
	const base::FileId b = tables.paths.intern("res://b.pet");
	const std::vector<base::FileId> expected = { a, b, nested, z, accented };

	std::vector<base::FileId> added = { z, accented, nested, a, b };
	std::shared_ptr<const Snapshot> built;
	for (int round = 0; round < 2; round++) {
		SnapshotBuilder builder(tables.paths, 1, Snapshot::View::Disk, no_engine());
		for (base::FileId path : added) {
			builder.set_file(text_file(path, FileKind::Script, ""));
		}
		built = builder.build();
		CHECK(built->files() == expected);
		std::reverse(added.begin(), added.end());
	}

	// Files that come and go keep the order.
	const base::FileId first = tables.paths.intern("res://0.pet");
	SnapshotBuilder over(tables.paths, *built, 2, Snapshot::View::Disk);
	over.remove_file(nested);
	over.set_file(text_file(first, FileKind::Script, ""));
	const std::shared_ptr<const Snapshot> changed = over.build();
	CHECK(changed->files() == std::vector<base::FileId>{ first, a, b, z, accented });
	CHECK(changed->file(nested) == nullptr);
	CHECK(built->files() == expected);
	CHECK(built->file(nested) != nullptr);
	CHECK(built->file(first) == nullptr);
}

TEST_CASE("A snapshot builder can be dropped without building") {
	base::ProjectTables tables;
	SnapshotBuilder builder(tables.paths, 1, Snapshot::View::Disk, no_engine());
	builder.set_file(text_file(tables.paths.intern("res://a.pet"), FileKind::Script, "extends Node\n"));
	builder.set_resource(tables.paths.intern("res://icon.png"), { "Texture2D", "" });
}

TEST_CASE("A snapshot made with with_files() shares every part it does not replace") {
	base::ProjectTables tables;
	const base::FileId player = tables.paths.intern("res://player.pet");
	const base::FileId enemy = tables.paths.intern("res://enemy.gd");
	const base::FileId level = tables.paths.intern("res://level.scn");
	const base::FileId icon = tables.paths.intern("res://icon.png");
	const base::NameId enemy_name = tables.names.intern("Enemy");

	SnapshotBuilder builder(tables.paths, 1, Snapshot::View::Disk, no_engine());
	builder.set_file(text_file(player, FileKind::Script, "extends Node\n"));
	builder.set_file(text_file(enemy, FileKind::GDScript, "extends Node\nclass_name Enemy\n"));
	const FileEntry level_entry = hashed_file(level, FileKind::BinaryScene, "level bytes");
	builder.set_file(level_entry);
	builder.set_file(hashed_file(icon, FileKind::Other, "icon bytes"));
	snapshot::ProjectSettings settings;
	settings.main_scene = level;
	settings.input_actions = { "jump" };
	builder.set_settings(settings);
	builder.set_global_classes({ { enemy_name, enemy, "GDScript", "Node", "", false, false } });
	builder.set_script_class({ enemy, enemy_name, base::FileId(), "Node" });
	builder.set_resource(icon, { "Texture2D", "" });
	builder.set_uid("uid://level", level);
	const scene::SceneKey level_key{ level, "" };
	const auto model = scene_model(level_key, level_entry.fingerprint(), scene::Origin::Engine);
	builder.set_scene_model(model);
	const std::shared_ptr<const Snapshot> disk = builder.build();

	const std::shared_ptr<const Snapshot> editor = disk->with_files(tables.paths, 2, Snapshot::View::Editor, { text_file(player, FileKind::Script, "extends Node2D\n", true) });
	CHECK(editor->revision() == 2);
	CHECK(editor->view() == Snapshot::View::Editor);
	CHECK(editor->file(player)->text->text() == "extends Node2D\n");
	CHECK(editor->file(player)->unsaved);
	CHECK(disk->file(player)->text->text() == "extends Node\n");
	CHECK(disk->revision() == 1);
	CHECK(disk->view() == Snapshot::View::Disk);

	CHECK(editor->files() == disk->files());
	CHECK(editor->file(enemy) == disk->file(enemy));
	CHECK(editor->file(level) == disk->file(level));
	CHECK(editor->file(icon) == disk->file(icon));
	CHECK(&editor->settings() == &disk->settings());
	CHECK(&editor->global_classes() == &disk->global_classes());
	CHECK(editor->global_class(enemy_name) == disk->global_class(enemy_name));
	CHECK(editor->script_class(enemy) == disk->script_class(enemy));
	CHECK(editor->resource(icon) == disk->resource(icon));
	CHECK(editor->uid_path("uid://level") == level);
	CHECK(editor->scene_model(level_key) == model);
	CHECK(&editor->engine() == &disk->engine());

	// A file the view adds goes in its place; the views under it do not see it.
	const base::FileId untitled = tables.paths.intern("res://a_new.pet");
	const std::shared_ptr<const Snapshot> session = editor->with_files(tables.paths, 3, Snapshot::View::Editor, { text_file(untitled, FileKind::Script, "", true) });
	CHECK(session->files() == std::vector<base::FileId>{ untitled, enemy, icon, level, player });
	CHECK(session->file(player) == editor->file(player));
	CHECK(editor->file(untitled) == nullptr);
	CHECK(editor->files() == disk->files());
}

TEST_CASE("The model of an unsaved scene travels with the editor's view while the view has that version of the scene") {
	base::ProjectTables tables;
	const base::FileId level = tables.paths.intern("res://level.tscn");
	const base::FileId player = tables.paths.intern("res://player.pet");
	const scene::SceneKey key{ level, "" };

	SnapshotBuilder disk_builder(tables.paths, 1, Snapshot::View::Disk, no_engine());
	disk_builder.set_file(text_file(level, FileKind::TextScene, "[gd_scene format=3]\n\n[node name=\"Level\" type=\"Node2D\"]\n"));
	disk_builder.set_file(text_file(player, FileKind::Script, "extends Node\n"));
	const std::shared_ptr<const Snapshot> disk = disk_builder.build();

	// The adapter packs the open scene's nodes when it publishes the view.
	SnapshotBuilder editor_builder(tables.paths, *disk, 2, Snapshot::View::Editor);
	FileEntry unsaved = hashed_file(level, FileKind::TextScene, "packed from the editor's nodes");
	unsaved.unsaved = true;
	editor_builder.set_file(unsaved);
	const auto model = scene_model(key, unsaved.fingerprint(), scene::Origin::Unsaved);
	editor_builder.set_scene_model(model);
	const std::shared_ptr<const Snapshot> editor = editor_builder.build();

	CHECK(editor->scene_model(key) == model);
	CHECK(editor->scene_model(key)->content == editor->file(level)->fingerprint());
	CHECK(editor->scene_model(scene::SceneKey{ level, "Sub_1" }) == nullptr);
	CHECK(disk->scene_model(key) == nullptr);

	// A language server session over the editor's view carries it too.
	const std::shared_ptr<const Snapshot> session = editor->with_files(tables.paths, 3, Snapshot::View::Editor, { text_file(player, FileKind::Script, "extends Node2D\n", true) });
	CHECK(session->scene_model(key) == model);

	// Once the view has another version of the scene, the model of the old one
	// is no longer the scene's.
	const std::shared_ptr<const Snapshot> saved = editor->with_files(tables.paths, 4, Snapshot::View::Editor, { text_file(level, FileKind::TextScene, "[gd_scene format=3]\n\n[node name=\"Level\" type=\"Node3D\"]\n") });
	CHECK(saved->scene_model(key) == nullptr);
	CHECK(editor->scene_model(key) == model);
}

TEST_CASE("A snapshot finds UIDs, global classes, resources and script classes, and lists global classes by path text") {
	base::ProjectTables tables;
	const base::FileId player = tables.paths.intern("res://player.cs");
	const base::FileId enemy = tables.paths.intern("res://enemy.gd");
	const base::FileId helper = tables.paths.intern("res://helper.gd");
	const base::FileId base_script = tables.paths.intern("res://base.gd");
	const base::FileId icon = tables.paths.intern("res://icon.png");
	const base::FileId stats = tables.paths.intern("res://stats.tres");
	const base::FileId music = tables.paths.intern("res://music.tscn");
	const base::NameId player_name = tables.names.intern("Player");
	const base::NameId enemy_name = tables.names.intern("Enemy");

	SnapshotBuilder builder(tables.paths, 1, Snapshot::View::Disk, no_engine());
	builder.set_global_classes({
			{ player_name, player, "C#", "CharacterBody2D", "", false, false },
			{ enemy_name, enemy, "GDScript", "Node2D", "res://enemy.svg", true, true },
	});
	builder.set_script_class({ helper, base::NameId(), base_script, "Node2D" });
	builder.set_resource(icon, { "Texture2D", "" });
	builder.set_resource(stats, { "Resource", "Stats" });
	builder.set_uid("uid://b6x4", icon);
	snapshot::ProjectSettings settings;
	settings.autoloads = {
		{ tables.names.intern("Music"), music, true, true },
		{ tables.names.intern("Config"), helper, false, false },
		{ tables.names.intern("Events"), enemy, true, false },
	};
	builder.set_settings(settings);
	const std::shared_ptr<const Snapshot> built = builder.build();

	REQUIRE(built->global_classes().size() == 2);
	CHECK(built->global_classes()[0].path == enemy);
	CHECK(built->global_classes()[1].path == player);
	REQUIRE(built->global_class(enemy_name) != nullptr);
	CHECK(built->global_class(enemy_name)->language == "GDScript");
	CHECK(built->global_class(enemy_name)->icon == "res://enemy.svg");
	CHECK(built->global_class(player_name)->path == player);
	CHECK(built->global_class(tables.names.intern("Missing")) == nullptr);

	REQUIRE(built->script_class(helper) != nullptr);
	CHECK(built->script_class(helper)->base_script == base_script);
	CHECK(built->script_class(helper)->native_base == "Node2D");
	CHECK(!built->script_class(helper)->global_name.is_valid());
	CHECK(built->script_class(icon) == nullptr);

	REQUIRE(built->resource(icon) != nullptr);
	CHECK(built->resource(icon)->type == "Texture2D");
	CHECK(built->resource(stats)->script_class == "Stats");
	CHECK(built->resource(helper) == nullptr);

	CHECK(built->uid_path("uid://b6x4") == icon);
	CHECK(!built->uid_path("uid://none").is_valid());

	// Autoloads stay in the order the project declares.
	REQUIRE(built->settings().autoloads.size() == 3);
	CHECK(tables.names.text(built->settings().autoloads[0].name) == "Music");
	CHECK(tables.names.text(built->settings().autoloads[1].name) == "Config");
	CHECK(tables.names.text(built->settings().autoloads[2].name) == "Events");

	// A snapshot made over it with other answers leaves its own.
	SnapshotBuilder over(tables.paths, *built, 2, Snapshot::View::Disk);
	over.set_resource(icon, { "CompressedTexture2D", "" });
	over.set_uid("uid://b6x4", stats);
	over.set_script_class({ helper, base::NameId(), base::FileId(), "Node3D" });
	const std::shared_ptr<const Snapshot> changed = over.build();
	CHECK(changed->resource(icon)->type == "CompressedTexture2D");
	CHECK(changed->resource(stats)->script_class == "Stats");
	CHECK(changed->uid_path("uid://b6x4") == stats);
	CHECK(changed->script_class(helper)->native_base == "Node3D");
	CHECK(built->resource(icon)->type == "Texture2D");
	CHECK(built->uid_path("uid://b6x4") == icon);
	CHECK(built->script_class(helper)->native_base == "Node2D");
}

TEST_CASE("The input store keeps each answer by its file and fingerprint, keeps the first answer for a key, and drops answers no live fingerprint names") {
	base::ProjectTables tables;
	const base::FileId enemy = tables.paths.intern("res://enemy.gd");
	const base::FileId icon = tables.paths.intern("res://icon.dat");
	const base::FileId level = tables.paths.intern("res://level.scn");
	const base::Fingerprint v1 = base::fingerprint_of("v1");
	const base::Fingerprint v2 = base::fingerprint_of("v2");
	snapshot::InputStore store;

	auto members = std::make_shared<snapshot::ForeignMembers>();
	members->script = enemy;
	members->source = v1;
	snapshot::ForeignProperty health;
	health.name = "health";
	health.type.variant = 2; // INT
	members->properties.push_back(health);
	store.put_foreign_members(members);
	CHECK(store.foreign_members(enemy, v1) == members);
	CHECK(store.foreign_members(enemy, v2) == nullptr);
	CHECK(store.foreign_members(icon, v1) == nullptr);

	auto again = std::make_shared<snapshot::ForeignMembers>(*members);
	again->compiled = false;
	store.put_foreign_members(again);
	CHECK(store.foreign_members(enemy, v1) == members);

	const auto info = std::make_shared<const snapshot::ResourceInfo>(snapshot::ResourceInfo{ "Curve", "" });
	store.put_resource(icon, v1, info);
	CHECK(store.resource(icon, v1) == info);
	CHECK(store.resource(icon, v2) == nullptr);
	CHECK(store.resource(enemy, v1) == nullptr);

	const auto whole = scene_model({ level, "" }, v1, scene::Origin::Engine);
	const auto embedded = scene_model({ level, "PackedScene_x" }, v1, scene::Origin::Engine);
	store.put_scene_model(whole);
	store.put_scene_model(embedded);
	CHECK(store.scene_model(level, "", v1) == whole);
	CHECK(store.scene_model(level, "PackedScene_x", v1) == embedded);
	CHECK(store.scene_model(level, "", v2) == nullptr);
	CHECK(store.scene_model(level, "Other", v1) == nullptr);

	const auto newer = std::make_shared<const snapshot::ResourceInfo>(snapshot::ResourceInfo{ "Gradient", "" });
	store.put_resource(icon, v2, newer);
	store.retain_only({ v2 });
	CHECK(store.resource(icon, v2) == newer);
	CHECK(store.resource(icon, v1) == nullptr);
	CHECK(store.foreign_members(enemy, v1) == nullptr);
	CHECK(store.scene_model(level, "", v1) == nullptr);
	CHECK(store.scene_model(level, "PackedScene_x", v1) == nullptr);
}

TEST_CASE("Threads that put and read the same answers in the input store all read the same one") {
	constexpr int THREADS = 8;
	constexpr int FILES = 64;
	base::ProjectTables tables;
	std::vector<base::FileId> scripts;
	for (int i = 0; i < FILES; i++) {
		scripts.push_back(tables.paths.intern("res://s" + std::to_string(i) + ".gd"));
	}
	const base::Fingerprint version = base::fingerprint_of("v1");
	snapshot::InputStore store;

	std::vector<std::vector<std::shared_ptr<const snapshot::ForeignMembers>>> seen(THREADS, std::vector<std::shared_ptr<const snapshot::ForeignMembers>>(FILES));
	std::vector<std::thread> threads;
	for (int t = 0; t < THREADS; t++) {
		threads.emplace_back([&, t] {
			// Each thread starts elsewhere in the same files.
			for (int i = 0; i < FILES; i++) {
				const int file = (i + t * FILES / THREADS) % FILES;
				auto members = std::make_shared<snapshot::ForeignMembers>();
				members->script = scripts[file];
				members->source = version;
				store.put_foreign_members(members);
				seen[t][file] = store.foreign_members(scripts[file], version);
			}
		});
	}
	for (std::thread &thread : threads) {
		thread.join();
	}

	for (int file = 0; file < FILES; file++) {
		const auto answer = store.foreign_members(scripts[file], version);
		REQUIRE(answer != nullptr);
		CHECK(answer->script == scripts[file]);
		for (int t = 0; t < THREADS; t++) {
			CHECK(seen[t][file] == answer);
		}
	}
}

TEST_CASE("Normalized requests are sorted by path text, then kind, without duplicates, whatever order they were made in") {
	base::ProjectTables tables;
	// Interned in an order unlike the text's.
	const base::FileId z = tables.paths.intern("res://z.gd");
	const base::FileId level = tables.paths.intern("res://level.tscn");
	const base::FileId a = tables.paths.intern("res://a.gd");
	const base::Fingerprint v1 = base::fingerprint_of("v1");
	const base::Fingerprint v2 = base::fingerprint_of("v2");

	const std::vector<snapshot::InputRequest> made = {
		snapshot::SceneModelRequest{ level, "", v1 },
		snapshot::ForeignMembersRequest{ z, v1 },
		snapshot::ResourceTypeRequest{ level, v1 },
		snapshot::ForeignMembersRequest{ a, v1 },
		snapshot::SceneModelRequest{ level, "", v1 },
		snapshot::ForeignMembersRequest{ z, v1 },
		snapshot::SceneModelRequest{ level, "Sub_1", v1 },
		snapshot::ForeignMembersRequest{ a, v2 },
	};
	// Path and kind, and everything else.
	const auto describe = [&tables](const snapshot::InputRequest &p_request, bool p_whole) {
		std::string text;
		if (const auto *foreign = std::get_if<snapshot::ForeignMembersRequest>(&p_request)) {
			text = "members " + std::string(tables.paths.text(foreign->script));
			if (p_whole) {
				text += " " + std::to_string(foreign->source.low);
			}
		} else if (const auto *resource = std::get_if<snapshot::ResourceTypeRequest>(&p_request)) {
			text = "type " + std::string(tables.paths.text(resource->path));
			if (p_whole) {
				text += " " + std::to_string(resource->content.low);
			}
		} else if (const auto *scene = std::get_if<snapshot::SceneModelRequest>(&p_request)) {
			text = "scene " + std::string(tables.paths.text(scene->path));
			if (p_whole) {
				text += "::" + scene->embedded + " " + std::to_string(scene->content.low);
			}
		}
		return text;
	};
	const auto describe_all = [&describe](const std::vector<snapshot::InputRequest> &p_requests, bool p_whole) {
		std::vector<std::string> texts;
		for (const snapshot::InputRequest &request : p_requests) {
			texts.push_back(describe(request, p_whole));
		}
		return texts;
	};

	std::vector<snapshot::InputRequest> first = made;
	snapshot::normalize(tables.paths, first);
	const std::vector<std::string> expected = {
		"members res://a.gd",
		"members res://a.gd",
		"type res://level.tscn",
		"scene res://level.tscn",
		"scene res://level.tscn",
		"members res://z.gd",
	};
	CHECK(describe_all(first, false) == expected);
	std::vector<std::string> whole = describe_all(first, true);
	std::vector<std::string> distinct = describe_all(made, true);
	std::sort(whole.begin(), whole.end());
	std::sort(distinct.begin(), distinct.end());
	distinct.erase(std::unique(distinct.begin(), distinct.end()), distinct.end());
	CHECK(whole == distinct);

	std::mt19937 random(12);
	for (int round = 0; round < 20; round++) {
		std::vector<snapshot::InputRequest> shuffled = made;
		std::shuffle(shuffled.begin(), shuffled.end(), random);
		snapshot::normalize(tables.paths, shuffled);
		CHECK(describe_all(shuffled, true) == describe_all(first, true));
	}
}

namespace {

// A few of the engine's classes in the shape ClassDB gives them, out of order.
std::vector<snapshot::EngineClass> engine_classes() {
	snapshot::EngineClass object;
	object.name = "Object";

	snapshot::EngineClass node;
	node.name = "Node";
	node.parent = "Object";
	node.can_instantiate = true;
	snapshot::EngineMethod add_child;
	add_child.name = "add_child";
	add_child.owner = "Node";
	add_child.params = { { "node", { 24, "Node", 0, "", 6 }, "" }, { "force_readable_name", { 1, "", 0, "", 6 }, "false" } };
	add_child.default_count = 1;
	add_child.return_type = { 0, "", 0, "", 6 };
	add_child.hash = 3863233950u;
	node.methods.push_back(add_child);
	snapshot::EngineProperty name;
	name.name = "name";
	name.type = { 21, "", 0, "", 6 };
	name.owner = "Node";
	name.getter = "get_name";
	name.setter = "set_name";
	node.properties.push_back(name);
	snapshot::EngineSignal child_entered;
	child_entered.name = "child_entered_tree";
	child_entered.owner = "Node";
	child_entered.params = { { "node", { 24, "Node", 0, "", 6 }, "" } };
	node.signals.push_back(child_entered);
	node.constants.push_back({ "NOTIFICATION_READY", 13, "" });
	node.enums.push_back({ "ProcessMode", false, { { "PROCESS_MODE_INHERIT", 0 }, { "PROCESS_MODE_PAUSABLE", 1 } } });

	snapshot::EngineClass input;
	input.name = "Input";
	input.parent = "Object";
	input.is_singleton = true;

	// Longer than any string kept inline, so its index entry points to the heap.
	snapshot::EngineClass generator;
	generator.name = "EditorResourcePreviewGenerator";
	generator.parent = "RefCounted";

	return { node, input, object, generator };
}

} // namespace

TEST_CASE("The engine's table finds classes by name, lists them by name, and its fingerprint follows its data alone") {
	snapshot::EngineApiTable table(engine_classes());
	std::vector<std::string> names;
	for (const snapshot::EngineClass &engine_class : table.classes()) {
		names.push_back(engine_class.name);
	}
	CHECK(names == std::vector<std::string>{ "EditorResourcePreviewGenerator", "Input", "Node", "Object" });
	REQUIRE(table.find_class("Node") != nullptr);
	CHECK(table.find_class("Node")->parent == "Object");
	CHECK(table.find_class("Node")->methods[0].params[1].default_value == "false");
	CHECK(table.find_class("Input")->is_singleton);
	CHECK(table.find_class("Nope") == nullptr);
	CHECK(table.find_class("node") == nullptr);

	// The index keeps pointing into the classes after a move.
	const base::Fingerprint fingerprint = table.fingerprint();
	snapshot::EngineApiTable moved(std::move(table));
	CHECK(moved.find_class("Node") == &moved.classes()[2]);
	CHECK(moved.find_class("EditorResourcePreviewGenerator") == &moved.classes()[0]);
	CHECK(moved.fingerprint() == fingerprint);

	std::vector<snapshot::EngineClass> reordered = engine_classes();
	std::reverse(reordered.begin(), reordered.end());
	CHECK(snapshot::EngineApiTable(std::move(reordered)).fingerprint() == fingerprint);

	using Class = snapshot::EngineClass;
	const std::vector<std::function<void(Class &)>> changes = {
		[](Class &r_class) { r_class.parent = "RefCounted"; },
		[](Class &r_class) { r_class.can_instantiate = false; },
		[](Class &r_class) { r_class.is_singleton = true; },
		[](Class &r_class) { r_class.is_extension = true; },
		[](Class &r_class) { r_class.methods[0].return_type.usage ^= 1; },
		[](Class &r_class) { r_class.methods[0].params[0].type.class_name = "Node2D"; },
		[](Class &r_class) { r_class.methods[0].params[1].default_value = "true"; },
		[](Class &r_class) { r_class.methods[0].default_count = 2; },
		[](Class &r_class) { r_class.methods[0].is_vararg = true; },
		[](Class &r_class) { r_class.methods[0].hash++; },
		[](Class &r_class) { r_class.properties[0].setter.clear(); },
		[](Class &r_class) { r_class.properties[0].writable = false; },
		[](Class &r_class) { r_class.properties[0].index = 0; },
		[](Class &r_class) { r_class.signals[0].params.clear(); },
		[](Class &r_class) { r_class.constants[0].value = 14; },
		[](Class &r_class) { r_class.constants[0].enum_name = "ProcessMode"; },
		[](Class &r_class) { r_class.enums[0].is_bitfield = true; },
		[](Class &r_class) { r_class.enums[0].values[1].second = 2; },
	};
	for (size_t i = 0; i < changes.size(); i++) {
		CAPTURE(i);
		std::vector<snapshot::EngineClass> changed = engine_classes();
		changes[i](changed[0]);
		CHECK(snapshot::EngineApiTable(std::move(changed)).fingerprint() != fingerprint);
	}
}
