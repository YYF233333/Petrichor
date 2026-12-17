#include "bytecode/opcodes.h"
#include "compiler/script_classes.h"
#include "doctest.h"
#include "helpers.h"

using namespace petrichor;
using namespace petrichor::tests;

// The scene model (spec §7) and the compilation that runs while a script is
// being loaded in the editor.

namespace {

// A Timer under the root, which has the script; `p_method` is connected to
// the timer's timeout, with `p_binds` bound.
FakeProject timer_scene(const std::string &p_method, const std::vector<compiler::SceneValue> &p_binds = {}) {
	FakeProject project;
	compiler::Scene scene;
	scene.path = "res://enemy.tscn";
	scene.nodes = { { ".", "Node3D", "res://test.pet" }, { "Timer", "Timer", "" } };
	compiler::SceneConnection connection;
	connection.signal = "timeout";
	connection.source = "Timer";
	connection.target = ".";
	connection.method = p_method;
	connection.binds = p_binds;
	scene.connections = { connection };
	project.scenes = { scene };
	return project;
}

// main.tscn of the FPS starter kit, cut down, its main scene: the HUD has the
// script, and the player is an instanced scene.
FakeProject hud_scene() {
	FakeProject project;
	compiler::Scene scene;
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

std::string hud_errors(const std::string &p_body, const FakeProject &p_project = hud_scene()) {
	return messages(compile_in("extends CanvasLayer\n\nfunc f():\n\t" + p_body + "\n", p_project));
}

} // namespace

TEST_CASE("a method connected in a scene must be pub, since the engine finds it by name (spec §10.5)") {
	CHECK(check_scenes_in("extends Node3D\n\npub func _on_timer_timeout():\n\tpass\n", timer_scene("_on_timer_timeout")).errors.empty());
	const compiler::CompileResult hidden = check_scenes_in("extends Node3D\n\nfunc _on_timer_timeout():\n\tpass\n", timer_scene("_on_timer_timeout"));
	CHECK(contains(messages(hidden), "is connected to _on_timer_timeout(), which is not pub; the engine calls only pub methods by name."));
	// Its fix edits the script the error is in.
	REQUIRE(hidden.errors.size() == 1);
	REQUIRE(hidden.errors[0].fixes.size() == 1);
	CHECK(hidden.errors[0].fixes[0].edits[0].file.empty());
	CHECK(hidden.errors[0].fixes[0].edits[0].change.new_text == "pub func _on_timer_timeout");
	// Except an override of an engine virtual, which the engine calls by its name.
	CHECK(check_scenes_in("extends Node3D\n\nfunc _ready():\n\tpass\n", timer_scene("_ready")).errors.empty());
}

TEST_CASE("a method the engine is to call by a literal name must be pub (spec §10.4)") {
	const auto errors = [](const std::string &p_visibility) {
		return messages(compile_in("extends Node\n\nfunc _ready():\n\tcall_deferred(\"reset\")\n\tvar me := self\n\tme.call_deferred(\"stop\")\n\n" + p_visibility + "func reset():\n\tpass\n\n" + p_visibility + "func stop():\n\tpass\n", FakeProject()));
	};
	CHECK(errors("pub ").empty());
	CHECK(contains(errors(""), "\"reset()\" is not pub, so the engine cannot find it by name; pass the method itself, as reset."));
	// Through an object of this class too.
	CHECK(contains(errors(""), "\"stop()\" is not pub"));
	CHECK(fixed_in("extends Node\n\nfunc _ready():\n\tvar me := self\n\tme.call_deferred(\"stop\")\n\nfunc stop():\n\tpass\n", FakeProject()) == "res://test.pet:\nextends Node\n\nfunc _ready():\n\tvar me := self\n\tme.stop.call_deferred()\n\nfunc stop():\n\tpass\n");
}

TEST_CASE("scene connections are checked against the class (spec §7.7)") {
	const char *source = "extends Node3D\n\npub func _on_timer_timeout():\n\tpass\n";
	CHECK(contains(messages(check_scenes_in(source, timer_scene("_on_missing"))), "res://enemy.tscn: the signal \"timeout\" of Timer is connected to _on_missing(), which this class does not declare."));
	const compiler::SceneValue three{ "int", "", "", 3 };
	CHECK(contains(messages(check_scenes_in(source, timer_scene("_on_timer_timeout", { three }))), "which passes 1 argument(s); _on_timer_timeout() takes 0."));
	const char *takes_int = "extends Node3D\n\npub func _on_timer_timeout(extra: int):\n\tpass\n";
	CHECK(check_scenes_in(takes_int, timer_scene("_on_timer_timeout", { three })).errors.empty());
	CHECK(contains(messages(check_scenes_in(takes_int, timer_scene("_on_timer_timeout", { { "String", "", "", 0, false, "bound" } }))), "is connected to _on_timer_timeout(), which passes String here."));
	// A method of the engine class, which the engine finds by name too; not a
	// virtual one that the class does not implement.
	CHECK(check_scenes_in(source, timer_scene("queue_free")).errors.empty());
	CHECK(contains(messages(check_scenes_in(source, timer_scene("queue_free", { three }))), "res://enemy.tscn: the signal \"timeout\" of Timer is connected to queue_free(), which passes 1 argument(s); queue_free() takes 0."));
	CHECK(contains(messages(check_scenes_in(source, timer_scene("_ready"))), "is connected to _ready(), which this class does not declare."));
	// To an instance of a scene whose root has the class.
	FakeProject instanced = timer_scene("_on_missing");
	instanced.scenes[0].nodes[0].script.clear();
	instanced.scenes[0].nodes.push_back({ "Enemy", "Node3D", "", true, "res://test.pet" });
	instanced.scenes[0].connections[0].target = "Enemy";
	const compiler::CompileResult checked = check_scenes_in(source, instanced);
	REQUIRE(checked.errors.size() == 1);
	CHECK(checked.errors[0].message == "res://enemy.tscn: the signal \"timeout\" of Timer is connected to _on_missing(), which this class does not declare.");
	CHECK(checked.errors[0].node == "Enemy");
	// To a node inside an instanced scene, as editable children allow.
	FakeProject inside = timer_scene("_on_missing");
	inside.scenes[0].nodes[0].script.clear();
	inside.scenes[0].nodes.push_back({ "Enemy", "Node3D", "", true, "", false, {}, "res://unit.tscn" });
	inside.scenes[0].connections[0].target = "Enemy/Body";
	inside.scenes.push_back({ "res://unit.tscn", { { ".", "Node3D", "" }, { "Body", "Node3D", "res://test.pet" } } });
	const compiler::CompileResult deep = check_scenes_in(source, inside);
	REQUIRE(deep.errors.size() == 1);
	CHECK(deep.errors[0].message == "res://enemy.tscn: the signal \"timeout\" of Timer is connected to _on_missing(), which this class does not declare.");
	CHECK(deep.errors[0].node == "Enemy/Body");
}

TEST_CASE("signal arguments must fit the connected method's parameters") {
	FakeProject project;
	compiler::Scene scene;
	scene.path = "res://main.tscn";
	scene.nodes = { { ".", "Node", "res://test.pet" } };
	scene.connections = { { "child_entered_tree", ".", ".", "_on_child" } };
	project.scenes = { scene };
	CHECK(check_scenes_in("extends Node\n\npub func _on_child(node: Node):\n\tpass\n", project).errors.empty());
	// A handler may accept None where the engine might pass it (spec §10.2).
	CHECK(check_scenes_in("extends Node\n\npub func _on_child(node: Node?):\n\tpass\n", project).errors.empty());
	CHECK(contains(messages(check_scenes_in("extends Node\n\npub func _on_child(node: int):\n\tpass\n", project)), "which passes Node here"));
	// The parameters of a method of the engine class too.
	project.scenes[0].connections[0].method = "set_process";
	CHECK(contains(messages(check_scenes_in("extends Node\n", project)), "res://main.tscn: the signal \"child_entered_tree\" of . is connected to set_process(), which passes Node here."));
	// Between nodes inside an instanced scene, as editable children allow.
	project.scenes[0].nodes = { { ".", "Node", "" }, { "Enemy", "Node3D", "", true, "", false, {}, "res://unit.tscn" } };
	project.scenes[0].connections = { { "child_entered_tree", "Enemy/Hurt", "Enemy/Body", "_on_child" } };
	project.scenes.push_back({ "res://unit.tscn", { { ".", "Node3D", "" }, { "Hurt", "Node3D", "" }, { "Body", "Node3D", "res://test.pet" } } });
	CHECK(contains(messages(check_scenes_in("extends Node3D\n\npub func _on_child(node: int):\n\tpass\n", project)), "res://main.tscn: the signal \"child_entered_tree\" of Enemy/Hurt is connected to _on_child(), which passes Node here."));
}

TEST_CASE("a signal declared by a script of this language is checked like the engine's (spec §4.7, §7.7)") {
	// main.tscn of the FPS starter kit connects the player's health_updated to the HUD.
	const auto checked = [](const std::string &p_signal, const std::string &p_handler, const std::string &p_visibility) {
		FakeProject project = hud_scene();
		project.add_script("res://player.pet", "extends Node3D\n" + p_visibility + "signal health_updated(health: int)\n");
		project.scenes[0].nodes[1].instance_script = "res://player.pet";
		project.scenes[0].connections = { { p_signal, "Player", "HUD", "_on_health_updated" } };
		return check_scenes_in("extends CanvasLayer\n\npub func _on_health_updated(" + p_handler + "):\n\tpass\n", project);
	};
	const auto connected = [&](const std::string &p_signal, const std::string &p_handler, const std::string &p_visibility = "pub ") {
		return messages(checked(p_signal, p_handler, p_visibility));
	};
	CHECK(connected("health_updated", "health: int").empty());
	// The engine connects it by name (spec §10.5).
	CHECK(contains(connected("health_updated", "health: int", ""), "is connected to _on_health_updated(), but that signal is not pub; the engine connects only pub signals by name."));
	// The fix of the error in the HUD's script makes the player's signal pub.
	const compiler::CompileResult hidden = checked("health_updated", "health: int", "");
	REQUIRE(hidden.errors.size() == 1);
	CHECK(hidden.errors[0].file == "res://test.pet");
	REQUIRE(hidden.errors[0].fixes.size() == 1);
	CHECK(hidden.errors[0].fixes[0].automatic());
	CHECK(hidden.errors[0].fixes[0].edits[0].file == "res://player.pet");
	// From the keyword through the name, which identifies the declaration.
	CHECK(hidden.errors[0].fixes[0].edits[0].change.old_text == "signal health_updated");
	CHECK(hidden.errors[0].fixes[0].edits[0].change.new_text == "pub signal health_updated");
	CHECK(contains(connected("health_updated", "health: String"), "which passes int here"));
	CHECK(contains(connected("health_updated", ""), "which passes 1 argument(s); _on_health_updated() takes 0."));
	CHECK(contains(connected("health_changed", "health: int"), "res://main.tscn: the signal \"health_changed\" of Player is connected to _on_health_updated(), but Player has no such signal."));
	// To a node without a script, whose engine class takes the call.
	const auto to_label = [](const std::string &p_method) {
		FakeProject project = hud_scene();
		project.scenes[0].connections = { { "pulse", "HUD", "HUD/Health", p_method } };
		return messages(check_scenes_in("extends CanvasLayer\n\npub signal pulse(value: String)\n", project));
	};
	CHECK(to_label("find_children").empty());
	CHECK(to_label("queue_free") == "3:12: res://main.tscn: the signal \"pulse\" of HUD is connected to queue_free(), which passes 1 argument(s); queue_free() takes 0.\n");
	CHECK(contains(to_label("set_process"), "is connected to set_process(), which passes String here."));
	CHECK(contains(to_label("_ready"), "is connected to _ready(), but Label has no such method."));
	// The engine class's own signals.
	CHECK(connected("ready", "").empty());
	CHECK(contains(messages(check_scenes_in("extends Node3D\n\npub func _on_timer_timeout():\n\tpass\n", [] {
		FakeProject project = timer_scene("_on_timer_timeout");
		project.scenes[0].connections[0].signal = "timed_out";
		return project;
	}())),
			"but Timer has no such signal."));
}

TEST_CASE("the members that animation tracks and synchronized properties name must be pub (spec §7.7, §10.5)") {
	// The player and the synchronizer start from their parent, the root.
	FakeProject project;
	compiler::Scene scene;
	scene.path = "res://enemy.tscn";
	scene.nodes = { { ".", "Node2D", "res://test.pet" }, { "AnimationPlayer", "AnimationPlayer", "" }, { "MultiplayerSynchronizer", "MultiplayerSynchronizer", "" } };
	scene.named_members = {
		{ "AnimationPlayer", "hit", "..", "flash_amount", false },
		{ "AnimationPlayer", "hit", "..", "flash", true },
		{ "MultiplayerSynchronizer", "", "../.", "health", false },
		// The engine's own property and method, and an override, which it finds by name.
		{ "AnimationPlayer", "hit", "..", "position", false },
		{ "AnimationPlayer", "hit", "..", "queue_free", true },
		{ "AnimationPlayer", "hit", "..", "_process", true },
	};
	project.scenes = { scene };
	const auto checked = [&](const std::string &p_visibility) {
		return check_scenes_in("extends Node2D\n\n" + p_visibility + "var flash_amount := 0.0\n" + p_visibility + "var health := 3\n\n" + p_visibility + "func flash():\n\tpass\n\nfunc _process(delta: float):\n\tpass\n", project);
	};
	CHECK(checked("pub ").errors.empty());
	const compiler::CompileResult hidden = checked("");
	REQUIRE(hidden.errors.size() == 3);
	CHECK(hidden.errors[0].message == "res://enemy.tscn: the animation \"hit\" of AnimationPlayer animates \"flash_amount\" of the root, which is not pub; the engine finds only pub properties by name.");
	CHECK(hidden.errors[1].message == "res://enemy.tscn: MultiplayerSynchronizer synchronizes \"health\" of the root, which is not pub; the engine finds only pub properties by name.");
	CHECK(hidden.errors[2].message == "res://enemy.tscn: the animation \"hit\" of AnimationPlayer calls flash() on the root, which is not pub; the engine calls only pub methods by name.");
	CHECK((hidden.errors[0].scene == "res://enemy.tscn" && hidden.errors[0].node == "."));

	// A scene that instances the script's scene animates it from outside.
	compiler::Scene level;
	level.path = "res://level.tscn";
	level.nodes = { { ".", "Node2D", "" }, { "Enemy", "Node2D", "", true, "res://test.pet" }, { "Cutscene", "AnimationPlayer", "" } };
	level.nodes[1].instance = "res://enemy.tscn";
	level.named_members = { { "Cutscene", "intro", "../Enemy", "speed", false } };
	project.scenes = { { "res://enemy.tscn", { { ".", "Node2D", "res://test.pet" } } }, level };
	const compiler::CompileResult outer = check_scenes_in("extends Node2D\n\nvar speed := 1.0\n", project);
	REQUIRE(outer.errors.size() == 1);
	CHECK(outer.errors[0].message == "res://level.tscn: the animation \"intro\" of Cutscene animates \"speed\" of Enemy, which is not pub; the engine finds only pub properties by name.");
	CHECK((outer.errors[0].scene == "res://level.tscn" && outer.errors[0].node == "Enemy"));
}

TEST_CASE("a track or a synchronized property names a member that its node's class has (spec §7.7)") {
	FakeProject project;
	compiler::Scene scene;
	scene.path = "res://enemy.tscn";
	scene.nodes = { { ".", "Node2D", "res://test.pet" }, { "AnimationPlayer", "AnimationPlayer", "" }, { "MultiplayerSynchronizer", "MultiplayerSynchronizer", "" } };
	scene.named_members = {
		{ "AnimationPlayer", "hit", "..", "flash_amont", false },
		{ "AnimationPlayer", "hit", "..", "flsh", true },
		{ "MultiplayerSynchronizer", "", "..", "helth", false },
		// A name the engine class may take without listing it.
		{ "AnimationPlayer", "hit", "..", "metadata/glow", false },
		// A virtual method that the class does not implement, which has no MethodBind.
		{ "AnimationPlayer", "hit", "..", "_ready", true },
	};
	project.scenes = { scene };
	const std::string errors = messages(check_scenes_in("extends Node2D\n\npub var flash_amount := 0.0\n", project));
	CHECK(contains(errors, "res://enemy.tscn: the animation \"hit\" of AnimationPlayer animates \"flash_amont\" of the root, which this class does not declare."));
	CHECK(contains(errors, "res://enemy.tscn: the animation \"hit\" of AnimationPlayer calls flsh() on the root, which this class does not declare."));
	CHECK(contains(errors, "res://enemy.tscn: the animation \"hit\" of AnimationPlayer calls _ready() on the root, which this class does not declare."));
	CHECK(contains(errors, "res://enemy.tscn: MultiplayerSynchronizer synchronizes \"helth\" of the root, which this class does not declare."));
	CHECK(!contains(errors, "glow"));
	// A class with _set() takes any name.
	const std::string taking = messages(check_scenes_in("extends Node2D\n\nfunc _set(property: StringName, value: Variant) -> bool:\n\treturn false\n", project));
	CHECK((contains(taking, "flsh") && !contains(taking, "flash_amont")));
}

TEST_CASE("$X has the class of the node at that path in the scenes that use the script (spec §7.1)") {
	// scripts/hud.gd of the FPS starter kit, with the parameter annotated.
	const char *hud = "extends CanvasLayer\n\nfunc _on_health_updated(health: int):\n\t$Health.text = str(health) + \"%\"\n";
	const compiler::CompileResult result = compile_in(hud, hud_scene());
	REQUIRE_MESSAGE(result.ok(), messages(result));
	// Checked again at run time, in case the tree has changed since.
	REQUIRE(result.module.classes.size() == 1);
	CHECK(result.module.classes[0].name == "Label");

	CHECK(hud_errors("$\"Health\".text = \"\"").empty());
	// A keyword names a node, as in GDScript (modules/gdscript/gdscript_tokenizer.cpp:213-258; ed1daf0).
	CHECK(!contains(hud_errors("$await.free()"), "Expected"));
	CHECK(contains(hud_errors("$Crosshair.text = \"\""), "TextureRect has no property \"text\""));
	CHECK(contains(hud_errors("var n: Node3D = $Health"), "Cannot assign a value of type Label as Node3D"));
}

TEST_CASE("$X of a node with a script of this language has the script's class") {
	FakeProject project = hud_scene();
	project.add_script("res://bar.pet", "extends Control\nclass_name Bar\n\npub func fill(x: float):\n\tpass\n", "Bar");
	project.scenes[0].nodes.push_back({ "HUD/Bar", "Control", "res://bar.pet" });
	const compiler::CompileResult result = compile_in("extends CanvasLayer\n\nfunc f():\n\t$Bar.fill(0.5)\n", project);
	REQUIRE_MESSAGE(result.ok(), messages(result));
	REQUIRE(result.module.classes.size() == 1);
	CHECK(result.module.classes[0].script == "res://bar.pet");
	CHECK(contains(hud_errors("$Bar.fill(\"full\")", project), "Cannot pass a value of type String as float"));
}

TEST_CASE("$X of a node with a GDScript script has the script's class (spec §11.1)") {
	FakeProject project = hud_scene();
	compiler::ForeignClass meter;
	meter.native = "Control";
	compiler::EngineMethod fill;
	fill.name = "fill";
	fill.owner = "res://meter.gd";
	fill.params = { { "amount", compiler::Type::of(compiler::TypeKind::Float) } };
	fill.return_type = compiler::Type::of(compiler::TypeKind::Void);
	meter.methods = { fill };
	project.foreign["res://meter.gd"] = meter;
	project.global_classes["Meter"] = "res://meter.gd";
	project.scenes[0].nodes.push_back({ "HUD/Meter", "Control", "res://meter.gd" });
	CHECK(hud_errors("$Meter.fill(0.5)\n\tvar m: Meter = $Meter\n\tvar c: Control = $Meter", project).empty());
	CHECK(contains(hud_errors("$Meter.fill(\"full\")", project), "Cannot pass a value of type String as float"));
	// One that cannot be read keeps its engine class.
	project.scenes[0].nodes.push_back({ "HUD/Broken", "Label", "res://broken.gd" });
	CHECK(hud_errors("$Broken.text = \"\"", project).empty());
}

// Spec §7.4.
TEST_CASE("preload() of a scene is a PackedScene of the scene's root") {
	FakeProject project;
	project.add_script("res://objects/impact.pet", "extends Node3D\n\npub func play_shot():\n\tpass\n");
	compiler::Scene impact;
	impact.path = "res://objects/impact.tscn";
	impact.nodes = { { ".", "Node3D", "res://objects/impact.pet" } };
	compiler::Scene platform;
	platform.path = "res://objects/platform.tscn";
	platform.nodes = { { ".", "Node3D", "" } };
	compiler::Scene legacy;
	legacy.path = "res://objects/legacy.tscn";
	legacy.nodes = { { ".", "Node3D", "res://objects/legacy.gd" } };
	compiler::Scene flat;
	flat.path = "res://objects/flat.tscn";
	flat.nodes = { { ".", "Node2D", "" } };
	project.scenes = { impact, platform, legacy, flat };
	const auto errors = [&](const std::string &p_body) {
		return messages(compile_in("extends Node\n\nfunc f(path: String):\n\t" + p_body + "\n", project));
	};

	// The class of the root's script, when it has one of this language.
	CHECK(errors("var shot := preload(\"res://objects/impact.tscn\").instantiate()\n\tshot.play_shot()").empty());
	CHECK(contains(errors("var n: Label = preload(\"res://objects/impact.tscn\").instantiate()"), "Cannot assign a value of type res://objects/impact.pet as Label"));
	CHECK(errors("var s: PackedScene[Node3D] = preload(\"res://objects/platform.tscn\")").empty());
	CHECK(errors("var n: Node3D = preload(\"res://objects/legacy.tscn\").instantiate()").empty());
	// Relative to the script's directory, and simplified as the engine does.
	CHECK(errors("var s: PackedScene[Node3D] = preload(\"objects/platform.tscn\")").empty());
	CHECK(errors("var s: PackedScene[Node3D] = preload(\"./objects/../objects/platform.tscn\")").empty());
	CHECK(errors("var s: PackedScene[Node3D] = preload(\"res://objects//platform.tscn\")").empty());
	// Scenes of other roots have the scene of the class both extend, as
	// tanks-of-freedom-ii's heroes (scenes/map/templates.gd:755-768).
	CHECK(errors("var s := [preload(\"res://objects/impact.tscn\"), preload(\"res://objects/flat.tscn\")]\n\tvar t: Array[PackedScene[Node]] = s").empty());

	CHECK(contains(errors("var s := preload(\"res://missing.tscn\")"), "There is no scene at res://missing.tscn."));
	// Other resources take the class their file loads as, or their script's
	// (modules/gdscript/gdscript_analyzer.cpp:4757-4780).
	project.resources["res://icon.png"] = { "Texture2D", "" };
	project.resources["res://odd.bin"] = { "", "" };
	project.add_script("res://weapon.pet", "class_name Weapon\nextends Resource\n@export pub var damage := 1\n", "Weapon");
	project.resources["res://rifle.tres"] = { "Resource", "Weapon" };
	project.uids["uid://b4icon"] = "res://icon.png";
	CHECK(errors("var t: Texture2D = preload(\"res://icon.png\")\n\tvar w: int = preload(\"res://rifle.tres\").damage\n\tvar u: Texture2D = preload(\"uid://b4icon\")").empty());
	CHECK(contains(errors("var t: Label = preload(\"res://icon.png\")"), "Cannot assign a value of type Texture2D as Label"));
	CHECK(contains(errors("var t := preload(\"res://missing.png\")"), "There is no resource at res://missing.png."));
	CHECK(contains(errors("var t := preload(\"uid://nope\")"), "There is no resource with the uid uid://nope."));
	CHECK(contains(errors("var t := preload(\"res://odd.bin\")"), "The file at res://odd.bin is not a resource the engine knows."));
	CHECK(contains(errors("var t := preload(\"res://missing.pet\")"), "There is no script of this language at res://missing.pet."));
	CHECK(contains(errors("var t := preload(\"res://missing.gd\")"), "There is no script at res://missing.gd, or it cannot be loaded."));
	CHECK(contains(errors("var s := preload(path)"), "preload() takes one literal path, a String."));
	CHECK(contains(errors("var s := preload(&\"res://objects/platform.tscn\")"), "preload() takes one literal path, a String."));

	// A constant that the class loads as it loads, also in a function body.
	const compiler::CompileResult result = compile_in("extends Node\n\nfunc f():\n\tvar s := preload(\"res://objects/platform.tscn\")\n", project);
	REQUIRE_MESSAGE(result.ok(), messages(result));
	CHECK(result.module.engine_calls.empty());
	const auto loads = [](const bytecode::Module &p_module, const bytecode::Function &p_function) {
		return p_module.constants[p_function.code[find_instruction(p_function, bytecode::Op::LOAD_RESOURCE) + 3]].s == "res://objects/platform.tscn";
	};
	CHECK(loads(result.module, result.module.functions[result.module.constants_function]));
	find_instruction(function_named(result.module, "f"), bytecode::Op::CONST_VALUE);

	// Scenes are not read while loading; a pub constant still holds the
	// preload, which GDScript reads by name (spec §11.3), and loads it then.
	CHECK(compile_in("extends Node\nvar s = preload(\"res://missing.tscn\")\n", project, true).ok());
	const compiler::CompileResult loading = compile_in("extends Node\npub const SCENE = preload(\"res://objects/platform.tscn\")\npub const SCENES = [preload(\"res://objects/platform.tscn\"), 1]\n", project, true);
	REQUIRE_MESSAGE(loading.ok(), messages(loading));
	CHECK(loading.module.constants_function == -1);
	CHECK((loading.module.named_constants[0].reflected >= 0 && loading.module.named_constants[1].reflected >= 0));
	CHECK(loads(loading.module, loading.module.functions[loading.module.reflected_function]));
}

TEST_CASE("load() of a literal path in the project is typed as preload() types it (spec §7.4)") {
	FakeProject project;
	project.add_script("res://objects/impact.pet", "extends Node3D\n\npub func play_shot():\n\tpass\n");
	compiler::Scene impact;
	impact.path = "res://objects/impact.tscn";
	impact.nodes = { { ".", "Node3D", "res://objects/impact.pet" } };
	project.scenes = { impact };
	project.resources["res://icon.png"] = { "Texture2D", "" };
	project.resources["res://units/unit.gd"] = { "GDScript", "" };
	const auto errors = [&](const std::string &p_body) {
		return messages(compile_in("extends Node\n\nfunc f(path: String):\n\t" + p_body + "\n", project));
	};
	CHECK(errors("load(\"res://objects/impact.tscn\").instantiate().play_shot()\n\tvar t: Texture2D = load(\"icon.png\")\n\tvar s: GDScript = load(\"res://units/unit.gd\")").empty());
	// A path the project does not have, or outside it, or known at run time.
	CHECK(contains(errors("var s: PackedScene = load(\"res://missing.tscn\")"), "Cannot assign a value of type Resource? as PackedScene"));
	CHECK(contains(errors("var s: Resource = load(\"user://save.tres\")"), "Cannot assign a value of type Resource? as Resource"));
	CHECK(contains(errors("var s: PackedScene = load(path)"), "Cannot assign a value of type Resource? as PackedScene"));
	// Checked at run time, which a failed load does not pass.
	const compiler::CompileResult result = compile_in("extends Node\n\nfunc f():\n\tvar t := load(\"res://icon.png\")\n", project);
	REQUIRE_MESSAGE(result.ok(), messages(result));
	find_instruction(function_named(result.module, "f"), bytecode::Op::CHECK_OBJECT);
}

// As deck_builder_tutorial's run.gd passes its views' scenes to
// _change_view(scene: PackedScene) and assigns their members after
// (scenes/run/run.gd:99-108, 160-165).
TEST_CASE("a PackedScene[S] that goes where a wider PackedScene is expected may leave instantiate() nothing that one does not ask for (spec §7.4)") {
	FakeProject project;
	project.add_script("res://battle.pet", "class_name Battle\nextends Node2D\n@export pub var stats: Resource\n@export pub var music: Resource\n@export pub var relics: Node\npub var target: Node\n", "Battle");
	compiler::Scene battle;
	battle.path = "res://battle.tscn";
	battle.nodes = { { ".", "Node2D", "res://battle.pet" } };
	battle.nodes[0].properties = { { "music", compiler::SceneValue{ "Object", "Resource" } } };
	project.scenes = { battle };
	const auto checked = [&](const std::string &p_body) {
		return compile_in("extends Node\nconst BATTLE := preload(\"res://battle.tscn\")\n\nfunc change(scene: PackedScene) -> void:\n\tprint(scene)\n\nfunc f(s: PackedScene[Battle]) -> void:\n\t" + p_body + "\n", project);
	};
	// What a scene known statically does not give; of another, what is not exported.
	const compiler::CompileResult known = checked("change(BATTLE)");
	REQUIRE(known.errors.size() == 1);
	CHECK(known.errors[0].message == "res://battle.tscn leaves \"stats\", \"relics\" and \"target\" to instantiate(), but a PackedScene does not ask for them.");
	REQUIRE(known.errors[0].fixes.size() == 2);
	CHECK(known.errors[0].fixes[0].title == "Write Resource?, Node?");
	CHECK(known.errors[0].fixes[1].title == "Mark them @late");
	CHECK(known.errors[0].fixes[1].edits.size() == 3);
	CHECK(contains(messages(checked("change(s)")), "A PackedScene[Battle] leaves \"target\" to instantiate(), but a PackedScene does not ask for it."));
	CHECK(contains(messages(checked("var t: PackedScene[Node2D] = s")), "A PackedScene[Battle] leaves \"target\" to instantiate(), but a PackedScene[Node2D] does not ask for it."));
	CHECK(messages(checked("var t: PackedScene[Battle] = s\n\tadd_child(t.instantiate(target = self))")).empty());
}

TEST_CASE("instantiate() of a scene known statically takes the exports it does not assign; so may no PackedScene[T] it converts to (spec §7.4)") {
	FakeProject project;
	project.add_script("res://enemy.pet", "class_name Enemy\nextends Node3D\n@export pub var player: Node3D\n@export pub var camera: Node3D\npub var target: Node\n", "Enemy");
	compiler::Scene enemy;
	enemy.path = "res://enemy.tscn";
	enemy.nodes = { { ".", "Node3D", "res://enemy.pet" } };
	compiler::SceneValue path;
	path.type = "NodePath";
	path.text = ".";
	path.to_nodes = true;
	enemy.nodes[0].properties = { { "camera", path } };
	project.scenes = { enemy };
	const auto errors = [&](const std::string &p_body) {
		return messages(compile_in("extends Node\nconst ENEMY := preload(\"res://enemy.tscn\")\n\nfunc f(p: Node3D):\n\t" + p_body + "\n", project));
	};
	CHECK(errors("var e := ENEMY.instantiate(player = p, target = self)").empty());
	const char *needs = "instantiate() needs player = ..., an export of Enemy that must be assigned and res://enemy.tscn does not assign.";
	CHECK(contains(errors("var e := ENEMY.instantiate(target = self)"), needs));
	CHECK(contains(errors("var e := preload(\"res://enemy.tscn\").instantiate(target = self)"), needs));
	CHECK(contains(errors("var e := load(\"res://enemy.tscn\").instantiate(target = self)"), needs));
	// A variable or a parameter is not known statically: instantiate()
	// asks only for the members of T that are not exported.
	const char *player = "res://enemy.tscn leaves \"player\" to instantiate(), but a PackedScene[Enemy] does not ask for it.";
	CHECK(contains(errors("var s := ENEMY"), player));
	CHECK(contains(errors("var s := [ENEMY]"), player));
	CHECK(contains(errors("var s := {1: ENEMY}"), player));
	CHECK(contains(errors("var g := func(): return ENEMY"), player));
	project.scenes[0].nodes[0].properties.push_back({ "player", path });
	CHECK(errors("var s: PackedScene[Enemy] = ENEMY\n\tvar e := s.instantiate(target = self)").empty());
	// Wherever it converts, as Enemy's "target" is no member of Node3D.
	const char *target = "res://enemy.tscn leaves \"target\" to instantiate(), but a PackedScene[Node3D] does not ask for it.";
	CHECK(contains(errors("g(ENEMY)\n\nfunc g(s: PackedScene[Node3D]):\n\tpass"), target));
	CHECK(contains(errors("pass\n\nfunc g() -> PackedScene[Node3D]:\n\treturn ENEMY"), target));
	CHECK(contains(errors("pass\n\nfunc g(s: PackedScene[Node3D] = ENEMY):\n\tpass"), target));
	CHECK(contains(errors("var c := p.is_inside_tree()\n\tvar s: PackedScene[Node3D] = ENEMY if c else ENEMY"), target));
	CHECK(contains(errors("set_deferred(\"wave\", ENEMY)\n\n@export pub var wave: PackedScene[Node3D]"), target));
	// Nor may a scene that a scene stores for an export, which that scene's
	// check reports.
	compiler::Scene level;
	level.path = "res://level.tscn";
	level.nodes = { { ".", "Node", "" }, { "Spawner", "Node", "res://test.pet" } };
	compiler::SceneValue stored;
	stored.type = "Object";
	stored.class_name = "PackedScene";
	stored.path = enemy.path;
	level.nodes[1].properties = { { "wave", stored } };
	project.scenes.push_back(level);
	const compiler::CompileResult spawner = check_scenes_in("extends Node\n@export pub var wave: PackedScene[Node3D]\n", project);
	REQUIRE(spawner.errors.size() == 1);
	CHECK(spawner.errors[0].message == "res://level.tscn: \"wave\" of Spawner holds res://enemy.tscn, which leaves \"target\" to instantiate(), but a PackedScene[Node3D] does not ask for it.");
	CHECK((spawner.errors[0].scene == level.path && spawner.errors[0].node == "Spawner"));
	CHECK(check_scenes_in("extends Node\n@export pub var wave: PackedScene[Enemy]\n", project).errors.empty());
	// Nor one whose root is no T.
	CHECK(messages(check_scenes_in("extends Node\n@export pub var wave: PackedScene[Timer]\n", project)) == "2:17: res://level.tscn: the value stored for \"wave\" of Spawner does not fit its type: expected PackedScene[Timer], found PackedScene[Enemy].\n");
	// One whose root the project does not show, as a model not imported yet,
	// is checked as instantiate() gives its root.
	project.scenes.back().nodes[1].properties[0].second.path = "res://models/blaster.glb";
	CHECK(check_scenes_in("extends Node\n@export pub var wave: PackedScene[Timer]\n", project).errors.empty());
}

// Spec §7.6.
TEST_CASE("a preload whose file loads the script again is an error") {
	FakeProject project;
	compiler::Scene own;
	own.path = "res://own.tscn";
	own.nodes = { { ".", "Node", "res://test.pet" } };
	compiler::Scene other;
	other.path = "res://other.tscn";
	other.nodes = { { ".", "Node", "res://other.gd" } };
	compiler::Scene plain;
	plain.path = "res://plain.tscn";
	plain.nodes = { { ".", "Node", "" } };
	project.scenes = { own, other, plain };
	project.loads["res://own.tscn"] = { "res://test.pet" };
	project.loads["res://other.tscn"] = { "res://other.gd", "res://plain.tscn" };
	project.sources["res://other.gd"] = "extends Node\n\nconst BACK = preload(\"own.tscn\")\n";
	project.add_script("res://child.pet", "extends \"res://test.pet\"\n");
	const auto errors = [&](const std::string &p_preload) {
		return messages(compile_in("extends Node\n\nconst S = preload(\"" + p_preload + "\")\n\n\nfunc _ready() -> void:\n\tprint(S)\n", project));
	};
	CHECK(errors("res://plain.tscn").empty());
	CHECK(contains(errors("res://own.tscn"), "This preload loads this script again (res://own.tscn -> res://test.pet); load one of them with load() where it is used."));
	CHECK(contains(errors("res://other.tscn"), "(res://other.tscn -> res://other.gd -> res://own.tscn -> res://test.pet)"));
	CHECK(contains(errors("res://child.pet"), "(res://child.pet -> res://test.pet)"));
	CHECK(contains(errors("res://test.pet"), "(res://test.pet)"));
}

// Spec §2.1, §7.6, in the shape of tanks-of-freedom-ii's board, which
// preloads its abilities and passes itself to them.
TEST_CASE("a preload constant used only as a type is no edge of a load cycle; a container built as the class loads is one") {
	FakeProject project;
	const std::string board = "extends Node\n\nvar abilities = preload(\"res://abilities.pet\").new(self)\n";
	const auto board_errors = [&](const std::string &p_abilities) {
		project.add_script("res://abilities.pet", "extends RefCounted\n\nconst Board = preload(\"res://test.pet\")\n" + p_abilities);
		return messages(compile_in(board, project));
	};
	CHECK(board_errors("\nvar board: Board\n\n\npub func _init(p_board: Board) -> void:\n\tboard = p_board\n\n\nfunc is_board(x: Variant) -> bool:\n\treturn x is Board\n").empty());
	CHECK(contains(board_errors("\n\npub func _init(_p_board: Node) -> void:\n\tprint(Board.new())\n"), "This preload loads this script again (res://abilities.pet -> res://test.pet)"));
	CHECK(contains(board_errors("\nstatic var all: Array[Board] = []\n\n\npub func _init(_p_board: Node) -> void:\n\tpass\n"), "This preload loads this script again (res://abilities.pet -> res://test.pet)"));
	// A container of a class of its own file is built once the file's
	// scripts are registered, in a static initializer or a constant.
	CHECK(messages(compile_in("extends Node\n\nconst Me = preload(\"res://test.pet\")\n\nstatic var all: Array[Me] = []\nconst NONE: Array[Me] = []\n", project)).empty());

	project.add_script("res://board.pet", "extends Node\n\nvar abilities = preload(\"res://test.pet\").new()\n");
	CHECK(contains(messages(compile_in("extends RefCounted\n\nconst Board = preload(\"res://board.pet\")\n\nstatic var all: Array[Board] = []\n", project)), "A container of this class is built as the class loads, which loads this script again (res://board.pet -> res://test.pet); build it where it is used."));
	// A constant copied from another file's preload, and a global class of
	// this language that GDScript names, load what they name.
	project.add_script("res://units.pet", "class_name Units extends RefCounted\n\npub const Home = preload(\"res://board.pet\")\n", "Units");
	CHECK(contains(messages(compile_in("extends RefCounted\n\nconst Home = Units.Home\n\n\nfunc _init() -> void:\n\tprint(Home)\n", project)), "(res://board.pet -> res://test.pet)"));
	project.global_classes["Board"] = "res://board.pet";
	project.sources["res://hud.gd"] = "extends Node\n\nvar board: Board\n";
	compiler::ForeignClass hud;
	hud.native = "Node";
	project.foreign["res://hud.gd"] = hud;
	CHECK(contains(messages(compile_in("extends RefCounted\n\nconst Hud = preload(\"res://hud.gd\")\n\n\nfunc _init() -> void:\n\tprint(Hud)\n", project)), "(res://hud.gd -> res://board.pet -> res://test.pet)"));
}

// Spec §7.6: a container whose key or element is an enum of another file's
// class holds ints, and building it loads no script: in the engine,
// `const W: Dictionary[B.P, float] = {B.P.X: 1.0}` left b.pet unloaded
// (12-17, build/check-crash-evidence/out/enumkey-*). Such a type is no edge of
// a load cycle, in a constant or in the static initialization; an inner class
// of that file is one.
TEST_CASE("a container of an enum of another file's class is no edge of a load cycle; one of its inner class is") {
	FakeProject project;
	project.add_script("res://b.pet", "class_name B\nextends RefCounted\n\npub enum P { X, Y }\n\npub class Inner:\n\tpass\n\nconst SS = preload(\"res://test.pet\")\n\n\nstatic func weight() -> int:\n\treturn SS.W.size()\n", "B");
	const std::string cycle = "(res://b.pet -> res://test.pet)";
	for (const std::string code : { "pub const W: Dictionary[B.P, float] = {B.P.X: 1.0}\n", "pub const W: Array[B.P] = []\n", "pub const W: Dictionary[int, B.P] = {}\n", "pub const W := 1\nstatic var all: Array[B.P] = []\n" }) {
		const std::string found = messages(compile_in("class_name T\nextends RefCounted\n\n" + code, project));
		CHECK_MESSAGE(found.empty(), code, found);
	}
	CHECK(contains(messages(compile_in("class_name T\nextends RefCounted\n\npub const W: Array[B.Inner] = []\n", project)), cycle));
	CHECK(contains(messages(compile_in("class_name T\nextends RefCounted\n\npub const W := 1\nstatic var all: Array[B.Inner] = []\n", project)), cycle));

	// Nor is it in what the build lists for the run-time check.
	project.sources["res://test.pet"] = "class_name T\nextends RefCounted\n\npub const W: Dictionary[B.P, float] = {B.P.X: 1.0}\n";
	project.global_classes["T"] = "res://test.pet";
	compiler::ScriptClasses classes(fake_engine(), &project);
	CHECK(classes.loaded_by_loader("res://test.pet").empty());
	project.sources["res://test.pet"] = "class_name T\nextends RefCounted\n\npub const W: Array[B.Inner] = []\n";
	compiler::ScriptClasses again(fake_engine(), &project);
	CHECK(again.loaded_by_loader("res://test.pet") == std::vector<std::string>{ "res://b.pet" });
}

namespace {

// The shape of build/repro-cycle/static (12-15): res://foo.gd, of the GDScript
// class Foo, names the class A of res://test.pet, which GDScript's analyzer
// loads as it compiles foo.gd (spec §7.6).
FakeProject foo_names_back(const std::string &p_foo_code = "func take(a: A) -> void:\n\tpass\n") {
	FakeProject project;
	project.global_classes["A"] = "res://test.pet";
	project.global_classes["Foo"] = "res://foo.gd";
	project.sources["res://foo.gd"] = "class_name Foo\nextends RefCounted\n\nconst SIZE := 4\n\n\nstatic func make() -> int:\n\treturn SIZE\n\n\n" + p_foo_code;
	compiler::ForeignClass foo;
	foo.native = "RefCounted";
	compiler::EngineMethod make;
	make.name = "make";
	make.owner = "res://foo.gd";
	make.is_static = true;
	make.return_type = compiler::Type::of(compiler::TypeKind::Int);
	foo.methods = { make };
	foo.constants = { { "SIZE", compiler::Type::of(compiler::TypeKind::Int), false, "res://foo.gd" } };
	project.foreign["res://foo.gd"] = foo;
	return project;
}

std::string a_errors(const std::string &p_code, const FakeProject &p_project) {
	return messages(compile_in("class_name A\nextends RefCounted\n\n" + p_code, p_project));
}

const char *const FOO_CYCLE = "and its script loads this script again (res://foo.gd -> res://test.pet); evaluate it once the class has loaded, or migrate a GDScript file of the cycle too.";

} // namespace

// Spec §7.6, §11.1. Run as a game, loading a.pet first ended the process at
// 0xC0000005, as GDScript's analyzer called a method on the null that the
// engine gave it for a.pet (build/repro-cycle/out-static-first-a-official.txt).
TEST_CASE("a class of another language that the static initialization evaluates is an edge of a load cycle") {
	const FakeProject project = foo_names_back();
	CHECK(contains(a_errors("static var size: int = Foo.SIZE\n", project), std::string("4:24: Foo is evaluated as the class loads ") + FOO_CYCLE));
	CHECK(contains(a_errors("static var made: int = 0\n\n\nstatic func _static_init() -> void:\n\tmade = Foo.make()\n", project), std::string("8:9: Foo is evaluated as the class loads ") + FOO_CYCLE));
	CHECK(contains(a_errors("class Inner:\n\tstatic var made: Foo? = Foo.new()\n", project), std::string("5:26: Foo is evaluated as the class loads ") + FOO_CYCLE));
	// Names that are not evaluated as the class loads.
	CHECK(a_errors("func size() -> int:\n\treturn Foo.SIZE\n", project).empty());
	CHECK(a_errors("static var size := func() -> int: return Foo.SIZE\n", project).empty());
	CHECK(a_errors("static var none: Foo? = None\nstatic var seen: bool = RefCounted.new() is Foo\n", project).empty());
	// No cycle when the GDScript class does not name this one.
	CHECK(a_errors("static var size: int = Foo.SIZE\n", foo_names_back("func take() -> void:\n\tpass\n")).empty());
}

// Spec §7.6. Five of the cycles that corpus v3 has are reached only through a
// static function's call (2026-12-15).
TEST_CASE("the static initialization's edges include those of the calls known statically and of the classes of this language that it loads") {
	FakeProject project = foo_names_back();
	CHECK(contains(a_errors("static var size: int = _size()\n\n\nstatic func _size() -> int:\n\treturn Foo.SIZE\n", project), std::string("4:24: This evaluates Foo as the class loads, at res://test.pet:8, ") + FOO_CYCLE));
	project.add_script("res://util.pet", "class_name Util\nextends RefCounted\n\n\npub static func size() -> int:\n\treturn Foo.SIZE\n\n\nfunc later() -> int:\n\treturn Foo.SIZE\n", "Util");
	project.add_script("res://maker.pet", "class_name Maker\nextends RefCounted\n\nvar size: int = Foo.SIZE\n", "Maker");
	project.add_script("res://holder.pet", "class_name Holder\nextends RefCounted\n\npub static var SIZE: int = Foo.SIZE\n", "Holder");
	CHECK(contains(a_errors("static var size: int = Util.size()\n", project), std::string("4:24: This evaluates Foo as the class loads, at res://util.pet:6, ") + FOO_CYCLE));
	CHECK(contains(a_errors("static var made: Maker = Maker.new()\n", project), std::string("4:26: This evaluates Foo as the class loads, at res://maker.pet:4, ") + FOO_CYCLE));
	CHECK(contains(a_errors("static var size: int = Holder.SIZE\n", project), std::string("4:24: This evaluates Foo as the class loads, at res://holder.pet:4, ") + FOO_CYCLE));
	// An instance method runs after the class has loaded, and a local of the
	// name is no class.
	CHECK(a_errors("static var util: Util = Util.new()\n", project).empty());
	CHECK(a_errors("static var size: int = _size()\n\n\nstatic func _size() -> int:\n\tvar Foo := 3\n\treturn Foo\n", project).empty());
}

// Spec §4.8: a static variable read or written through a subclass's name
// loads the subclass, though the base declares it, so the subclass's static
// initialization adds its edges (§7.6); through the base's name it does not.
TEST_CASE("a static variable that a class inherits, used through its name, loads that class and its edges") {
	FakeProject project = foo_names_back();
	project.add_script("res://base.pet", "class_name Base\nextends RefCounted\n\npub static var x := 1\n", "Base");
	project.add_script("res://sub.pet", "class_name Sub\nextends Base\n\nstatic var size: int = Foo.SIZE\n", "Sub");
	CHECK(contains(a_errors("static var size: int = Sub.x\n", project), std::string("4:24: This evaluates Foo as the class loads, at res://sub.pet:4, ") + FOO_CYCLE));
	CHECK(contains(a_errors("static func _static_init() -> void:\n\tSub.x = 2\n", project), std::string("5:2: This evaluates Foo as the class loads, at res://sub.pet:4, ") + FOO_CYCLE));
	CHECK(a_errors("static var size: int = Base.x\n\n\nstatic func _static_init() -> void:\n\tBase.x = 2\n", project).empty());
}

// Spec §7.6. GDScript compiles each GDScript script that a script it
// compiles depends on, by a global class name or an autoload's name
// (modules/gdscript/gdscript_cache.cpp:419-438; 6b1d992), as
// build/repro-cycle/static's mid.gd showed (12-15).
TEST_CASE("GDScript closes a load cycle through the GDScript classes and autoloads that it names") {
	FakeProject project = foo_names_back("func mid() -> int:\n\treturn Mid.N\n");
	project.global_classes["Mid"] = "res://mid.gd";
	project.sources["res://mid.gd"] = "class_name Mid\nextends RefCounted\n\nconst N := 1\n\n\nfunc take(a: A) -> void:\n\tpass\n";
	CHECK(contains(a_errors("static var size: int = Foo.SIZE\n", project), "(res://foo.gd -> res://mid.gd -> res://test.pet)"));
	FakeProject autoload = foo_names_back("func ping() -> void:\n\tGlobal.ping()\n");
	autoload.autoloads["Global"] = "res://global.gd";
	autoload.sources["res://global.gd"] = "extends Node\n\n\nfunc take(a: A) -> void:\n\tpass\n";
	CHECK(contains(a_errors("static var size: int = Foo.SIZE\n", autoload), "(res://foo.gd -> res://global.gd -> res://test.pet)"));
}

// Spec §7.6. In a node path a class's name is a node's, which GDScript does not
// look up, as hud2.gd's `$Player2` in the review of 12-16 showed; nor does it
// look up a name that it declares or a key of a dictionary written with "=".
TEST_CASE("GDScript names a class where it looks the name up, not in a node path, a declaration or a key written with \"=\"") {
	const char *const not_looked_up[] = {
		"func hide() -> void:\n\t$A.visible = false\n",
		"func hide() -> void:\n\t%A.visible = false\n",
		"func hide() -> void:\n\tprint($Hud/A, $%A/A, $\"A\")\n",
		"func hide(n: int) -> void:\n\tprint(n, %A)\n",
		"var keys := { A = 1, B = 2 }\n",
		"var A := 1\nconst B := 2\nsignal hit(A)\nenum { A2, A3 = 1 }\nenum Kind { B2, A }\n",
		"func A2(A) -> void:\n\tfor A3 in []:\n\t\tpass\n\tvar f := func(A): pass\n",
		"@warning_ignore(\"unused_variable\")\nfunc f() -> void:\n\tself.A = 1\n",
	};
	for (const std::string code : not_looked_up) {
		CAPTURE(code);
		CHECK(a_errors("static var size: int = Foo.SIZE\n", foo_names_back(code)).empty());
	}
	const char *const looked_up[] = {
		"func size() -> int:\n\treturn 7 % A.N\n",
		"var keys := { A: 1 }\n",
		"var keys := { B = A }\n",
		"func f(a := A) -> void:\n\tpass\n",
		"enum { B = A.N }\n",
	};
	for (const std::string code : looked_up) {
		CAPTURE(code);
		CHECK(contains(a_errors("static var size: int = Foo.SIZE\n", foo_names_back(code)), std::string("4:24: Foo is evaluated as the class loads ") + FOO_CYCLE));
	}
}

// Spec §7.6: the run-time check knows what the engine loads with each file.
TEST_CASE("the engine's loads that reach a script of this language are listed for the run") {
	FakeProject project = foo_names_back("func mid() -> int:\n\treturn Mid.N\n");
	project.global_classes["Mid"] = "res://mid.gd";
	project.sources["res://mid.gd"] = "class_name Mid\nextends RefCounted\n\nconst N := 1\n\n\nfunc take(a: A) -> void:\n\tpass\n";
	project.sources["res://alone.gd"] = "extends Node\n";
	project.sources["res://test.pet"] = "class_name A\nextends RefCounted\n";
	// Of this language, what the loader loads before the class's code runs:
	// the base, and the preloads that constants hold. A static variable's
	// preload is code, which checks itself where it runs.
	project.global_classes["Sub"] = "res://sub.pet";
	project.sources["res://sub.pet"] = "class_name Sub\nextends A\n";
	project.sources["res://held.pet"] = "extends RefCounted\n\nconst F = preload(\"res://foo.gd\")\n\n\nstatic func size() -> int:\n\treturn F.SIZE\n";
	project.sources["res://later.pet"] = "extends RefCounted\n\nstatic var f := preload(\"res://foo.gd\")\n";
	compiler::Scene level;
	level.path = "res://level.tscn";
	level.nodes = { { ".", "Node", "res://foo.gd" } };
	compiler::Scene plain;
	plain.path = "res://plain.tscn";
	plain.nodes = { { ".", "Node", "res://alone.gd" } };
	project.scenes = { level, plain };
	project.loads["res://level.tscn"] = { "res://foo.gd" };
	project.loads["res://plain.tscn"] = { "res://alone.gd" };
	// A resource whose scripts are all GDScript, which no check reads.
	project.loads["res://thing.tres"] = { "res://foo.gd" };
	project.files = { "res://level.tscn", "res://plain.tscn", "res://thing.tres", "res://icon.png" };
	compiler::ScriptClasses classes(fake_engine(), &project);
	const std::map<std::string, std::vector<std::string>> expected = {
		{ "res://foo.gd", { "res://mid.gd" } },
		{ "res://held.pet", { "res://foo.gd" } },
		{ "res://level.tscn", { "res://foo.gd" } },
		{ "res://mid.gd", { "res://test.pet" } },
		{ "res://sub.pet", { "res://test.pet" } },
		{ "res://thing.tres", { "res://foo.gd" } },
	};
	CHECK(classes.engine_loads() == expected);
}

TEST_CASE("a path that a scene using the script lacks is an error marked with that scene (spec §7.1, §7.2)") {
	CHECK(contains(hud_errors("$Score.text = \"\""), "res://main.tscn: HUD has no node at \"Score\""));

	// Where no scene has it, the script's check reports it, and no scene's.
	CHECK(check_scenes_in("extends CanvasLayer\n\nfunc f():\n\t$Score.text = \"\"\n", hud_scene()).errors.empty());

	// Where another scene has it, the check of the scene that lacks it does.
	FakeProject two = hud_scene();
	compiler::Scene menu;
	menu.path = "res://menu.tscn";
	menu.nodes = { { ".", "CanvasLayer", "res://test.pet" }, { "Score", "Label", "" }, { "Health", "TextureRect", "" } };
	two.scenes.push_back(menu);
	CHECK(hud_errors("$Score.text = \"\"", two).empty());
	const std::vector<compiler::Diagnostic> score = check_scenes_in("extends CanvasLayer\n\nfunc f():\n\t$Score.text = \"\"\n", two).errors;
	REQUIRE(score.size() == 1);
	CHECK(score[0].message == "res://main.tscn: HUD has no node at \"Score\".");
	CHECK((score[0].scene == "res://main.tscn" && score[0].node == "HUD" && score[0].line == 4));
	CHECK(contains(hud_errors("$Health.text = \"\"", two), "$Health is a Label in res://main.tscn but a TextureRect in res://menu.tscn"));

	// A script that no scene uses has no nodes to type $X from.
	CHECK(contains(hud_errors("$Health.text = \"\"", FakeProject()), "no scene does"));
}

TEST_CASE("the fix of a path that a scene lacks and another has gets the node with get_node_or_null() (spec §7.2)") {
	FakeProject two = hud_scene();
	compiler::Scene menu;
	menu.path = "res://menu.tscn";
	menu.nodes = { { ".", "CanvasLayer", "res://test.pet" }, { "Score", "Label", "" }, { "Hit Points", "Label", "" }, { "Ammo", "Label", "", false, "", true } };
	two.scenes.push_back(menu);
	const std::string head = "extends CanvasLayer\n\nfunc f():\n\tvar n = ";
	// Its title, and the value after it, which main.tscn's check then accepts.
	const auto fixed = [&](const std::string &p_value) {
		std::string text = head + p_value + "\n";
		const compiler::CompileResult checked = check_scenes_in(text, two);
		REQUIRE(checked.errors.size() == 1);
		REQUIRE(checked.errors[0].fixes.size() == 1);
		const compiler::Fix &fix = checked.errors[0].fixes[0];
		CHECK((!fix.automatic() && fix.edits.size() == 1 && fix.edits[0].file.empty()));
		const compiler::CheckedEdit &edit = fix.edits[0].change;
		CHECK(text.substr(edit.begin, edit.end - edit.begin) == edit.old_text);
		text.replace(edit.begin, edit.end - edit.begin, edit.new_text);
		CHECK(check_scenes_in(text, two).errors.empty());
		return fix.title + ": " + text.substr(head.size());
	};
	CHECK(fixed("$Score") == "Write get_node_or_null(\"Score\"): get_node_or_null(\"Score\")\n");
	CHECK(fixed("$\"Hit Points\"") == "Write get_node_or_null(\"Hit Points\"): get_node_or_null(\"Hit Points\")\n");
	CHECK(fixed("%Ammo") == "Write get_node_or_null(\"%Ammo\"): get_node_or_null(\"%Ammo\")\n");
	CHECK(fixed("self.get_node(\"Score\")") == "Write get_node_or_null(\"Score\"): self.get_node_or_null(\"Score\")\n");
	// Not where no scene has it: a node added at run time, which the script's check reports.
	const compiler::CompileResult nowhere = compile_in(head + "$Gun\n", two);
	REQUIRE_FALSE(nowhere.errors.empty());
	CHECK(nowhere.errors[0].fixes.empty());
}

TEST_CASE("@owner(T): owner has type T, and scenes give the script such an owner (spec §7.3)") {
	FakeProject project;
	project.add_script("res://combat.pet", "class_name Combat\n\npub interface Combatant:\n\tvar health: int\n", "Combat");
	project.add_script("res://brick.pet", "class_name Brick\nextends Node3D implements Combat.Combatant\npub var health: int = 3\n", "Brick");
	// The component's own scene, whose root has the script, and a scene that
	// instances it under a root that satisfies the requirement.
	compiler::Scene component;
	component.path = "res://component.tscn";
	component.nodes = { { ".", "Node", "res://test.pet" } };
	compiler::Scene brick;
	brick.path = "res://brick.tscn";
	brick.nodes = { { ".", "Node3D", "res://brick.pet" }, { "Component", "Node", "", true, "res://test.pet" } };
	project.scenes = { component, brick };
	const std::string source = "@owner(Combat.Combatant)\nextends Node\n\nfunc f() -> int:\n\towner.health -= 1\n\treturn owner.health\n";
	CHECK(messages(compile_in(source, project)).empty());
	CHECK(check_scenes_in(source, project).errors.empty());

	// The scenes' checks report the rest.
	compiler::Scene plain;
	plain.path = "res://plain.tscn";
	plain.nodes = { { ".", "Node3D", "" }, { "Component", "Node", "", true, "res://test.pet" }, { "Direct", "Node", "res://test.pet" } };
	project.scenes.push_back(plain);
	const std::string errors = messages(check_scenes_in(source, project));
	CHECK(contains(errors, "res://plain.tscn: the owner of Component is Node3D, not Combat.Combatant (@owner)."));
	CHECK(contains(errors, "res://plain.tscn: the owner of Direct is Node3D, not Combat.Combatant (@owner)."));
	// The root of a scene used as the root has no owner.
	FakeProject preloaded = project;
	preloaded.add_script("res://spawner.pet", "extends Node\n\nfunc f() -> Node:\n\treturn preload(\"res://component.tscn\").instantiate()\n");
	CHECK(contains(messages(check_scenes_in(source, preloaded)), "res://component.tscn: the root has no owner where res://spawner.pet preloads the scene (@owner)."));
	project.main = "res://component.tscn";
	CHECK(contains(messages(check_scenes_in(source, project)), "res://component.tscn: the main scene's root has no owner (@owner)."));

	CHECK(contains(messages(compile_in("extends Node\n\nfunc f():\n\tprint(owner.name)\n", project)), "The value may be None (Node?)"));
	CHECK(has_error("extends Node\n\nfunc f():\n\tprint(owner.name)\n", "The value may be None (Node?)"));
	CHECK(contains(messages(compile_in("@owner(Node?)\nextends Node\n", FakeProject())), "@owner takes a class or an interface, not Node?."));
	CHECK(contains(messages(compile_in("@owner(Node)\nextends RefCounted\n", FakeProject())), "@owner is for classes that extend Node."));
}

TEST_CASE("@parent(T): get_parent() and $\"..\" have type T, and scenes give the script such a parent (spec §7.3)") {
	// A scene whose root has the script, instanced in another; and a scene
	// with a node that has it.
	FakeProject project;
	compiler::Scene paddle;
	paddle.path = "res://paddle.tscn";
	paddle.nodes = { { ".", "Node2D", "res://test.pet" } };
	compiler::Scene level;
	level.path = "res://level.tscn";
	level.nodes = { { ".", "Node2D", "" }, { "Paddle", "Node2D", "res://test.pet" } };
	compiler::Scene breakout;
	breakout.path = "res://breakout.tscn";
	breakout.nodes = { { ".", "Node2D", "" }, { "Paddle", "Node2D", "", true, "res://test.pet" } };
	project.scenes = { paddle, level, breakout };
	const std::string source = "@parent(Node2D)\nextends Node2D\n\nfunc f() -> float:\n\treturn get_parent().position.x + $\"..\".position.y + self.get_parent().position.x\n";
	const compiler::CompileResult result = compile_in(source, project);
	REQUIRE_MESSAGE(result.ok(), messages(result));
	CHECK(check_scenes_in(source, project).errors.empty());
	// A syntax error that hides the header leaves the fix no place.
	CHECK(messages(compile_in("x@(Node2D)\nextends Node2D\n\nfunc f() -> float:\n\treturn get_parent().position.x\n", project)) == "1:1: Expected a declaration, found identifier.\n2:1: \"extends\" belongs to the class header, before the members.\n");

	// The scenes' checks report the rest.
	compiler::Scene menu;
	menu.path = "res://menu.tscn";
	menu.nodes = { { ".", "Control", "" }, { "Paddle", "Node2D", "", true, "res://test.pet" }, { "Direct", "Node2D", "res://test.pet" } };
	project.scenes.push_back(menu);
	project.main = "res://paddle.tscn";
	const std::string errors = messages(check_scenes_in(source, project));
	CHECK(contains(errors, "res://menu.tscn: the parent of Paddle is Control, not Node2D (@parent)."));
	CHECK(contains(errors, "res://menu.tscn: the parent of Direct is Control, not Node2D (@parent)."));
	CHECK(contains(errors, "res://paddle.tscn: the parent of the main scene's root is Window, not Node2D (@parent)."));
	CHECK(!contains(errors, "level.tscn"));
	CHECK(compile_in(source, project).ok());

	CHECK(contains(messages(compile_in("extends Node\n\nfunc f():\n\tprint(get_parent().name)\n", FakeProject())), "The value may be None (Node?)"));
	CHECK(contains(messages(compile_in("@parent(Node?)\nextends Node\n", FakeProject())), "@parent takes a class or an interface, not Node?."));
	CHECK(contains(messages(compile_in("@parent(Node)\n@parent(Node)\nextends Node\n", FakeProject())), "The class already has @parent."));
}

TEST_CASE("a scene gives a subclass what its base requires, which is marked on the subclass's node (spec §7.3)") {
	FakeProject project;
	project.add_script("res://archer.pet", "extends \"res://test.pet\"\n");
	compiler::Scene menu;
	menu.path = "res://menu.tscn";
	menu.nodes = { { ".", "Control", "" }, { "Archer", "Node2D", "res://archer.pet" }, { "Instanced", "Node2D", "", true, "res://archer.pet" } };
	project.scenes = { menu };
	const std::vector<compiler::Diagnostic> errors = check_scenes_in("@parent(Node2D)\nextends Node2D\n", project).errors;
	REQUIRE(errors.size() == 2);
	CHECK(errors[0].message == "res://menu.tscn: the parent of Archer is Control, not Node2D (@parent).");
	CHECK((errors[0].node == "Archer" && errors[0].file == "res://test.pet" && errors[0].line == 1));
	CHECK(errors[1].node == "Instanced");
}

TEST_CASE("a scene gives a node what the classes it extends through an inner class require (spec §4.1, §7.3, §7.5)") {
	FakeProject project;
	project.add_script("res://units.pet", "class_name Units\n\nclass Archer extends \"res://test.pet\":\n\t@export pub var bow: Node2D\n", "Units");
	project.add_script("res://archer.pet", "extends Units.Archer\n");
	compiler::Scene menu;
	menu.path = "res://menu.tscn";
	menu.nodes = { { ".", "Control", "" }, { "Archer", "Node2D", "res://archer.pet" } };
	project.scenes = { menu };
	project.main = menu.path;
	const std::string errors = messages(check_scenes_in("@parent(Node2D)\nextends Node2D\n", project));
	CHECK(contains(errors, "res://menu.tscn: the parent of Archer is Control, not Node2D (@parent)."));
	CHECK(contains(errors, "res://menu.tscn: Archer has no value for \"bow\", an export that must be assigned."));
}

TEST_CASE("an abstract class is set on no node of a scene, which the scene's check reports (spec §4.1)") {
	FakeProject project;
	const std::string source = "@abstract\nextends Node3D\n\n@abstract func aim() -> float\n";
	project.add_script("res://test.pet", source);
	project.add_script("res://archer.pet", "extends \"res://test.pet\"\n\nfunc aim() -> float:\n\treturn 1.0\n");
	compiler::Scene scene;
	scene.path = "res://enemies.tscn";
	scene.nodes = { { ".", "Node3D", "" }, { "Unit", "Node3D", "res://test.pet" }, { "Archer", "Node3D", "res://archer.pet" } };
	project.scenes = { scene };
	const std::vector<compiler::Diagnostic> errors = check_scenes_in(source, project).errors;
	REQUIRE(errors.size() == 1);
	CHECK(errors[0].message == "res://enemies.tscn: Unit has res://test.pet, which is abstract and cannot be set on a node.");
	CHECK((errors[0].scene == "res://enemies.tscn" && errors[0].node == "Unit"));
	CHECK((errors[0].file == "res://test.pet" && errors[0].line == 2));
	CHECK(compile_in(source, project).errors.empty());
}

TEST_CASE("a scene or a resource file sets no script whose _init has required parameters, which the engine does not pass (spec §6.2)") {
	const std::string unit = "extends Node3D\n\nvar speed: float\n\nfunc _init(p_speed: float, scale: float = 1.0):\n\tspeed = p_speed\n";
	FakeProject project;
	project.add_script("res://archer.pet", "extends \"res://test.pet\"\n");
	project.add_script("res://knight.pet", "extends \"res://test.pet\"\n\nfunc _init():\n\tsuper(2.0)\n");
	compiler::Scene scene;
	scene.path = "res://enemies.tscn";
	scene.nodes = { { ".", "Node3D", "" }, { "Unit", "Node3D", "res://test.pet" }, { "Archer", "Node3D", "res://archer.pet" }, { "Knight", "Node3D", "res://knight.pet" } };
	project.scenes = { scene };
	// A subclass without its own _init() runs this one, and its check reports it.
	const compiler::CompileResult checked = check_scenes_in(unit, project);
	REQUIRE(checked.errors.size() == 2);
	CHECK(messages(checked) == "1:9: res://enemies.tscn: Archer has res://archer.pet, whose _init() has required parameters, which the engine does not pass.\n"
							   "5:6: res://enemies.tscn: Unit has res://test.pet, whose _init() has required parameters, which the engine does not pass.\n");
	CHECK((checked.errors[1].scene == "res://enemies.tscn" && checked.errors[1].node == "Unit"));
	CHECK_FALSE(checked.ok());
	CHECK(compile_in(unit, project).errors.empty());

	FakeProject resources;
	compiler::Scene file;
	file.path = "res://loot.tres";
	file.resources = { { "res://loot.tres", "res://test.pet" }, { "res://loot.tres::Resource_k2x", "res://test.pet" } };
	resources.scenes = { file };
	const std::string loot = "extends Resource\n\nfunc _init(p_count: int):\n\tpass\n";
	CHECK(messages(check_scenes_in(loot, resources)) == "3:6: res://loot.tres: the resource has res://test.pet, whose _init() has required parameters, which the engine does not pass.\n"
														"3:6: res://loot.tres: the resource Resource_k2x has res://test.pet, whose _init() has required parameters, which the engine does not pass.\n");
	CHECK(check_scenes_in("extends Resource\n\nfunc _init(p_count: int = 1):\n\tpass\n", resources).errors.empty());
}

TEST_CASE("%Name is the node with that unique name, which the scene's root owns (spec §7.1)") {
	// The engine looks in the unique names the node owns, then in its owner's
	// (scene/main/node.cpp:1942-1950).
	FakeProject project = hud_scene();
	project.scenes[0].nodes[4].unique = true;
	project.scenes[0].nodes.push_back({ "HUD/Panel", "Panel", "" });
	project.scenes[0].nodes.push_back({ "HUD/Panel/Ammo", "Label", "", false, "", true });
	project.scenes[0].nodes.push_back({ "HUD/Panel/Ammo/Icon", "TextureRect", "" });
	CHECK(hud_errors("%Health.text = \"\"\n\t$%Ammo.text = %Health.text\n\t$\"%Ammo\".text = \"\"", project).empty());
	CHECK(contains(hud_errors("var n: Node3D = %Ammo", project), "Cannot assign a value of type Label as Node3D"));
	CHECK(contains(hud_errors("%Crosshair.visible = false", project), "res://main.tscn: no node has the unique name %Crosshair"));
	// On from a unique node, as GDScript writes it
	// (modules/gdscript/gdscript_parser.cpp:3609-3685).
	CHECK(contains(hud_errors("var n: Label = %Ammo/Icon", project), "Cannot assign a value of type TextureRect as Label"));
	CHECK(contains(hud_errors("var n: Node3D = %Ammo/%Health", project), "Cannot assign a value of type Label as Node3D"));
	CHECK(hud_errors("var n := 7 % 2\n\tn %= 2", project).empty());
	// The names an instanced scene's root owns are that scene's.
	compiler::Scene player;
	player.path = "res://player.tscn";
	player.nodes = { { ".", "Node3D", "" }, { "Head", "Node3D", "" }, { "Head/Gun", "MeshInstance3D", "", false, "", true } };
	project.scenes.push_back(player);
	project.scenes[0].nodes[1].instance = "res://player.tscn";
	CHECK(contains(hud_errors("var n: Label = $\"../Player\"/%Gun", project), "Cannot assign a value of type MeshInstance3D as Label"));
	CHECK(contains(hud_errors("var n = %Gun", project), "res://main.tscn: no node has the unique name %Gun."));

	// Ring's paddle.gd uses $%HealthIcon, which breakout.tscn has: the root of
	// paddle.tscn has breakout's root as its owner once instanced there.
	FakeProject paddle;
	compiler::Scene scene;
	scene.path = "res://paddle.tscn";
	scene.nodes = { { ".", "Node2D", "res://test.pet" } };
	paddle.scenes = { scene };
	const char *source = "extends Node2D\n\nfunc f():\n\tvar icon: Label = $%HealthIcon\n";
	CHECK(contains(messages(compile_in(source, paddle)), "res://paddle.tscn: %HealthIcon leads out of the scene, and no scene instances it."));
	compiler::Scene breakout;
	breakout.path = "res://breakout.tscn";
	breakout.nodes = { { ".", "Node2D", "" }, { "Paddle", "Node2D", "", true, "res://test.pet" }, { "UI/HealthIcon", "TextureRect", "", false, "", true } };
	breakout.nodes[1].instance = "res://paddle.tscn";
	paddle.scenes.push_back(breakout);
	CHECK(contains(messages(compile_in(source, paddle)), "Cannot assign a value of type TextureRect as Label"));
	paddle.scenes[1].nodes[2].unique = false;
	const compiler::CompileResult lacking = compile_in(source, paddle);
	REQUIRE(lacking.errors.size() == 1);
	CHECK(lacking.errors[0].message == "res://breakout.tscn: no node has the unique name %HealthIcon.");
	CHECK((lacking.errors[0].scene == "res://breakout.tscn" && lacking.errors[0].node == "Paddle"));
}

TEST_CASE("a path goes into instanced scenes, with the changes the scene stores for them (spec §7.1)") {
	FakeProject project = hud_scene();
	compiler::Scene player;
	player.path = "res://player.tscn";
	player.nodes = { { ".", "Node3D", "" }, { "Head", "Node3D", "" }, { "Head/Mesh", "MeshInstance3D", "" } };
	project.scenes.push_back(player);
	project.add_script("res://bar.pet", "extends Node3D\n\npub func fill(x: float):\n\tpass\n");
	project.scenes[0].nodes[1].instance = "res://player.tscn";
	// The scene gives the instance's Head a script, and adds a node under it.
	project.scenes[0].nodes.push_back({ "Player/Head", "", "res://bar.pet" });
	project.scenes[0].nodes.push_back({ "Player/Head/Sound", "AudioStreamPlayer", "" });
	CHECK(contains(hud_errors("var m: Label = $\"../Player/Head/Mesh\"", project), "Cannot assign a value of type MeshInstance3D as Label"));
	CHECK(hud_errors("$\"../Player/Head\".fill(0.5)\n\tvar s: AudioStreamPlayer = $\"../Player/Head/Sound\"", project).empty());
	CHECK(contains(hud_errors("var n = $\"../Player/Head/Gun\"", project), "res://main.tscn: HUD has no node at \"../Player/Head/Gun\"."));
}

TEST_CASE("a path with .. goes up to the parent in the scene, and $\"..\" is a Node (spec §7.1, §7.3)") {
	// Ring's goal_test_level_manager.gd, beside the level it manages:
	// `@onready var bricks: Node2D = $"../Level/Bricks"`.
	FakeProject project;
	compiler::Scene scene;
	scene.path = "res://goal_test_level.tscn";
	scene.nodes = { { ".", "Node2D", "" }, { "Level", "Node2D", "" }, { "Level/Bricks", "Node2D", "" }, { "Manager", "Node", "res://test.pet" } };
	project.scenes = { scene };
	const auto errors = [&](const std::string &p_body) {
		return messages(compile_in("extends Node\n\nfunc f():\n\t" + p_body + "\n", project));
	};
	CHECK(errors("var bricks: Node2D = $\"../Level/Bricks\"\n\tvar root: Node2D = $\"../Level/..\"").empty());
	CHECK(contains(errors("var n: Label = $\"../Level\""), "Cannot assign a value of type Node2D as Label"));
	CHECK(contains(errors("var n = $\"../Lvl\""), "res://goal_test_level.tscn: Manager has no node at \"../Lvl\""));
	CHECK(contains(errors("var n = $\"../..\""), "res://goal_test_level.tscn: $\"../..\" leads out of the scene, and no scene instances it."));
	// Above the root, in each scene that instances it.
	compiler::Scene game;
	game.path = "res://game.tscn";
	game.nodes = { { ".", "Node", "" }, { "Level", "Node2D", "", true }, { "Score", "Label", "" } };
	game.nodes[1].instance = "res://goal_test_level.tscn";
	project.scenes.push_back(game);
	CHECK(contains(errors("var n: Node2D = $\"../../Score\""), "Cannot assign a value of type Label as Node2D"));
	CHECK(errors("var n: Label = $\"../../Score\"").empty());
	// The parent is any node, as in GDScript, with or without scenes.
	CHECK(errors("var n: Node = $\"..\"").empty());
	CHECK(contains(errors("var n: Node2D = $\"..\""), "Cannot assign a value of type Node as Node2D"));
	CHECK(compile("extends Node\n\nfunc f() -> Node:\n\treturn $\"..\"\n").ok());
}

TEST_CASE("get_node() of a literal path is typed as $X; get_node_or_null() as T?, which a scene may lack (spec §7.1, §7.2)") {
	FakeProject project = hud_scene();
	compiler::Scene menu;
	menu.path = "res://menu.tscn";
	menu.nodes = { { ".", "CanvasLayer", "res://test.pet" }, { "Score", "Label", "" } };
	project.scenes.push_back(menu);
	CHECK(contains(hud_errors("var n: Node3D = get_node(\"Health\")", project), "Cannot assign a value of type Label as Node3D"));
	CHECK(contains(messages(check_scenes_in("extends CanvasLayer\n\nfunc f():\n\tvar n = get_node(\"Score\")\n", project)), "res://main.tscn: HUD has no node at \"Score\"."));
	CHECK(contains(hud_errors("var n: Label = get_node_or_null(\"Score\")", project), "Cannot assign a value of type Label? as Label"));
	CHECK(hud_errors("var n: Label? = get_node_or_null(\"Score\")\n\tvar m: Node? = get_node_or_null(\"Ammo\")", project).empty());
	CHECK(contains(hud_errors("var n: Node = get_node_or_null(\"..\")", project), "Cannot assign a value of type Node? as Node"));
	// Checked at run time unless it is None, in case the tree has changed since.
	const compiler::CompileResult result = compile_in("extends CanvasLayer\n\nfunc f() -> Label?:\n\treturn get_node_or_null(\"Score\")\n", project);
	REQUIRE_MESSAGE(result.ok(), messages(result));
	find_instruction(function_named(result.module, "f"), bytecode::Op::IS_NONE);
	find_instruction(function_named(result.module, "f"), bytecode::Op::CHECK_OBJECT);
	CHECK(contains(messages(compile_in("@parent(Node2D)\nextends Node\n\nfunc f():\n\tvar p: Label = get_node(\"..\")\n", FakeProject())), "Cannot assign a value of type Node2D as Label"));
}

TEST_CASE("get_node() on a node that a path on this node gives is typed by the two paths joined, as that path is (spec §7.1, §7.2)") {
	FakeProject project = hud_scene();
	project.scenes[0].nodes.push_back({ "HUD/Panel", "Control", "" });
	project.scenes[0].nodes.push_back({ "HUD/Panel/Ammo", "Label", "", false, "", true });
	project.scenes[0].nodes.push_back({ "HUD/Panel/Ammo/Icon", "TextureRect", "" });
	const auto assigned = [&](const std::string &p_value) { return hud_errors("var n: Node3D = " + p_value, project); };
	CHECK(contains(assigned("$Panel.get_node(\"Ammo\")"), "Cannot assign a value of type Label as Node3D"));
	CHECK(contains(assigned("get_node(\"Panel\").get_node(\"Ammo/Icon\")"), "Cannot assign a value of type TextureRect as Node3D"));
	CHECK(contains(assigned("self.get_node(\"Panel\").get_node(\"Ammo\").get_node(\"Icon\")"), "Cannot assign a value of type TextureRect as Node3D"));
	CHECK(contains(assigned("%Ammo.get_node(\"Icon\")"), "Cannot assign a value of type TextureRect as Node3D"));
	CHECK(contains(assigned("$Panel.get_node(\"../Health\")"), "Cannot assign a value of type Label as Node3D"));
	CHECK(contains(assigned("$Panel.get_node_or_null(\"Ammo\")"), "Cannot assign a value of type Label? as Node3D"));
	CHECK(contains(assigned("$Panel.get_node_or_null(\"Gun\")"), "Cannot assign a value of type Node? as Node3D"));
	// Not through a variable, nor through what get_node_or_null() gives.
	CHECK(contains(hud_errors("var panel: Control = $Panel\n\tvar n: Node3D = panel.get_node(\"Ammo\")", project), "Cannot assign a value of type Node as Node3D"));
	CHECK(contains(assigned("get_node_or_null(\"Panel\").unwrap().get_node(\"Ammo\")"), "Cannot assign a value of type Node as Node3D"));
	// A node that no scene has there, as $Panel/Gun.
	CHECK(contains(hud_errors("$Panel.get_node(\"Gun\").queue_free()", project), "res://main.tscn: HUD has no node at \"Panel/Gun\"."));
	// Checked at run time, in case the tree has changed since.
	const compiler::CompileResult result = compile_in("extends CanvasLayer\n\nfunc f() -> Label:\n\treturn $Panel.get_node(\"Ammo\")\n", project);
	REQUIRE_MESSAGE(result.ok(), messages(result));
	find_instruction(function_named(result.module, "f"), bytecode::Op::CHECK_OBJECT);

	// The scenes must agree on its class; one that lacks it has the error,
	// whose fix gets the node with get_node_or_null(), under has_node() too.
	compiler::Scene menu;
	menu.path = "res://menu.tscn";
	menu.nodes = { { ".", "CanvasLayer", "res://test.pet" }, { "Panel", "Control", "" }, { "Panel/Ammo", "TextureRect", "" }, { "Panel/Score", "Label", "" } };
	project.scenes.push_back(menu);
	CHECK(contains(hud_errors("var n = $Panel.get_node(\"Ammo\")", project), "is a Label in res://main.tscn but a TextureRect in res://menu.tscn"));
	const std::string head = "extends CanvasLayer\n\nfunc f():\n\t";
	const compiler::CompileResult lacking = check_scenes_in(head + "var n: Label = $Panel.get_node(\"Score\")\n", project);
	REQUIRE(lacking.errors.size() == 1);
	CHECK(lacking.errors[0].message == "res://main.tscn: HUD has no node at \"Panel/Score\".");
	REQUIRE(lacking.errors[0].fixes.size() == 1);
	CHECK(lacking.errors[0].fixes[0].kind == compiler::FixKind::GetNodeOrNull);
	CHECK(lacking.errors[0].fixes[0].edits[0].change.new_text == "get_node_or_null(\"Score\")");
	const compiler::CompileResult guarded = check_scenes_in(head + "if $Panel.has_node(\"Score\"):\n\t\t$Panel.get_node(\"Score\").queue_free()\n", project);
	REQUIRE(guarded.errors.size() == 1);
	REQUIRE(guarded.errors[0].fixes.size() == 1);
	CHECK(guarded.errors[0].fixes[0].kind == compiler::FixKind::GuardedNode);
}

TEST_CASE("get_node() on an object of a class that scenes have is typed by those scenes, which report nothing (spec §7.1)") {
	FakeProject project;
	project.add_script("res://enemy.pet", "class_name Enemy\nextends Node2D\n", "Enemy");
	project.add_script("res://boss.pet", "extends \"res://enemy.pet\"\n");
	compiler::Scene grunt;
	grunt.path = "res://grunt.tscn";
	grunt.nodes = { { ".", "Node2D", "res://enemy.pet" }, { "Sprite", "Label", "" }, { "Hat", "Label", "" }, { "Aura", "Node2D", "" } };
	// A scene with a subclass is one of the class's.
	compiler::Scene boss;
	boss.path = "res://boss.tscn";
	boss.nodes = { { ".", "Node2D", "res://boss.pet" }, { "Sprite", "Label", "" }, { "Aura", "Timer", "" } };
	project.scenes = { grunt, boss };
	const auto errors = [&](const std::string &p_parameter, const std::string &p_body) {
		return messages(compile_in("extends Node\n\nfunc f(" + p_parameter + "):\n\t" + p_body + "\n", project));
	};
	CHECK(contains(errors("enemy: Enemy", "var n: Node3D = enemy.get_node(\"Sprite\")"), "Cannot assign a value of type Label as Node3D"));
	CHECK(contains(errors("enemy: Enemy", "var n: Node3D = enemy.get_node_or_null(\"Sprite\")"), "Cannot assign a value of type Label? as Node3D"));
	// A scene that lacks the node leaves the type to the others.
	CHECK(errors("enemy: Enemy", "enemy.get_node(\"Hat\").text = \"\"").empty());
	// Classes that differ, and a node that no scene has, leave the engine's Node.
	CHECK(errors("enemy: Enemy", "var a: Node = enemy.get_node(\"Aura\")\n\tvar g: Node = enemy.get_node(\"Gun\")").empty());
	CHECK(contains(errors("enemy: Enemy", "var a: Node2D = enemy.get_node(\"Aura\")"), "Cannot assign a value of type Node as Node2D"));
	// Checked at run time, as the scenes may not have built the object.
	const compiler::CompileResult result = compile_in("extends Node\n\nfunc f(enemy: Enemy) -> Label:\n\treturn enemy.get_node(\"Sprite\")\n", project);
	REQUIRE_MESSAGE(result.ok(), messages(result));
	find_instruction(function_named(result.module, "f"), bytecode::Op::CHECK_OBJECT);
	// A class of another language, by its scenes too.
	project.sources["res://legacy.gd"] = "class_name Legacy\nextends Node2D\n";
	project.global_classes["Legacy"] = "res://legacy.gd";
	compiler::ForeignClass legacy;
	legacy.name = "Legacy";
	legacy.native = "Node2D";
	project.foreign["res://legacy.gd"] = legacy;
	project.scenes.push_back({ "res://legacy.tscn", { { ".", "Node2D", "res://legacy.gd" }, { "Sprite", "Label", "" } } });
	CHECK(contains(errors("old: Legacy", "var n: Node3D = old.get_node(\"Sprite\")"), "Cannot assign a value of type Label as Node3D"));
	// A class on no scene, and a class of the engine, leave Node.
	project.add_script("res://loose.pet", "class_name Loose\nextends Node2D\n", "Loose");
	CHECK(contains(errors("loose: Loose", "var n: Node2D = loose.get_node(\"Sprite\")"), "Cannot assign a value of type Node as Node2D"));
	CHECK(contains(errors("node: Node2D", "var n: Node2D = node.get_node(\"Sprite\")"), "Cannot assign a value of type Node as Node2D"));
}

TEST_CASE("a scene used only as the base of inherited scenes may lack a node that they have (spec §7.2)") {
	FakeProject project;
	compiler::Scene base;
	base.path = "res://enemy.tscn";
	base.nodes = { { ".", "Node3D", "res://test.pet" } };
	compiler::Scene armed;
	armed.path = "res://armed_enemy.tscn";
	armed.base = "res://enemy.tscn";
	armed.nodes = { { ".", "Node3D", "res://test.pet" }, { "Gun", "MeshInstance3D", "" } };
	project.scenes = { base, armed };
	const char *source = "extends Node3D\n\nfunc f():\n\tvar gun: MeshInstance3D = $Gun\n";
	CHECK(messages(compile_in(source, project)).empty());
	CHECK(check_scenes_in(source, project).errors.empty());
	// Used as a root or instanced, it must have the node, which its check reports.
	project.main = "res://enemy.tscn";
	CHECK(contains(messages(check_scenes_in(source, project)), "res://enemy.tscn: the root has no node at \"Gun\"."));
	project.main.clear();
	compiler::Scene level;
	level.path = "res://level.tscn";
	level.nodes = { { ".", "Node3D", "" }, { "Enemy", "Node3D", "", true, "res://test.pet" } };
	level.nodes[1].instance = "res://enemy.tscn";
	project.scenes.push_back(level);
	CHECK(contains(messages(check_scenes_in(source, project)), "res://enemy.tscn: the root has no node at \"Gun\"."));
	CHECK(messages(compile_in(source, project)).empty());
}

// As starship-olympics' CPUShip.tscn, which nothing uses, lacks the
// %ChargeManager of Ship.tscn (godot4/actors/ships/Ship.gd:133).
TEST_CASE("a scene that nothing references may lack a node that another scene has (spec §7.2)") {
	FakeProject project;
	compiler::Scene ship;
	ship.path = "res://ship.tscn";
	ship.nodes = { { ".", "Node2D", "res://test.pet" }, { "ChargeManager", "Node", "", false, "", true } };
	compiler::Scene cpu;
	cpu.path = "res://cpu_ship.tscn";
	cpu.nodes = { { ".", "Node2D", "res://test.pet" } };
	project.scenes = { ship, cpu };
	project.main = ship.path;
	CHECK(messages(check_scenes_in("extends Node2D\n\nfunc f():\n\t%ChargeManager.name = &\"x\"\n", project)).empty());
	// Where no scene has it, each lacking one has the error.
	CHECK(contains(messages(compile_in("extends Node2D\n\nfunc f():\n\t%Missing.name = &\"x\"\n", project)), "res://cpu_ship.tscn: %Missing leads out of the scene"));
}

// Spec §7.3.
TEST_CASE("a literal path from the root to an autoload has the autoload's class, with a hint to write its name") {
	FakeProject project = hud_scene();
	project.autoloads["Music"] = "res://music.pet";
	project.add_script("res://music.pet", "extends Node\n\n\npub func play() -> void:\n\tpass\n");
	const auto in_f = [](const std::string &p_body) { return "extends CanvasLayer\n\n\nfunc f() -> void:\n\t" + p_body + "\n"; };
	const auto hints = [&](const std::string &p_source) {
		std::string text;
		for (const compiler::Diagnostic &hint : compile_in(p_source, project).warnings) {
			text += std::to_string(hint.line) + ":" + std::to_string(hint.column) + ": " + hint.warning + ": " + hint.message + (hint.severity == compiler::Severity::Hint ? "" : " (not a hint)") + "\n";
		}
		return text;
	};
	CHECK(hud_errors("$\"/root/Music\".play()\n\tget_node(\"/root/Music\").play()\n\tNode.new().get_node(\"/root/Music\").play()", project).empty());
	CHECK(contains(hud_errors("var n: Label = $\"/root/Music\"", project), "Cannot assign a value of type res://music.pet as Label"));
	CHECK(contains(hud_errors("var n: Label = get_node_or_null(\"/root/Music\")", project), "Cannot assign a value of type res://music.pet? as Label"));
	// A discarded result, also of a path from this node, is not checked.
	CHECK(hud_errors("get_node_or_null(\"/root/Music\")\n\tget_node_or_null(\"Health\")", project).empty());
	// A path into it is a Node.
	CHECK(contains(hud_errors("var n: Label = $/root/Music/Player", project), "Cannot assign a value of type Node as Label"));
	CHECK(hints(in_f("$\"/root/Music\".play()")) == "5:2: autoload_by_path: $\"/root/Music\" finds the autoload Music by the place it has in the tree, which a rename or a replacement of the autoload changes; write Music.\n");
	CHECK(hints(in_f("var n := get_node(\"/root/Music/Player\")")) == "5:11: autoload_by_path: get_node(\"/root/Music/Player\") finds a node in the autoload Music by the place it has in the tree, which a rename or a replacement of the autoload changes; write Music.get_node(\"Player\").\n");
	// The fix of $ and of get_node() on this node writes the name.
	CHECK(fixed_in(in_f("$\"/root/Music\".play()"), project) == "res://test.pet:\n" + in_f("Music.play()"));
	CHECK(fixed_in(in_f("get_node(\"/root/Music/Player\").queue_free()"), project) == "res://test.pet:\n" + in_f("Music.get_node(\"Player\").queue_free()"));
	// get_node_or_null() gives None where the name gives the autoload, and
	// another receiver is evaluated.
	CHECK(contains(hints(in_f("print(get_node_or_null(\"/root/Music\"))")), "autoload_by_path"));
	CHECK(fixed_in(in_f("print(get_node_or_null(\"/root/Music\"))"), project) == "no such fix");
	CHECK(fixed_in(in_f("print(Node.new().get_node(\"/root/Music\"))"), project) == "no such fix");
	// Where a nearer declaration has the name, no hint; and @warning_ignore takes it.
	CHECK(hints("extends CanvasLayer\nvar Music := 1\n\n\nfunc f() -> void:\n\t$\"/root/Music\".play()\n").empty());
	CHECK(hints(in_f("@warning_ignore(\"autoload_by_path\")\n\t$\"/root/Music\".play()")).empty());
	CHECK(hud_errors("var n := get_node(\"/root/Main\")", project).empty());
	// Another node under the root is a Node, as get_node() gives it.
	CHECK(hud_errors("var n: Node = $/root/Main", project).empty());
	CHECK(contains(hud_errors("var n: Label = $\"/root/Main\"", project), "Cannot assign a value of type Node as Label"));
	CHECK(hints(in_f("var n := $\"/root/Main\"")).empty());
	// A relative path that misses names the autoload it may mean.
	CHECK(contains(hud_errors("var n = $\"../Music/Player\"", project), "res://main.tscn: HUD has no node at \"../Music/Player\". Music is an autoload; write Music.get_node(\"Player\")."));
	CHECK(contains(hud_errors("var n = $\"../../Music\"", project), "leads out of the scene, and no scene instances it. Music is an autoload; write Music."));
}

// Spec §6.3.
TEST_CASE("@onready members are set when the node is ready, from the scene") {
	const char *source = "extends CanvasLayer\n@onready var health = $Health\nvar shown := \"\"\n\nfunc _ready():\n\tshown = health.text\n";
	const compiler::CompileResult result = compile_in(source, hud_scene());
	REQUIRE_MESSAGE(result.ok(), messages(result));
	const auto errors = [](const std::string &p_members) {
		return messages(compile_in("extends CanvasLayer\n" + p_members + "\n", hud_scene()));
	};
	CHECK(errors("@onready var a := 1\n@onready var b := a + 1").empty());
	// Members declared later are set by then; player.gd of the FPS starter kit.
	const compiler::CompileResult later = compile_in("extends CanvasLayer\n@onready var weapon = weapons[weapon_index]\nvar weapon_index := 0\nvar weapons: Array[String] = []\n\nfunc f() -> String:\n\treturn weapon + \"!\"\n", hud_scene());
	REQUIRE_MESSAGE(later.ok(), messages(later));
	CHECK(storage(later.module, later.module.members[0].type) == bytecode::ValueType::String);
	CHECK(contains(errors("@onready var a := 1\nvar b := a"), "\"a\" is set when the node is ready, after this initializer runs"));
	CHECK(contains(errors("@onready var b := a\n@onready var a := 1"), "\"a\" is not initialized yet"));
	CHECK(contains(errors("@onready @export pub var a := 1"), "@onready and @export do not go together"));
	CHECK(contains(errors("@onready var a := 1\n\nfunc _init():\n\tprint(a)"), "after _init() runs"));
	CHECK(contains(errors("@onready var a := 1\n\nfunc _enter_tree():\n\tprint(a)"), "after _enter_tree() runs"));
	CHECK(contains(messages(compile("extends Resource\n@onready var a := 1\n")), "@onready is for Node scripts"));
}

TEST_CASE("while loading, only declarations are compiled") {
	// The body has a type error, and the scene's method does not exist; neither
	// is checked without bodies and scenes.
	const char *source = "extends Node3D\n@export pub var speed := 2.0\n\npub func f(x: int) -> String:\n\tvar s: String = x\n\treturn s\n";
	const compiler::CompileResult result = compile_in(source, timer_scene("_on_missing"), true);
	REQUIRE_MESSAGE(result.ok(), messages(result));
	CHECK(result.module.declarations_only);
	const bytecode::Function &f = function_named(result.module, "f");
	CHECK(f.params.size() == 1);
	CHECK(storage(result.module, f.result.type) == bytecode::ValueType::String);
	CHECK(result.module.members[0].has_initial);
	CHECK(!compile_in(source, timer_scene("_on_missing")).ok());
	// Nor are node paths, which need the scenes; a member typed by one is a
	// Variant until the full compile.
	CHECK(compile_in("extends Node3D\n\nfunc f():\n\t$Missing.text = \"\"\n", FakeProject(), true).ok());
	const compiler::CompileResult loading = compile_in("extends CanvasLayer\n@onready var health = $Health\n", hud_scene(), true);
	REQUIRE_MESSAGE(loading.ok(), messages(loading));
	CHECK(storage(loading.module, loading.module.members[0].type) == bytecode::ValueType::Variant);
}

TEST_CASE("an error in how a scene uses the script is marked on the script's node there") {
	const compiler::CompileResult missing = compile_in("extends CanvasLayer\n\nfunc f():\n\tvar health = $Missing\n", hud_scene());
	REQUIRE(missing.errors.size() == 1);
	CHECK(missing.errors[0].scene == "res://main.tscn");
	CHECK(missing.errors[0].node == "HUD");
	// The scene's check reports the scene's own errors,
	// which leave the script compiling.
	const compiler::CompileResult connection = check_scenes_in("extends Node3D\n", timer_scene("_on_missing"));
	REQUIRE(connection.errors.size() == 1);
	CHECK(connection.errors[0].scene == "res://enemy.tscn");
	CHECK(connection.errors[0].node == ".");
	CHECK(compile_in("extends Node3D\n", timer_scene("_on_missing")).ok());
	// An error of the script alone is marked on no scene.
	const compiler::CompileResult own = compile_in("extends CanvasLayer\n\nfunc f():\n\tvar health: int = \"full\"\n", hud_scene());
	REQUIRE(own.errors.size() == 1);
	CHECK(own.errors[0].scene.empty());
}
