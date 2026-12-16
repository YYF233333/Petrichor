#include "bytecode/opcodes.h"
#include "doctest.h"
#include "helpers.h"

using namespace petrichor;
using namespace petrichor::tests;
using compiler::Type;
using compiler::TypeKind;

// Other classes of this language (spec §11.1): by class_name, as autoloads
// (§7.3), and their interfaces (§3.9). The scripts are cut down from the FPS
// starter kit's second paper migration.

namespace {

FakeProject project() {
	FakeProject project;
	project.add_script("res://weapon.pet",
			"extends Resource\nclass_name Weapon\n\n@export pub var damage: float = 25\n@export pub var model: PackedScene[Node3D]\nvar secret := 1\n\npub func describe() -> String:\n\treturn \"w\"\n\nfunc hidden():\n\tpass\n",
			"Weapon");
	project.add_script("res://combat.pet", "class_name Combat\n\npub interface Damageable:\n\tfunc damage(amount: float)\n", "Combat");
	project.add_script("res://enemy.pet", "extends Node3D implements Combat.Damageable\nclass_name Enemy\n\npub func damage(amount: float):\n\tpass\n", "Enemy");
	project.add_script("res://audio.pet", "extends Node\n\npub func play(sound_path: String):\n\tpass\n");
	project.add_script("res://broken.pet", "extends Node\nclass_name Broken\npub var x: int = \"no\"\n", "Broken");
	project.add_script("res://typing.pet", "class_name Typing\nextends Node\npub var hp: int = 3\npub func hit(n: int) -> void:\n\thp -= n +\npub func he\npub var x:\n"
										   "pub func empty() -> void:\npub var after: int = 2:\n\tget:\n\t\treturn after +\n",
			"Typing");
	project.add_script("res://partly.pet",
			"class_name Partly\nextends Node\npub var good: int = 1\npub var bad: Missing\npub func ok() -> int:\n\treturn good\npub func takes(m: Missing) -> void:\n\tpass\n"
			"pub const LIMIT: int = \"many\"\npub struct Hit:\n\tvar what: Missing\n",
			"Partly");
	project.add_script("res://half.pet", "extends Node3D implements Combat.Damageable\nclass_name Half\n", "Half");
	project.add_script("res://a.pet", "class_name A\nextends Node\npub var b: B?\n", "A");
	project.add_script("res://b.pet", "class_name B\nextends Node\npub var a: A?\n", "B");
	project.autoloads["Audio"] = "res://audio.pet";
	project.global_classes["Gone"] = "res://gone.gd";

	// GDScript classes as reflection shows them (spec §11.1).
	compiler::ForeignClass legacy;
	legacy.native = "Node3D";
	legacy.properties = {
		{ "target", Type::object("Node3D", true), true, "res://legacy.gd" },
		{ "speed", Type::of(TypeKind::Float), true, "res://legacy.gd" },
		{ "anything", Type::of(TypeKind::Variant), true, "res://legacy.gd" },
		{ "buddy", Type::object("Legacy", true), true, "res://legacy.gd" },
	};
	compiler::EngineMethod hit;
	hit.name = "hit";
	hit.owner = "res://legacy.gd";
	hit.params = { { "amount", Type::of(TypeKind::Int) } };
	hit.return_type = Type::of(TypeKind::Bool);
	compiler::EngineMethod count;
	count.name = "count";
	count.owner = "res://legacy.gd";
	count.is_static = true;
	count.return_type = Type::of(TypeKind::Int);
	legacy.methods = { hit, count };
	legacy.constants = { { "MAX_SPEED", Type::of(TypeKind::Float), false, "res://legacy.gd" } };
	compiler::EngineMethod scored;
	scored.name = "scored";
	scored.owner = "res://legacy.gd";
	scored.params = { { "points", Type::of(TypeKind::Int) } };
	compiler::EngineMethod picked;
	picked.name = "picked";
	picked.owner = "res://legacy.gd";
	picked.params = { { "item", Type::object("Node", true) } };
	legacy.signals = { scored, picked };
	project.foreign["res://legacy.gd"] = legacy;
	project.global_classes["Legacy"] = "res://legacy.gd";

	compiler::ForeignClass old_legacy;
	old_legacy.native = "Node3D";
	old_legacy.base = "res://legacy.gd";
	old_legacy.properties = legacy.properties;
	project.foreign["res://old_legacy.gd"] = old_legacy;
	project.global_classes["OldLegacy"] = "res://old_legacy.gd";

	// An autoload without a class_name.
	compiler::ForeignClass values;
	values.native = "Node";
	values.properties = { { "drop_percent", Type::of(TypeKind::Float), true, "res://value_manager.gd" } };
	compiler::EngineMethod spawn;
	spawn.name = "spawn";
	spawn.owner = "res://value_manager.gd";
	spawn.params = { { "count", Type::of(TypeKind::Int) } };
	spawn.return_type = Type::of(TypeKind::Void);
	values.methods = { spawn };
	project.foreign["res://value_manager.gd"] = values;
	project.autoloads["ValueManager"] = "res://value_manager.gd";

	// Scripts without a class_name, referred to through preload (spec §2.1);
	// tanks-of-freedom-ii's unit.gd, cut down.
	compiler::ForeignClass unit;
	unit.native = "Node2D";
	compiler::EngineMethod make;
	make.name = "make";
	make.owner = "res://units/unit.gd";
	make.is_static = true;
	make.params = { { "level", Type::of(TypeKind::Int) } };
	make.return_type = Type::object("Node2D", true);
	compiler::EngineMethod move;
	move.name = "move";
	move.owner = "res://units/unit.gd";
	move.return_type = Type::of(TypeKind::Void);
	unit.methods = { make, move };
	unit.constants = { { "TILE_SIZE", Type::of(TypeKind::Float), false, "res://units/unit.gd" } };
	project.foreign["res://units/unit.gd"] = unit;
	project.resources["res://units/unit.gd"] = { "GDScript", "" };
	compiler::ForeignClass squad;
	squad.native = "RefCounted";
	compiler::EngineMethod init;
	init.name = "_init";
	init.owner = "res://units/squad.gd";
	init.params = { { "size", Type::of(TypeKind::Int) } };
	init.return_type = Type::of(TypeKind::Void);
	squad.methods = { init };
	project.foreign["res://units/squad.gd"] = squad;
	project.add_script("res://tools/grid.pet", "extends Node\n\npub const SIZE = 16\nconst HIDDEN = 1\n\npub static func cell(x: int) -> int:\n\treturn x / SIZE\n\npub func clear():\n\tpass\n");
	return project;
}

std::string errors(const std::string &p_body, const std::string &p_header = "extends Node") {
	return messages(compile_in(p_header + "\n\nfunc f(w: Weapon, n: Node, e: Enemy) -> void:\n\t" + p_body + "\n", project()));
}

} // namespace

TEST_CASE("a class_name names a class of another script") {
	CHECK(errors("var d: float = w.damage\n\tvar s: String = w.describe()\n\tvar m: PackedScene[Node3D] = w.model\n\tw.damage = 3").empty());
	CHECK(errors("var weapons: Array[Weapon] = [w]\n\tvar first: Weapon = weapons[0]").empty());
	CHECK(errors("var r: Resource = w").empty());
	CHECK(contains(errors("var x := w.secret"), "\"secret\" of Weapon is not pub."));
	CHECK(contains(errors("w.hidden()"), "\"hidden()\" of Weapon is not pub."));
	CHECK(contains(errors("w.describe(1)"), "takes 0 argument(s), 1 given"));
	CHECK(contains(errors("var x: Weapon = n"), "Cannot assign a value of type Node as Weapon"));
	CHECK(contains(errors("var x: Enemy = w"), "Cannot assign a value of type Weapon as Enemy"));
}

// Spec §4.1. Of two scripts with one name, the one the engine's global class
// table does not list reports it, as in GDScript
// (modules/gdscript/gdscript_analyzer.cpp:396-406; ed1daf0).
TEST_CASE("a class_name is no name of the engine, the language, an autoload or another class") {
	FakeProject listed = project();
	listed.global_classes["Here"] = "res://test.pet";
	const auto named = [&](const std::string &p_name) { return messages(compile_in("class_name " + p_name + "\nextends Node\n", listed)); };
	CHECK(named("Timer") == "1:12: \"Timer\" is the name of an engine class.\n");
	CHECK(named("Vector2") == "1:12: \"Vector2\" is the name of a built-in type.\n");
	CHECK(named("Result") == "1:12: \"Result\" is the name of a standard type.\n");
	CHECK(named("CancelReason") == "1:12: \"CancelReason\" is the name of a standard type.\n");
	CHECK(named("Audio") == "1:12: \"Audio\" is the name of an autoload.\n");
	CHECK(named("Weapon") == "1:12: \"Weapon\" is already the class_name of res://weapon.pet.\n");
	CHECK(named("Legacy") == "1:12: \"Legacy\" is already the class_name of res://legacy.gd.\n");
	CHECK(named("Here").empty());
	// An inner class is no global name: it may hide a standard type or an
	// autoload as the nearer name (spec §11.1).
	CHECK(messages(compile_in("extends Node\nclass Result:\n\tpass\nclass Audio:\n\tpass\n", listed)).empty());
	CHECK(messages(compile_in("extends Node\nclass Weapon:\n\tpass\n", listed)) == "2:7: \"Weapon\" is already the class_name of res://weapon.pet.\n");
}

// A type of the file may not take its class_name (spec §4.1). The first,
// found by fuzzing, typed the struct it constructs as the class.
TEST_CASE("no type of the file takes its class_name") {
	FakeProject listed;
	listed.global_classes["Coin"] = "res://test.pet";
	for (const auto &[declared, at] : { std::pair("struct Coin:\n\tvar value: int = 1\nfunc take() -> Coin:\n\treturn Coin()\n", "2:8"), std::pair("enum Coin { A }\n", "2:6"), std::pair("enum Coin { A(x: int) }\n", "2:6"), std::pair("interface Coin:\n\tfunc f()\n", "2:11"), std::pair("class Coin:\n\tpass\n", "2:7"), std::pair("class Holder:\n\tstruct Coin:\n\t\tvar value: int = 1\n", "3:9") }) {
		const std::string source = std::string("class_name Coin\n") + declared;
		const std::string expected = std::string(at) + ": \"Coin\" is already declared.\n";
		CHECK(messages(compile(source)) == expected);
		CHECK(messages(compile_in(source, listed)) == expected);
	}
}

// Spec §4.1: an enum, a struct or an interface of the class or of one around
// it comes before another file's class name, as in aarpg-tutorial (corpus v2,
// Player/scripts/states/state.gd:1 and abilities/boomerang.gd:3).
TEST_CASE("a class's enum or interface may share another file's class name") {
	const auto check = [](const std::string &p_source) { return messages(compile_in(p_source, project())); };
	CHECK(check("extends Node\nenum Weapon { A }\n\nfunc f() -> void:\n\tvar w: Weapon = Weapon.A\n\tprint(w)\n\nclass Holder:\n\tfunc g() -> Weapon:\n\t\treturn Weapon.A\n").empty());
	CHECK(check("extends Node\ninterface Weapon:\n\tfunc fire()\n\nfunc f(w: Weapon) -> void:\n\tw.fire()\n").empty());
}

TEST_CASE("members without pub are visible in their own file and subclasses (spec §4.2)") {
	FakeProject classes = project();
	const std::string door = "class_name Door\nextends Node\n\nsignal opened\npub signal closed\nvar code := 1\nenum { SHUT, OPEN }\n\nfunc knock() -> void:\n\tpass\n\nstatic func make() -> void:\n\tpass\n\ninterface Lock:\n\tfunc open()\n";
	classes.add_script("res://door.pet", door, "Door");
	const auto with_door = [&](const std::string &p_body) {
		return messages(compile_in("extends Node\n\nfunc f(d: Door) -> void:\n\t" + p_body + "\n", classes));
	};
	CHECK(with_door("var s: Signal = d.closed").empty());
	CHECK(contains(with_door("var s: Signal = d.opened"), "The signal \"opened\" of Door is not pub."));
	CHECK(contains(with_door("var l: Door.Lock"), "Door.Lock is not pub"));
	CHECK(contains(with_door("print(d.code)"), "\"code\" of Door is not pub."));
	// The fix makes it pub where it is declared, before static and the
	// keyword; an unnamed enum by its keyword.
	const auto fixed_door = [&](const std::string &p_body, const std::string &p_declared) {
		const std::string user = "extends Node\n\nfunc f(d: Door) -> void:\n\t" + p_body + "\n";
		std::string made_pub = door;
		made_pub.insert(made_pub.find("\n" + p_declared) + 1, "pub ");
		return std::pair(fixed_in(user, classes), "res://door.pet:\n" + made_pub + "res://test.pet:\n" + user);
	};
	for (const auto &[body, declared] : { std::pair("print(d.code)", "var code"), std::pair("print(Door.SHUT)", "enum {"), std::pair("Door.make()", "static func make"), std::pair("var l: Door.Lock? = None", "interface Lock") }) {
		const auto [fixed, expected] = fixed_door(body, declared);
		CHECK(fixed == expected);
	}
	// Of other instances too, here in a subclass.
	const compiler::CompileResult sub = compile_in("extends Door\n\nfunc f(other: Door) -> int:\n\tother.knock()\n\tvar s: Signal = other.opened\n\treturn other.code\n", classes);
	CHECK_MESSAGE(sub.ok(), messages(sub));
}

TEST_CASE("a method of another object is a value, which does not keep the object (spec §3.11)") {
	const compiler::CompileResult result = compile_in("extends Node\n\nfunc f(w: Weapon, e: Enemy) -> String:\n\tvar hit: Combat.Damageable = e\n\tvar a := e.damage\n\tvar b := hit.damage\n\tvar c := e.rotate_y\n\tvar describe := w.describe\n\treturn describe.call()\n", project());
	REQUIRE_MESSAGE(result.ok(), messages(result));
	CHECK(contains(errors("var x := w.hidden"), "\"hidden()\" of Weapon is not pub."));
	CHECK(contains(errors("var x := Weapon.new().describe"), "nothing else holds this new Weapon."));
	CHECK(contains(errors("var x := RandomNumberGenerator.new().randi"), "nothing else holds this new RandomNumberGenerator"));
	CHECK(!contains(errors("var x := Node.new().queue_free"), "nothing else holds"));
}

TEST_CASE("a pub declaration shows only pub types (spec §4.2)") {
	const auto errors_of_class = [](const std::string &p_members) {
		return messages(compile_in("class_name Vault\nextends Node\n\nstruct Coin:\n\tvar value: int = 1\n\nenum Hidden { A, B }\n\ninterface Lock:\n\tfunc open()\n\nclass Badge:\n\tvar rank := 3\n\n" + p_members, FakeProject()));
	};
	CHECK(errors_of_class("var coins: Array[Coin] = []\n\nfunc take(lock: Lock) -> Coin:\n\treturn Coin()\n").empty());
	CHECK(contains(errors_of_class("pub var coins: Array[Coin] = []\n"), "Vault.Coin is not pub, but the pub \"coins\" shows it."));
	CHECK(fixed_in("class_name Vault\nextends Node\n\nstruct Coin:\n\tvar value: int = 1\n\npub var coins: Array[Coin] = []\n", FakeProject()) == "res://test.pet:\nclass_name Vault\nextends Node\n\npub struct Coin:\n\tvar value: int = 1\n\npub var coins: Array[Coin] = []\n");
	// Not where pub would show another type that is not pub.
	CHECK(fixed_in("class_name Vault\nextends Node\n\nstruct Inner:\n\tvar value: int = 1\n\nstruct Box:\n\tvar value: Inner\n\npub func take(b: Box) -> void:\n\tpass\n", FakeProject()) == "no such fix");
	CHECK(contains(fixed_in("class_name Vault\nextends Node\n\nstruct Twig:\n\tvar children: Array[Twig] = []\n\npub func take(t: Twig) -> void:\n\tpass\n", FakeProject()), "pub struct Twig:"));
	CHECK(contains(errors_of_class("pub func pick(lock: Lock?) -> void:\n\tpass\n"), "Vault.Lock is not pub, but the pub \"pick()\" shows it"));
	CHECK(contains(errors_of_class("pub signal turned(state: Hidden)\n"), "is not pub, but the pub signal \"turned\" shows it"));
	CHECK(contains(errors_of_class("pub func make() -> Badge:\n\treturn Badge.new()\n"), "Vault.Badge is not pub, but the pub \"make()\" shows it"));
	CHECK(contains(errors_of_class("pub struct Purse:\n\tvar coin: Coin\n"), "Vault.Coin is not pub, but the field \"coin\" of the pub Purse shows it"));
	CHECK(contains(errors_of_class("pub var count := Coin()\n"), "the pub \"count\" shows it"));
}

TEST_CASE("declarations typed by scenes or resources are not known to other scripts") {
	FakeProject classes = project();
	classes.resources["res://style.tres"] = { "Texture2D", "" };
	classes.add_script("res://spawner.pet", "class_name Spawner\nextends Node\n\npub var enemy_scene = preload(\"res://enemy.tscn\")\n", "Spawner");
	classes.add_script("res://visuals.pet", "class_name Visuals\nextends Node\n\npub const STYLE := preload(\"res://style.tres\")\npub const STYLES = [STYLE]\n\npub struct Look:\n\tvar style = STYLE\n\n\npub static func paint(style := STYLE) -> void:\n\tpass\n", "Visuals");
	const auto errors = [&](const std::string &p_read) { return messages(compile_in("extends Node\n\nfunc f(s: Spawner, v: Visuals) -> void:\n\tprint(" + p_read + ")\n", classes)); };
	CHECK(errors("s.enemy_scene") == "4:8: The type of Spawner.enemy_scene is not known here; declare it, as in `pub var enemy_scene: T`.\n");
	CHECK(errors("Visuals.STYLE") == "4:8: The type of Visuals.STYLE is not known here; declare it, as in `pub const STYLE: T = ...`.\n");
	CHECK(errors("v.STYLES") == "4:8: The type of Visuals.STYLES is not known here; declare it, as in `pub const STYLES: T = ...`.\n");
	// Where a call or a function value needs a parameter's type, and where
	// the code needs a struct's layout, which a function's signature does too.
	CHECK(errors("Visuals.paint()") == "4:8: The type of the parameter \"style\" of paint() is not known here; declare it, as in `style: T = ...`.\n");
	CHECK(errors("v.paint") == "4:8: The type of the parameter \"style\" of paint() is not known here; declare it, as in `style: T = ...`.\n");
	CHECK(errors("Visuals.Look() == Visuals.Look()") == "4:2: The type of Visuals.Look.style is not known here; declare it, as in `var style: T = ...`.\n");
	CHECK(messages(compile_in("extends Node\n\nfunc f(look: Visuals.Look) -> void:\n\tpass\n", classes)) == "3:1: The type of Visuals.Look.style is not known here; declare it, as in `var style: T = ...`.\n");
	// A subclass checks its base's declarations with the resources.
	require_ok(compile_in("extends Visuals\n\nfunc f() -> void:\n\tvar t: Texture2D = STYLE\n\tpaint(t)\n", classes));
}

TEST_CASE("T? and common types of a class of this language keep its class") {
	CHECK(errors("var weapons: Array[Weapon] = [w]\n\tvar last: Weapon? = weapons.pop_back()\n\tif last != None:\n\t\tprint(last.describe())").empty());
	// Enemy extends Node3D, Timer extends Node: the conditional is a Node (spec §5.5).
	CHECK(errors("var b := true\n\tvar t := Timer.new()\n\tvar x: Node = e if b else t").empty());
}

TEST_CASE("a method of another class, another instance or an interface is called directly (spec §8.1)") {
	FakeProject classes = project();
	classes.add_script("res://shield.pet", "class_name Shield\nextends Node\n\npub func hit(amount: float, crit: bool = false) -> Array[int]:\n\treturn []\n\nfunc _ready():\n\tpass\n", "Shield");
	const compiler::CompileResult result = compile_in(
			"class_name Gate\nextends Node\n\npub func id() -> int?:\n\treturn 1\n\n"
			"func f(w: Weapon, s: Shield, d: Combat.Damageable, other: Gate) -> void:\n\tvar text := w.describe()\n\tvar hits := s.hit(2)\n\td.damage(5)\n\tvar i := other.id()\n\ts._ready()\n",
			classes);
	REQUIRE_MESSAGE(result.ok(), messages(result));
}

TEST_CASE("an interface is described in slots, for the entry checks and signatures (spec §3.9, §10.1)") {
	FakeProject classes = project();
	classes.add_script("res://heal.pet", "class_name Heal\n\npub interface Healable:\n\tfunc heal(amount: float)\n", "Heal");
	const compiler::CompileResult result = compile_in("extends Node\n\nfunc a(d: Combat.Damageable) -> void:\n\tpass\n\nfunc b(h: Heal.Healable) -> void:\n\tpass\n\nfunc c(all: Array[Heal.Healable]) -> void:\n\tpass\n", classes);
	REQUIRE_MESSAGE(result.ok(), messages(result));
	const std::vector<bytecode::TypeDesc> &types = result.module.types;
	const auto param = [&](const char *p_function) -> const bytecode::Slot & { return function_named(result.module, p_function).params[0]; };
	const bytecode::ClassRef &a = types[param("a").type].object;
	CHECK((a.name == "Object" && a.script == "res://combat.pet" && a.interface_name == "Damageable"));
	const bytecode::ClassRef &b = types[param("b").type].object;
	CHECK((b.script == "res://heal.pet" && b.interface_name == "Healable"));
	const bytecode::TypeDesc &c = types[param("c").type];
	CHECK((c.kind == bytecode::TypeKind::Array && types[c.element].object == b));
	const bytecode::Slot none;
	CHECK(bytecode::signature_key(types, { param("a") }, 0, none) != bytecode::signature_key(types, { param("b") }, 0, none));
}

TEST_CASE("an autoload is a value of its script's class (spec §7.3)") {
	CHECK(errors("Audio.play(\"sounds/land.ogg\")").empty());
	CHECK(contains(errors("Audio.play(1)"), "Cannot pass a value of type int as String"));
}

// Pixelorama's Export, cut down.
TEST_CASE("an autoload's name stands for its class in a type, after nearer names (spec §11.1)") {
	FakeProject p = project();
	p.add_script("res://export.pet", "extends Node\n\npub enum FileFormat { PNG, GIF }\n\npub class Action:\n\tpub var key := 1\n\npub struct Frame:\n\tvar index: int = 0\n");
	p.autoloads["Export"] = "res://export.pet";
	const auto in = [&](const std::string &p_members) { return compile_in("extends Node\n\n" + p_members, p); };
	// Also where a type stands in an expression.
	const compiler::CompileResult result = in("func get_export() -> Export:\n\treturn Export\n\n"
											  "func f(n: Node, actions: Array[Export.Action]) -> void:\n\tvar format: Export.FileFormat = Export.FileFormat(1)\n\tformat = Export.FileFormat.PNG\n"
											  "\tvar frame: Export.Frame = Export.Frame()\n\tvar e := n as Export\n\tvar v: ValueManager = ValueManager\n");
	REQUIRE_MESSAGE(result.ok(), messages(result));
	CHECK(contains(messages(in("var x: ValueManager.Thing\n")), "ValueManager is a class of another language, which has no interfaces."));
	// A type this class declares by the name comes first.
	CHECK(in("enum Export { CSV }\n\nfunc f() -> Export:\n\treturn Export.CSV\n").ok());
	// A constant by the name is the autoload's class in GDScript's types.
	const std::string aliased = messages(in("const Export = preload(\"res://export.pet\")\n\nfunc f(v: Variant) -> bool:\n\treturn v is Export\n"));
	CHECK(contains(aliased, "The constant Export has the name of an autoload, which GDScript takes in a type. Rename the constant."));
	CHECK(in("const Export = preload(\"res://export.pet\")\n\nfunc f() -> void:\n\tExport.new()\n").ok());
	// Only the declarations are checked while a script loads.
	CHECK(compile_in("extends Node\n\npub var format: Export.FileFormat\npub var values: ValueManager?\n", p, true).ok());
	// A struct that holds itself through one is seen.
	const std::string game = "class_name Game\nextends Node\n\npub struct Piece:\n\tvar cell: Board.Cell\n";
	p.add_script("res://test.pet", game, "Game");
	p.add_script("res://board.pet", "extends Node\n\npub struct Cell:\n\tvar piece: Game.Piece\n");
	p.autoloads["Board"] = "res://board.pet";
	CHECK(contains(messages(compile_in(game, p)), "Piece contains itself through Piece.cell, Cell.piece"));
}

TEST_CASE("a scene autoload's name stands for its root's class (spec §11.1)") {
	FakeProject p = project();
	p.add_script("res://hud.pet", "extends CanvasLayer\n\npub class Bar:\n\tpass\n\npub func flash() -> void:\n\tpass\n");
	compiler::Scene hud;
	hud.path = "res://hud.tscn";
	hud.nodes = { { ".", "CanvasLayer", "res://hud.pet" } };
	compiler::Scene music;
	music.path = "res://music.tscn";
	music.nodes = { { ".", "Node", "" } };
	p.scenes = { hud, music };
	p.autoloads["Hud"] = "res://hud.tscn";
	p.autoloads["Music"] = "res://music.tscn";
	const auto in = [&](const std::string &p_body) { return messages(compile_in("extends Node\n\nfunc f() -> void:\n\t" + p_body + "\n", p)); };
	CHECK(in("var h: Hud = Hud\n\th.flash()\n\tvar b: Hud.Bar = Hud.Bar.new()\n\tvar m: Music = Music\n\tvar mode: Music.ProcessMode = Node.PROCESS_MODE_ALWAYS").empty());
	// A root without a script is of its engine class.
	CHECK(contains(in("Music.flash()"), "\"flash()\""));
	CHECK(contains(in("var x: Music.Nope"), "Unknown type \"Music.Nope\"."));
}

TEST_CASE("classes may refer to each other") {
	const compiler::CompileResult result = compile_in("extends Node\n\nfunc f(a: A) -> void:\n\tvar b: B? = a.b\n\tif b != None:\n\t\tvar back: A? = b.a\n", project());
	CHECK_MESSAGE(result.ok(), messages(result));
}

TEST_CASE("names that are not classes of this language") {
	CHECK(contains(errors("var x: Gone"), "Gone (res://gone.gd) cannot be read."));
	CHECK(contains(errors("var x: Legacy.Thing"), "Legacy is a class of another language, which has no interfaces."));
	CHECK(contains(errors("var x: Broken? = None\n\tif x != None:\n\t\tprint(x.x)"), "Broken.x has errors (res://broken.pet, line 3)."));
	CHECK(contains(errors("var x: Combat.Nope"), "Combat declares no class, interface, struct or enum \"Nope\""));
}

TEST_CASE("other scripts see what the parser recovers of a script with syntax errors") {
	CHECK(errors("Typing.new().hit(Typing.new().hp)").empty());
	CHECK(contains(errors("Typing.new().heal(1)"), "Typing has no method \"heal()\"; res://typing.pet has syntax errors (line 5)."));
	CHECK(contains(errors("print(Typing.new().armor)"), "Typing has no property \"armor\"; res://typing.pet has syntax errors (line 5)."));
	CHECK(contains(errors("print(w.armor)"), "Weapon has no property \"armor\"."));
	CHECK(contains(errors("print(Typing.new().x)"), "Typing.x has errors (res://typing.pet, line 7)."));
	// A missing block is an error of its header, a getter's body is not the property's.
	CHECK(contains(errors("Typing.new().empty()"), "Typing.empty() has errors (res://typing.pet, line 8)."));
	CHECK(errors("print(Typing.new().after)").empty());
}

TEST_CASE("other scripts use the declarations of a script that have no errors") {
	CHECK(errors("print(Partly.new().good + Partly.new().ok())").empty());
	CHECK(contains(errors("print(Partly.new().bad)"), "Partly.bad has errors (res://partly.pet, line 4)."));
	CHECK(contains(errors("Partly.new().takes(null)"), "Partly.takes() has errors (res://partly.pet, line 7)."));
	CHECK(contains(errors("print(Partly.LIMIT)"), "Partly.LIMIT has errors (res://partly.pet, line 9)."));
	CHECK(contains(errors("var h: Partly.Hit"), "Partly.Hit has errors (res://partly.pet, line 11)."));
	// Implementing an interface is one: the class is usable but not as it.
	CHECK(errors("var h: Node3D = Half.new()").empty());
	CHECK(contains(errors("var d: Combat.Damageable? = Half.new()"), "Half implements Combat.Damageable with errors (res://half.pet, line 1)."));
	CHECK(contains(errors("var all: Array[Combat.Damageable] = [Half.new()]"), "Half implements Combat.Damageable with errors (res://half.pet, line 1)."));
}

TEST_CASE("a subclass of a base with errors is checked against the declarations of the base, but not compiled") {
	const std::string base_errors = "1:9: Base script res://partly.pet has errors (line 4).\n";
	CHECK(errors("print(good + ok())\n\tprint(bad)\n\tvar s: String = 1\n\tvar l: LIMIT", "extends Partly") == base_errors + "5:8: Partly.bad has errors (res://partly.pet, line 4).\n6:18: Cannot assign a value of type int as String.\n7:9: Partly.LIMIT has errors (res://partly.pet, line 9).\n");
	// An override is not compared with a function with errors.
	CHECK(errors("pass\n\nfunc takes(m) -> void:\n\tpass", "extends Partly") == base_errors + "6:6: Partly.takes() has errors (res://partly.pet, line 7).\n");
	CHECK(contains(errors("var d: Combat.Damageable? = self", "extends Half"), "res://test.pet implements Combat.Damageable with errors (res://half.pet, line 1)."));
	// Nor is a subclass of it compiled.
	FakeProject p = project();
	p.add_script("res://heir.pet", "extends Partly\n", "Heir");
	CHECK(messages(compile_in("extends Heir\n", p)) == "1:9: Base script res://heir.pet has errors (line 1).\n");
	// What a base recovers from syntax errors, and the note on what it may have lost.
	CHECK(errors("hit(hp)\n\theal(1)\n\tprint(x)", "extends Typing") == "1:9: Base script res://typing.pet has errors (line 6).\n"
																		"5:2: Function \"heal()\" not found in the class or its base Typing; res://typing.pet has syntax errors (line 5).\n"
																		"6:8: Typing.x has errors (res://typing.pet, line 7).\n");
}

TEST_CASE("GDScript classes and autoloads as reflection shows them (spec §11.1)") {
	const auto in = [](const std::string &p_body) {
		return messages(compile_in("extends Node\n\nfunc f(l: Legacy, old: OldLegacy, n: Node) -> void:\n\t" + p_body + "\n", project()));
	};
	// Objects are T?, value types as declared, untyped ones Variant.
	CHECK(in("var t: Node3D? = l.target\n\tvar s: float = l.speed\n\tvar b: Legacy? = l.buddy").empty());
	CHECK(contains(in("var t: Node3D = l.target"), "Node3D?"));
	CHECK(contains(in("var s: int = l.speed"), "int(x)"));
	CHECK(contains(in("print(l.anything + 1)"), "Variant"));
	CHECK(in("l.speed = 2.5").empty());
	CHECK(contains(in("print(l.nope)"), "Legacy has no property \"nope\""));
	CHECK(in("print(l.position)").empty());

	// Methods and signals are checked like the engine's.
	CHECK(in("var hit: bool = l.hit(3)\n\tl.scored.emit(10)").empty());
	CHECK(contains(in("l.hit(\"no\")"), "String"));
	CHECK(contains(in("l.scored.emit(\"no\")"), "String"));
	// A signal's objects are T? too, connected directly or by a literal name.
	CHECK(in("l.picked.connect(func(item: Node?): pass)\n\tl.connect(\"picked\", func(item: Node?): pass)").empty());
	CHECK(contains(in("l.picked.connect(func(item: Node): pass)"), "Signal(Node?) passes Node? as argument 1, which func(Node) does not take."));
	CHECK(contains(in("l.connect(\"picked\", func(item: Node): pass)"), "Signal(Node?) passes Node? as argument 1, which func(Node) does not take."));

	// A class extends the scripts it extends; as and is name them.
	CHECK(in("var as_base: Legacy = old\n\tvar l2: Legacy? = n as Legacy\n\tif n is OldLegacy:\n\t\tpass").empty());
	CHECK(contains(in("var o: OldLegacy = l"), "OldLegacy"));

	// An autoload is typed by its script's class, also without a class_name.
	CHECK(in("var p: float = ValueManager.drop_percent * 2.0\n\tValueManager.spawn(3)").empty());
	CHECK(contains(in("ValueManager.spawn(\"no\")"), "String"));
}

// GDScript can leave a script whose compile failed half prepared: compiling a
// script that extends it filled its engine class, variables, constants and
// signals, and none of its functions (modules/gdscript/gdscript_compiler.cpp:
// 2719-2762, 2783, 2803-2826, 2843-3011; 6b1d992). A compiled script lists each
// function declared at its top level (2539-2541, 3017-3025).
TEST_CASE("a GDScript class whose functions the engine does not list cannot be read") {
	FakeProject p = project();
	compiler::ForeignClass half;
	half.native = "Resource";
	half.properties = { { "event_id", Type::of(TypeKind::String), true, "res://event.gd" } };
	half.constants = { { "LIMIT", Type::of(TypeKind::Int), false, "res://event.gd" } };
	p.foreign["res://event.gd"] = half;
	p.global_classes["Event"] = "res://event.gd";
	p.sources["res://event.gd"] = "class_name Event\nextends Resource\n\nconst LIMIT := 3\n\n@export var event_id: String\n\n\n"
								  "@warning_ignore(\"unused_parameter\") static func find(id: String) -> Event:\n\treturn null\n";
	// One that extends it, compiled with it so, lists its own functions only.
	compiler::ForeignClass hub;
	hub.native = "Resource";
	hub.base = "res://event.gd";
	hub.properties = half.properties;
	compiler::EngineMethod open;
	open.name = "open";
	open.owner = "res://event_hub.gd";
	open.return_type = Type::of(TypeKind::Void);
	hub.methods = { open };
	hub.constants = half.constants;
	p.foreign["res://event_hub.gd"] = hub;
	p.global_classes["EventHub"] = "res://event_hub.gd";
	p.sources["res://event_hub.gd"] = "class_name EventHub\nextends Event\n\n\nfunc open() -> void:\n\tpass\n";
	// A valid one that declares no function at its top level: lambdas and an
	// inner class's functions are not its own.
	compiler::ForeignClass plain;
	plain.native = "Resource";
	plain.properties = { { "amount", Type::of(TypeKind::Int), true, "res://plain.gd" } };
	p.foreign["res://plain.gd"] = plain;
	p.global_classes["Plain"] = "res://plain.gd";
	p.sources["res://plain.gd"] = "class_name Plain\nextends Resource\n\nvar amount: int\nvar make := func() -> int: return 1\nvar later := func():\n\tpass\n\n\n"
								  "class Inner:\n\tfunc f() -> void:\n\t\tpass\n";
	// A compile that stopped at a function keeps those before it, here a
	// setter and reset() (gdscript_compiler.cpp:3017-3037); a valid one lists
	// them all.
	const auto method = [](const std::string &p_name, const std::string &p_owner) {
		compiler::EngineMethod made;
		made.name = p_name;
		made.owner = p_owner;
		made.return_type = Type::of(TypeKind::Void);
		return made;
	};
	const std::string body = "extends Node\n\nvar most := 50:\n\tset(value):\n\t\tmost = value\n\n\nfunc reset() -> void:\n\tpass\n\n\nfunc damage() -> void:\n\tmost -= 1\n";
	for (const std::string name : { "Display", "Whole" }) {
		const std::string path = name == "Display" ? "res://display.gd" : "res://whole.gd";
		compiler::ForeignClass compiled;
		compiled.native = "Node";
		compiled.properties = { { "most", Type::of(TypeKind::Int), true, path } };
		compiled.methods = { method("@most_setter", path), method("reset", path) };
		if (name == "Whole") {
			compiled.methods.push_back(method("damage", path));
		}
		p.foreign[path] = compiled;
		p.global_classes[name] = path;
		p.sources[path] = "class_name " + name + "\n" + body;
	}

	const auto in = [&](const std::string &p_parameter, const std::string &p_body) {
		return messages(compile_in("extends Node\n\nfunc f(" + p_parameter + ") -> void:\n\t" + p_body + "\n", p));
	};
	CHECK(contains(in("e: Event", "print(e.event_id)"), "Event (res://event.gd) cannot be read."));
	CHECK(contains(in("h: EventHub", "h.open()"), "EventHub (res://event_hub.gd) cannot be read."));
	CHECK(in("p: Plain", "p.amount += 1").empty());
	CHECK(contains(in("d: Display", "d.reset()"), "Display (res://display.gd) cannot be read."));
	CHECK(in("w: Whole", "w.reset()\n\tw.damage()").empty());
}

TEST_CASE("a constant of a preloaded script names its class (spec §2.1)") {
	const auto in = [](const std::string &p_body, const std::string &p_members = "") {
		return messages(compile_in("extends Node\n\nconst Unit = preload(\"res://units/unit.gd\")\nconst Grid = preload(\"tools/grid.pet\")\n" + p_members + "\nfunc f(n: Node) -> void:\n\t" + p_body + "\n", project()));
	};
	// As a type, in is and as, and with new(), static methods and constants.
	CHECK(in("var u: Unit = Unit.new()\n\tu.position = Vector2.ONE * Unit.TILE_SIZE\n\tvar made: Node2D? = Unit.make(2)\n\tif n is Unit:\n\t\tpass\n\tvar maybe: Unit? = n as Unit\n\tsquad.append(u)", "var squad: Array[Unit] = []\n").empty());
	CHECK(in("var g: Grid = Grid.new()\n\tg.clear()\n\tvar c: int = Grid.cell(40) + Grid.SIZE").empty());
	CHECK(contains(in("Unit.move()"), "\"move()\" of res://units/unit.gd is not static; call it on an object."));
	CHECK(contains(in("Unit.missing()"), "res://units/unit.gd has no method \"missing()\"."));
	CHECK(contains(in("Unit.make(\"two\")"), "String"));
	CHECK(contains(in("Unit.TILE_SIZE = 3.0"), "Cannot assign to the constant \"TILE_SIZE\"."));
	CHECK(contains(in("print(Unit.NOPE)"), "res://units/unit.gd has no constant \"NOPE\"."));
	CHECK(contains(in("Grid.clear()"), "\"clear()\" of res://tools/grid.pet is not static"));
	CHECK(contains(in("print(Grid.HIDDEN)"), "The constant \"HIDDEN\" of res://tools/grid.pet is not pub."));
	// Where a value is expected, it is the script.
	CHECK(in("n.set_script(Unit)\n\tvar s: GDScript = Unit\n\tvar g: Script = Grid").empty());
	CHECK(contains(in("var s: Node = Unit"), "Cannot assign a value of type GDScript as Node"));
	// A local constant, and the preload itself.
	CHECK(in("const Squad = preload(\"res://units/squad.gd\")\n\tvar s: Squad = Squad.new(3)\n\tvar u := preload(\"res://units/unit.gd\").new()\n\tvar c := preload(\"res://tools/grid.pet\").cell(1)").empty());
	// new() takes what _init does.
	CHECK(contains(in("var s := preload(\"res://units/squad.gd\").new()"), "takes 1 argument(s), 0 given"));
	// new as a value, the script's (spec §3.11).
	CHECK(in("const Squad = preload(\"res://units/squad.gd\")\n\tvar make: func(int) -> Squad = Squad.new\n\tvar s: Squad = make.call(3)").empty());
}

// A local constant names the class as a constant of the class does (spec
// §2.1, §4.5), also before its enums and structs.
TEST_CASE("a local constant of a preloaded script reaches the enums and structs of its class") {
	FakeProject project;
	project.add_script("res://board.pet", "extends Node\n\npub enum Side { LEFT, RIGHT }\n\npub struct Cell:\n\tvar x: int\n");
	const compiler::CompileResult result = compile_in("extends Node\n\nfunc f() -> int:\n\tconst Board = preload(\"res://board.pet\")\n\tvar side: Board.Side = Board.Side(1)\n\tvar cell := Board.Cell(x = 2)\n\treturn cell.x if side == Board.Side.RIGHT else 0\n", project);
	CHECK_MESSAGE(result.ok(), messages(result));
}

TEST_CASE("GDScript classes by class_name: new(), static methods and constants (spec §11.1)") {
	CHECK(errors("var l: Legacy = Legacy.new()\n\tvar c: int = Legacy.count()\n\tvar s: float = Legacy.MAX_SPEED").empty());
	CHECK(contains(errors("Legacy.hit(1)"), "\"hit()\" of Legacy is not static"));
	CHECK(errors("var l: Legacy = Legacy.new()\n\tvar c: int = l.count()").empty());
}

// As sourceofmana's Stats calls Formula, a GDScript class that names Stats
// back (sources/actor/Stats.gd:60, sources/actor/stat/Formula.gd).
TEST_CASE("a class of another language named globally loads where it is used, so it closes no load cycle (spec §7.6, §11.1)") {
	FakeProject classes = project();
	compiler::ForeignClass formula;
	formula.native = "RefCounted";
	compiler::EngineMethod regen;
	regen.name = "regen";
	regen.owner = "res://formula.gd";
	regen.is_static = true;
	regen.params = { { "stats", Type::object("Node", true) } };
	regen.return_type = Type::of(TypeKind::Float);
	formula.methods = { regen };
	classes.foreign["res://formula.gd"] = formula;
	classes.resources["res://formula.gd"] = { "GDScript", "" };
	classes.sources["res://formula.gd"] = "class_name Formula\n\n\nstatic func regen(stats: Stats) -> float:\n\treturn 1.0\n";
	classes.global_classes["Formula"] = "res://formula.gd";
	classes.global_classes["Stats"] = "res://test.pet";
	const compiler::CompileResult result = compile_in("class_name Stats\nextends Node\n\nfunc f() -> float:\n\treturn Formula.regen(self)\n", classes);
	REQUIRE_MESSAGE(result.ok(), messages(result));
	find_instruction(function_named(result.module, "f"), bytecode::Op::LOAD_RESOURCE);
	CHECK(result.module.constants_function == -1);
}

TEST_CASE("the declarations know the classes that preloads of scripts name (spec §2.1)") {
	// Of this language from its header; of another without a global name not
	// at all, as no script is loaded.
	const compiler::CompileResult result = compile_in("extends Node\n\nconst Grid = preload(\"res://tools/grid.pet\")\nconst Unit = preload(\"res://units/unit.gd\")\n\npub signal spawned(u: Unit)\npub var grid: Grid?\npub var unit: Unit?\n\npub func f(u: Unit) -> Unit:\n\treturn u\n", project(), true);
	CHECK_MESSAGE(result.ok(), messages(result));
	FakeProject classes = project();
	classes.add_script("res://board.pet", "class_name Board\nextends Node\n\nconst Grid = preload(\"res://tools/grid.pet\")\n\npub var grid: Grid?\n", "Board");
	CHECK(messages(compile_in("extends Node\n\nfunc f(b: Board) -> void:\n\tvar g = b.grid\n\tif g != None:\n\t\tg.clear()\n", classes)).empty());
	// A subclass uses the constant by its bare name (spec §4.5).
	CHECK(messages(compile_in("extends Board\n\nfunc f() -> int:\n\treturn Grid.cell(3)\n", classes)).empty());
}

TEST_CASE("the declarations do not load scripts of other languages (spec §11.1)") {
	// The global class list names a class's base; members, and an autoload
	// without a class_name, are known only when the script is loaded.
	const compiler::CompileResult result = compile_in(
			"extends Node\n\npub var buddy: Legacy?\nvar percent = ValueManager.drop_percent\n\npub func take(l: OldLegacy) -> Legacy:\n\treturn l\n", project(), true);
	CHECK_MESSAGE(result.ok(), messages(result));
}

TEST_CASE("implements: the class has every method of the interface, pub, not static and with its signature (spec §3.9)") {
	const auto header = [](const std::string &p_methods) {
		return messages(compile_in("extends Node3D implements Combat.Damageable\n" + p_methods + "\n", project()));
	};
	CHECK(header("\npub func damage(amount: float):\n\tpass").empty());
	CHECK(contains(header(""), "The class does not implement damage() of Combat.Damageable."));
	CHECK(contains(header("\nfunc damage(amount: float):\n\tpass"), "implements Combat.Damageable and must be pub"));
	CHECK(contains(header("\npub static func damage(amount: float):\n\tpass"), "\"damage()\" implements Combat.Damageable, so it cannot be static."));
	CHECK(contains(header("\npub func damage(amount: int):\n\tpass"), "does not have the signature that Combat.Damageable declares, func(float)."));
	const std::string awaits = "extends Node3D implements Combat.Damageable\n\npub func damage(amount: float):\n\tawait ready\n";
	CHECK(fixed_in(awaits, project(), "Write async func") == "no such fix");
	CHECK(contains(messages(compile_in("extends Node implements Weapon\n", project())), "Weapon is not an interface."));
	// A call through the interface may leave out what it writes `= ...`, which
	// the implementation gives a default.
	FakeProject guns = project();
	guns.add_script("res://guns.pet", "class_name Guns\n\npub interface Gun:\n\tfunc fire(times: int = ...) -> int\n", "Guns");
	CHECK(messages(compile_in("extends Node implements Guns.Gun\npub func fire(times: int = 3) -> int:\n\treturn times\nfunc f(g: Guns.Gun) -> int:\n\treturn g.fire() + g.fire(2)\n", guns)).empty());
	CHECK(contains(messages(compile_in("extends Node implements Guns.Gun\npub func fire(times: int) -> int:\n\treturn times\n", guns)), "\"fire()\" implements Guns.Gun, whose callers may leave out \"times\"; give it a default value."));
	CHECK(has_error("extends Node\n\ninterface Gun:\n\tfunc fire(times: int = 3)\n", "An interface method gives no default value; write `= ...`"));
}

TEST_CASE("implements: interface properties, by a pub member of the same type or an engine property (spec §3.9)") {
	FakeProject p = project();
	p.add_script("res://placed.pet", "class_name Placed\n\npub interface Spot:\n\tvar health: int\n\tvar position: Vector3\n\npub interface Rooted:\n\t@readonly\n\tvar root: Window?\n\npub interface Rerooted:\n\tvar root: Window?\n", "Placed");
	const auto spot = [&](const std::string &p_header, const std::string &p_members) {
		return messages(compile_in(p_header + " implements Placed.Spot\n" + p_members + "\n", p));
	};
	CHECK(spot("extends Node3D", "pub var health: int = 1").empty());
	CHECK(contains(spot("extends Node3D", ""), "The class does not implement the property \"health\" of Placed.Spot."));
	CHECK(contains(spot("extends Node3D", "var health: int = 1"), "\"health\" implements Placed.Spot and must be pub"));
	CHECK(contains(spot("extends Node3D", "pub var health: float = 1.0"), "\"health\" has type float, but Placed.Spot requires int."));
	CHECK(contains(spot("extends Node", "pub var health: int = 1"), "The class does not implement the property \"position\" of Placed.Spot."));
	CHECK(messages(compile_in("extends SceneTree implements Placed.Rooted\n", p)).empty());
	CHECK(contains(messages(compile_in("extends SceneTree implements Placed.Rerooted\n", p)), "The engine property \"root\" is read-only, so it satisfies only a @readonly property of Placed.Rerooted."));

	const auto body = [&](const std::string &p_body) {
		return messages(compile_in("extends Node\n\nfunc f(s: Placed.Spot, r: Placed.Rooted):\n\t" + p_body + "\n", p));
	};
	CHECK(body("s.health += 1\n\tvar at: Vector3 = s.position\n\tvar w: Window? = r.root").empty());
	CHECK(contains(body("r.root = None"), "The property \"root\" of Placed.Rooted is @readonly."));
	CHECK(contains(body("var h: String = s.health"), "Cannot assign a value of type int as String"));
	CHECK(contains(messages(compile_in("extends Node\n@readonly\nvar x: int = 1\n", p)), "@readonly is only for interface properties."));
	CHECK(contains(messages(compile_in("pub interface Twice:\n\tfunc a()\n\tvar a: int\n", p)), "\"a\" is already declared in Twice."));
	CHECK(contains(messages(compile_in("pub interface Kind:\n\tfunc a():\n\t\tpass\n", p)), "Default methods of interfaces are not supported yet."));
}

TEST_CASE("implements: interface signals, by a pub signal with the same arguments, also inherited or of the engine (spec §3.9)") {
	FakeProject p = project();
	p.add_script("res://loud.pet", "class_name Loud\n\npub interface Mortal:\n\tsignal died\n\tsignal hurt(amount: int)\n\npub interface Timed:\n\tsignal timeout\n\npub interface Ready:\n\tsignal ready(x: int)\n\npub interface Fallen:\n\tsignal died(by: Node)\n", "Loud");
	p.add_script("res://unit.pet", "class_name Unit\nextends Node\n\npub signal died\n", "Unit");
	const auto mortal = [&](const std::string &p_header, const std::string &p_members) {
		return messages(compile_in(p_header + " implements Loud.Mortal\n" + p_members + "\n", p));
	};
	CHECK(mortal("extends Node", "pub signal died\npub signal hurt(amount: int)").empty());
	CHECK(mortal("extends Unit", "pub signal hurt(amount: int)").empty());
	CHECK(contains(mortal("extends Node", "pub signal died"), "The class does not implement the signal \"hurt\" of Loud.Mortal."));
	CHECK(contains(mortal("extends Node", "signal died\npub signal hurt(amount: int)"), "\"died\" implements Loud.Mortal and must be pub"));
	CHECK(contains(mortal("extends Node", "pub signal died\npub signal hurt(amount: float)"), "but Loud.Mortal requires Signal(int)"));
	CHECK(messages(compile_in("extends Timer implements Loud.Timed\n", p)).empty());
	CHECK(contains(messages(compile_in("extends Node implements Loud.Ready\n", p)), "The engine signal \"ready\" is Signal(), but Loud.Ready requires Signal(int)."));
	// The engine keeps one signal of a name on an object.
	CHECK(contains(messages(compile_in("extends Node implements Loud.Mortal, Loud.Fallen\npub signal died\npub signal hurt(amount: int)\n", p)), "but Loud.Fallen requires Signal(Node)"));

	const auto body = [&](const std::string &p_body) {
		return messages(compile_in("extends Node\n\nasync func f(m: Loud.Mortal) -> void:\n\t" + p_body + "\n", p));
	};
	CHECK(body("m.died.connect(func(): pass)\n\tm.hurt.emit(3)\n\tawait m.died\n\tvar amount: int = await m.hurt").empty());
	CHECK(contains(body("m.hurt.emit(\"x\")"), "Cannot pass a value of type String as int"));
}

TEST_CASE("an interface extends others: their members, one signature each, and their values (spec §3.9, §3.13)") {
	FakeProject p = project();
	p.add_script("res://kinds.pet", "class_name Kinds\n\npub interface Named:\n\tfunc label() -> Node\n\tvar tag: int\n\npub interface Shown extends Named:\n\tfunc label() -> Node2D\n\tfunc show_up()\n\tsignal shown\n", "Kinds");
	p.add_script("res://shown_node.pet", "class_name ShownNode\nextends Node2D implements Kinds.Shown\n\npub var tag: int = 0\npub signal shown\n\npub func label() -> Node2D:\n\treturn self\n\npub func show_up():\n\tpass\n", "ShownNode");
	CHECK(messages(compile_in("extends Node\n\nfunc f(s: Kinds.Shown, n: ShownNode) -> void:\n\tvar named: Kinds.Named = s\n\tnamed = n\n\tvar l: Node2D = s.label()\n\tvar t: int = s.tag\n\ts.shown.connect(func(): pass)\n\tif named is Kinds.Shown:\n\t\tnamed.label()\n", p)).empty());
	CHECK(contains(messages(compile_in("extends Node\n\nfunc f(s: Kinds.Named) -> void:\n\tvar shown: Kinds.Shown = s\n", p)), "Cannot assign a value of type Kinds.Named as Kinds.Shown"));
	// The class implements what Shown inherits too, with Shown's narrower label().
	CHECK(contains(messages(compile_in("extends Node2D implements Kinds.Shown\npub signal shown\n\npub func label() -> Node2D:\n\treturn self\n\npub func show_up():\n\tpass\n", p)), "The class does not implement the property \"tag\" of Kinds.Named."));
	CHECK(contains(messages(compile_in("extends Node2D implements Kinds.Shown\npub var tag: int = 0\npub signal shown\n\npub func label() -> Node:\n\treturn self\n\npub func show_up():\n\tpass\n", p)), "does not have the signature that Kinds.Shown declares, func() -> Node2D."));
	CHECK(messages(compile_in("extends Node2D implements Kinds.Named, Kinds.Shown\npub var tag: int = 0\npub signal shown\n\npub func label() -> Node2D:\n\treturn self\n\npub func show_up():\n\tpass\n", p)).empty());

	const auto declared = [&](const std::string &p_interfaces) { return messages(compile_in(p_interfaces, p)); };
	CHECK(contains(declared("pub interface Ping extends Pong:\n\tpass\n\npub interface Pong extends Ping:\n\tpass\n"), "Ping extends itself."));
	CHECK(contains(declared("pub interface Bad extends Kinds.Named:\n\tfunc label() -> int\n"), "\"label\" does not fit \"label\" of Kinds.Named."));
	CHECK(contains(declared("pub interface Loose extends Kinds.Named:\n\t@readonly\n\tvar tag: int\n"), "\"tag\" does not fit \"tag\" of Kinds.Named."));
	CHECK(contains(declared("pub interface P:\n\tfunc f(a: int)\n\npub interface Q:\n\tfunc f(a: String)\n\npub interface R extends P, Q:\n\tpass\n"), "declare \"f\" differently; redeclare it in R."));
	CHECK(declared("pub interface P:\n\tfunc f() -> Node\n\npub interface Q:\n\tfunc f() -> Node\n\npub interface R extends P, Q, Kinds.Shown, Kinds.Named:\n\tpass\n").empty());
	CHECK(contains(declared("pub interface S extends Node:\n\tpass\n"), "Node is not an interface."));
	// A pub interface shows its parents' members wherever it is seen (spec §4.2).
	CHECK(declared("interface Base:\n\tfunc f()\n\ninterface Api extends Base:\n\tpass\n").empty());
	CHECK(declared("interface Base:\n\tfunc f()\n\npub interface Api extends Base:\n\tpass\n") == "4:27: res://test.pet.Base is not pub, but the pub Api extends it.\n");
	CHECK(contains(declared("class Hidden:\n\tpub interface Base:\n\t\tfunc f()\n\npub interface Api extends Hidden.Base:\n\tpass\n"), "res://test.pet.Hidden.Base is not pub, but the pub Api extends it."));
}

TEST_CASE("two classes that implement an interface are one only where it is expected (spec §5.5)") {
	FakeProject p = project();
	p.add_script("res://turret.pet", "class_name Turret\nextends Node implements Combat.Damageable\n\npub func damage(amount: float):\n\tpass\n", "Turret");
	const auto in = [&](const std::string &p_body) { return messages(compile_in("extends Node\n\nfunc f(e: Enemy, t: Turret, c: bool) -> void:\n\t" + p_body + "\n", p)); };
	CHECK(in("var d: Combat.Damageable = e if c else t\n\td = t if c else e").empty());
	CHECK(contains(in("var x := e if c else t\n\tvar d: Combat.Damageable = x"), "Cannot assign a value of type Node as Combat.Damageable"));
	CHECK(contains(in("var d: Combat.Damageable = Half.new() if c else t"), "Half implements Combat.Damageable with errors"));
}

TEST_CASE("values of an interface type") {
	CHECK(errors("var d: Combat.Damageable = e\n\td.damage(5)").empty());
	CHECK(contains(errors("var d: Combat.Damageable = w"), "Cannot assign a value of type Weapon as Combat.Damageable"));
	CHECK(errors("if n is Combat.Damageable:\n\t\tn.damage(5)").empty());
	CHECK(contains(errors("if n is Combat.Damageable:\n\t\tn.damage(\"x\")"), "Cannot pass a value of type String as float"));
	CHECK(errors("var d := n as Combat.Damageable\n\tif d != None:\n\t\td.damage(1)").empty());
	CHECK(errors("var as_enemy := n as Enemy").empty());
	CHECK(contains(errors("var as_weapon := n as Weapon"), "Node and Weapon are unrelated classes"));
}

TEST_CASE("self is a value of this class, except in the PREDELETE branch (spec §6.6)") {
	const std::string head = "extends Node implements Combat.Damageable\nclass_name Turret\n\nvar hp := 1\n\npub func damage(amount: float):\n\tpass\n\n";
	const compiler::CompileResult result = compile_in(head + "func f(n: Node, hp: String) -> void:\n\tvar me: Turret = self\n\tvar d: Combat.Damageable = self\n\tn.add_child(self)\n\tself.hp = 2\n\tvar h: int = self.hp\n", project());
	REQUIRE_MESSAGE(result.ok(), messages(result));
	find_instruction(function_named(result.module, "f"), bytecode::Op::GET_SELF);

	const auto check = [&](const std::string &p_functions) { return messages(compile_in(head + p_functions, project())); };
	CHECK(contains(check("static func s() -> void:\n\tvar me := self\n"), "\"self\" belongs to an instance"));
	CHECK(contains(check("func f() -> void:\n\tvar x = self.nope\n"), "Turret has no member \"nope\"."));
	const std::string predelete = check("func _notification(what: int) -> void:\n\tif what == Object.NOTIFICATION_PREDELETE:\n\t\tprint(self.hp)\n\t\tprint(self)\n\tmatch what:\n\t\tObject.NOTIFICATION_PREDELETE:\n\t\t\tvar me: Turret = self\n\t\t_:\n\t\t\tprint(self)\n");
	CHECK(predelete == "12:9: self cannot be used as a value in the PREDELETE branch: the object is being freed, so nothing may keep it.\n15:21: self cannot be used as a value in the PREDELETE branch: the object is being freed, so nothing may keep it.\n");
	CHECK(contains(check("func _notification(what: int) -> void:\n\tif what == Object.NOTIFICATION_PREDELETE:\n\t\tprint(self == get_parent())\n"), "self cannot be used as a value in the PREDELETE branch"));
	CHECK(contains(check("func _notification(what: int) -> void:\n\tif what == Object.NOTIFICATION_PREDELETE:\n\t\tawait ready\n"), "await is not allowed in the PREDELETE branch."));
}
