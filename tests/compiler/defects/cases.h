#pragma once

// The inputs of the acceptance cases for the nine defects of the old compiler
// that BACKLOG's Language and Editor sections record, as reproduced on dev
// 3deace9b: the scripts verbatim and the project facts around them. They are
// plain text, so that each batch of the rewrite can give them to its own
// layer; test_language_defects.cpp and test_editor_defects.cpp give them to
// the facade.

namespace petrichor::tests::defects::cases {

// The path of each case of one script, compiled in a project that has
// nothing else unless the case says so.
inline constexpr char PATH[] = "res://test.pet";

// Constants of two files that read each other's, with no cycle among the
// constants themselves; class_name A and B.
namespace m1 {
inline constexpr char A_PATH[] = "res://a.pet";
inline constexpr char A[] = "class_name A\nextends Node\n\npub const X = B.Y\npub const Z = 1\n";
inline constexpr char B_PATH[] = "res://b.pet";
inline constexpr char B[] = "class_name B\nextends Node\n\npub const Y = A.Z\n";
// The same through a member typed by its initializer, at the same paths.
inline constexpr char MEMBER_A[] = "class_name A\nextends Node\n\npub var m := B.K\npub const Z := 1\n";
inline constexpr char MEMBER_B[] = "class_name B\nextends Node\n\npub const K := A.Z\n";
} // namespace m1

// Two scripts that reach one node of an instanced scene. HUD_SCENE's root, a
// Control, has HUD; its node Other, a Node, has OTHER; its node Bar instances
// BAR_SCENE, whose root is a Control and whose node Fill is a FILL_BEFORE,
// then a FILL_AFTER.
namespace m2 {
inline constexpr char HUD_SCENE[] = "res://hud.tscn";
inline constexpr char BAR_SCENE[] = "res://bar.tscn";
inline constexpr char HUD_PATH[] = "res://hud.pet";
inline constexpr char HUD[] = "extends Control\n\nfunc f():\n\t$Bar/Fill.text = \"a\"\n";
inline constexpr char OTHER_PATH[] = "res://other.pet";
inline constexpr char OTHER[] = "extends Node\n\nfunc g():\n\t$\"../Bar/Fill\".text = \"b\"\n";
inline constexpr char FILL_BEFORE[] = "Label";
inline constexpr char FILL_AFTER[] = "TextureRect";
} // namespace m2

// A constant that preloads a missing script, first read in the default of a
// struct's field.
namespace m3 {
inline constexpr char EMPTY_DICTIONARY[] = "extends Node\nconst Alias = preload(\"res://missing.pet\")\nstruct S:\n\tvar x := Alias.Hit.try_from({})\n";
inline constexpr char TYPED_ARGUMENT[] = "extends Node\nconst Alias = preload(\"res://missing.pet\")\nstruct S:\n\tvar x := Alias.Hit.try_from(1)\n";
} // namespace m3

// Narrowing (4a, 4b), and the order in which an async setter of a
// must-assign member reaches an await (4i, 4j).
namespace m4 {
inline constexpr char A[] = "extends Node\n\nfunc f(x: int?) -> int:\n\tif x == None:\n\t\tx = 0\n\treturn x\n";
inline constexpr char B[] = "extends Node\n\nfunc g(a: int?, b: bool) -> int:\n\tif a == None:\n\t\treturn 0\n\tif b:\n\t\ta = 1\n\telse:\n\t\treturn a\n\treturn a\n";
// B with the first branch only reading `a`.
inline constexpr char B_READ[] = "extends Node\n\nfunc g(a: int?, b: bool) -> int:\n\tif a == None:\n\t\treturn 0\n\tif b:\n\t\tprint(a)\n\telse:\n\t\treturn a\n\treturn a\n";
inline constexpr char I[] = "extends Node2D\n@export var relic: Node : set = set_relic\nsignal moved(to: Vector2)\n\nasync func set_relic(new_relic: Node) -> void:\n\tholder().position = await moved\n\trelic = new_relic\n\nfunc holder() -> Node2D:\n\treturn self\n";
// I with the await as its own statement first, which runs in the same order.
inline constexpr char I_AWAIT_FIRST[] = "extends Node2D\n@export var relic: Node : set = set_relic\nsignal moved(to: Vector2)\n\nasync func set_relic(new_relic: Node) -> void:\n\tvar p: Vector2 = await moved\n\tholder().position = p\n\trelic = new_relic\n\nfunc holder() -> Node2D:\n\treturn self\n";
inline constexpr char J[] = "extends Node\n@export var relic: Node : set = set_relic\nsignal picked(n: Node)\n\nasync func set_relic(new_relic: Node) -> void:\n\trelic = (await picked) if self.ready_now() else new_relic\n\nfunc ready_now() -> bool:\n\treturn true\n";
// J with no call of its own in the condition.
inline constexpr char J_NO_SELF_CALL[] = "extends Node\n@export var relic: Node : set = set_relic\nsignal picked(n: Node)\n\nasync func set_relic(new_relic: Node) -> void:\n\trelic = (await picked) if randi() > 0 else new_relic\n";
} // namespace m4

// A GDScript class written in a container type by its autoload's name and by
// its class_name: the project has GD_PATH, whose class is GD_CLASS and
// extends Node, and the autoload GD_AUTOLOAD of it.
namespace m5 {
inline constexpr char GD_PATH[] = "res://export_manager.gd";
inline constexpr char GD_SOURCE[] = "extends Node\nclass_name ExportManager\n";
inline constexpr char GD_CLASS[] = "ExportManager";
inline constexpr char GD_AUTOLOAD[] = "Export";
inline constexpr char ARRAY_OF_AUTOLOAD[] = "extends Node\n\nfunc f(a: Array[Export]) -> Array[ExportManager]:\n\treturn a\n";
inline constexpr char ARRAY_OF_CLASS[] = "extends Node\n\nfunc h(a: Array[ExportManager]) -> Array[Export]:\n\treturn a\n";
} // namespace m5

// A local typed past an error on a T? receiver; completion after `p.` at the
// end of the *_COMPLETING texts.
namespace m6 {
inline constexpr char OPTIONAL[] = "extends Node\n\nfunc f(n: Node2D?) -> void:\n\tvar p := n.position\n\tprint(p)\n";
inline constexpr char OPTIONAL_COMPLETING[] = "extends Node\n\nfunc f(n: Node2D?) -> void:\n\tvar p := n.position\n\tp.\n";
inline constexpr char PLAIN_COMPLETING[] = "extends Node\n\nfunc f(n: Node2D) -> void:\n\tvar p := n.position\n\tp.\n";
} // namespace m6

} // namespace petrichor::tests::defects::cases
