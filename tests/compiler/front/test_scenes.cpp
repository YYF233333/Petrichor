#include "doctest.h"
#include "front/lean_library.h"

#include <algorithm>
#include <set>
#include <string>
#include <vector>

using namespace petrichor::tests;
namespace front = petrichor::compiler::front;

namespace {

std::vector<std::string> faults(const front::CheckAnswer &p_answer) {
	std::vector<std::string> errors;
	for (const auto &scene : *p_answer.scenes) {
		for (const auto &error : scene.errors) {
			errors.push_back(error.code + " " + error.text.substr(0, error.text.find(": ")));
		}
	}
	return errors;
}

} // namespace

TEST_CASE("a unique name is claimed once in its owner, even across an editable instance") {
	if (!lean_front()) {
		return;
	}
	FileBytes files{
		{ "project.godot", "[application]\nrun/main_scene=\"res://main.tscn\"\n[autoload]\nHUD=\"*res://hud.tscn\"\n" },
		{ "hud.tscn", "[gd_scene format=3]\n[node name=\"Head\" type=\"Label\"]\n" },
		{ "inner.tscn", R"([gd_scene format=3]
[node name="I" type="Node2D"]
[node name="X" type="Label" parent="."]
[node name="In" type="Node" parent="."]
[node name="X" type="Timer" parent="In"]
unique_name_in_owner = true
)" },
		{ "main.tscn", R"([gd_scene format=3]
[ext_resource type="Script" path="res://a.pet" id="1"]
[ext_resource type="PackedScene" path="res://inner.tscn" id="2"]
[node name="M" type="Node"]
[node name="I" parent="." instance=ExtResource("2")]
script = ExtResource("1")
[node name="X" parent="I" index="0"]
unique_name_in_owner = true
[node name="B" type="Button" parent="I/In"]
unique_name_in_owner = true
[node name="B" type="Label" parent="." index="0"]
unique_name_in_owner = true
[node name="Late" parent="." instance_placeholder="res://inner.tscn"]
[node name="Old" type="Position2D" parent="."]
[editable path="I"]
)" },
	};
	for (const bool right : { true, false }) {
		CAPTURE(right);
		files["a.pet"] = std::string("extends Node2D\nfunc probe() -> void:\n") +
				(right ? "\tvar x: Timer = %X\n\tvar b: Button = %B\n\tvar old: Marker2D = get_node(\"../Old\")\n\tvar late: InstancePlaceholder = get_node(\"../Late\")\n\tvar one: Label = get_node(\"/root/HUD\")\n" : "\tvar x: Label = %X\n\tvar b: Label = %B\n\tvar old: Label = get_node(\"../Old\")\n\tvar late: Label = get_node(\"../Late\")\n\tvar one: Timer = get_node(\"/root/HUD\")\n") +
				"\tprint(x,b,old,late,one)\n\tprint(get_node(\"X/%B\"))\n\tprint(get_node(\"../Late/X\"))\n";
		const auto answer = check_project(files);
		CHECK(faults(*answer).empty());
		REQUIRE(answer->scripts.size() == 1);
		std::vector<std::string> errors;
		for (const auto &report : answer->scripts[0].reports) {
			if (report.severity == front::wire::Severity::Error) {
				errors.push_back(report.code + " " + report.excerpt);
			}
		}
		if (right) {
			CHECK(errors == std::vector<std::string>{ "no_node \"X/%B\"" });
		} else {
			CHECK(errors == std::vector<std::string>{ "not_testable %X", "not_testable %B", "not_testable \"../Old\"", "not_testable \"../Late\"", "mismatch get_node(\"/root/HUD\")", "no_node \"X/%B\"" });
		}
	}
}

TEST_CASE("an override belongs to the derived scene, and a broken file does not hide a missing node") {
	if (!lean_front()) {
		return;
	}
	const std::string base = R"([gd_scene format=3]
[ext_resource type="Script" path="res://a.pet" id="1"]
[node name="Base" type="Node2D"]
script = ExtResource("1")
speed = 1
[node name="First" type="Label" parent="."]
)";
	const auto answer = check_project({
			{ "a.pet", "extends Node2D\n@export pub var speed: int = 0\nfunc f() -> void:\n\tprint($First.text)\n\tprint($Gone)\n" },
			{ "base.tscn", base },
			{ "broken.tscn", base + "[node name=\"Second\" type= parent=\".\"]\n" },
			{ "derived.tscn", R"([gd_scene format=3]
[ext_resource type="PackedScene" path="base.tscn" id="1"]
[node name="Derived" instance=ExtResource("1")]
speed = "oops"
[node name="Second" type="Timer" parent="." index="0"]
)" },
	});
	CHECK(faults(*answer) == std::vector<std::string>{ "broken_file res://broken.tscn:7:27", "mismatch res://derived.tscn:4:1" });
	REQUIRE(answer->scripts.size() == 1);
	const auto &reports = answer->scripts.front().reports;
	REQUIRE(reports.size() == 1);
	CHECK(reports.front().code == "no_node");
	CHECK(reports.front().excerpt == "$Gone");
	CHECK(reports.front().text.find("res://base.tscn:") != std::string::npos);
	CHECK(reports.front().text.find("res://derived.tscn:") != std::string::npos);
	CHECK(reports.front().text.find("res://broken.tscn:") == std::string::npos);
}

TEST_CASE("the script on an instanced button determines its stored values, connections and animation targets") {
	if (!lean_front()) {
		return;
	}
	const auto answer = check_project({
			{ "main.pet", "extends Node2D\n@reflect func receive(count: int) -> void:\n\tprint(count)\n" },
			{ "button.pet", "extends Control\n@export pub var score: int = 1\n@export pub var skin: StyleBox?\n@export pub var ramp: Texture2D?\n" },
			{ "menu.tscn", R"([gd_scene format=3]
[ext_resource type="Script" path="res://button.pet" id="1"]
[sub_resource type="Gradient" id="G"]
[node name="Menu" type="Control"]
[node name="Play" type="Button" parent="."]
script = ExtResource("1")
score = 2
skin = SubResource("G")
ramp = Object(Gradient,"offsets":PackedFloat32Array(0, 1),"script":null)
)" },
			{ "main.tscn", R"([gd_scene format=3]
[ext_resource type="Script" path="res://main.pet" id="1"]
[ext_resource type="PackedScene" path="res://menu.tscn" id="2"]
[sub_resource type="Animation" id="Fade"]
tracks/0/type = "value"
tracks/0/path = NodePath("Menu/Play:gone")
[sub_resource type="AnimationLibrary" id="L"]
_data = {&"fade": SubResource("Fade")}
[node name="Main" type="Node2D"]
script = ExtResource("1")
[node name="Menu" parent="." instance=ExtResource("2")]
[node name="Play" parent="Menu" index="0"]
score = "bad"
[node name="Anim" type="AnimationPlayer" parent="."]
libraries/ = SubResource("L")
[connection signal="pressed" from="Menu/Play" to="." method="receive" binds= ["bad"]]
[editable path="Menu"]
)" },
	});
	for (const auto &script : answer->scripts) {
		CHECK(script.reports.empty());
	}
	const std::vector<std::string> expected{ "no_member res://main.tscn:6:1", "mismatch res://main.tscn:13:1", "override res://main.tscn:16:62", "mismatch res://menu.tscn:8:1", "mismatch res://menu.tscn:9:1" };
	const auto errors = faults(*answer);
	CHECK(std::is_permutation(errors.begin(), errors.end(), expected.begin(), expected.end()));
}

TEST_CASE("cycles of instanced and inherited scenes are reported") {
	if (!lean_front()) {
		return;
	}
	const auto answer = check_project({
			{ "a.tscn", "[gd_scene format=3]\n[ext_resource type=\"PackedScene\" path=\"b.tscn\" id=\"1\"]\n[node name=\"A\" type=\"Node\"]\n[node name=\"B\" parent=\".\" instance=ExtResource(\"1\")]\n" },
			{ "b.tscn", "[gd_scene format=3]\n[ext_resource type=\"PackedScene\" path=\"a.tscn\" id=\"1\"]\n[node name=\"B\" type=\"Node\"]\n[node name=\"A\" parent=\".\" instance=ExtResource(\"1\")]\n" },
			{ "c.tscn", "[gd_scene format=3]\n[ext_resource type=\"PackedScene\" path=\"c.tscn\" id=\"1\"]\n[node name=\"C\" instance=ExtResource(\"1\")]\n" },
	});
	const auto errors = faults(*answer);
	REQUIRE(errors.size() == 2);
	CHECK((errors[0] == "cycle res://a.tscn:4:13" || errors[0] == "cycle res://b.tscn:4:13"));
	CHECK(errors[1] == "cycle res://c.tscn:3:13");
}

TEST_CASE("a script autoload must work as a child of the window with no arguments, owner or stored fields") {
	if (!lean_front()) {
		return;
	}
	const auto answer = check_project({
			{ "project.godot", R"([autoload]
AbstractOne="*res://abstract.pet"
GenericOne="*res://generic.pet"
Good="*res://good.pet"
NoNode="*res://data.pet"
Args="*res://init.pet"
Fields="*res://fields.pet"
Child="*res://child.pet"
Win="*res://window.pet"
)" },
			{ "abstract.pet", "@abstract\nextends Node\n" },
			{ "generic.pet", "class_name Generic[T]\nextends Node\n" },
			{ "good.pet", "extends Generic[int]\n" },
			{ "data.pet", "extends Resource\n" },
			{ "init.pet", "extends Node\nfunc _init(arg: int) -> void:\n\tprint(arg)\n" },
			{ "fields.pet", "extends Node\n@export pub var target: Node2D\n" },
			{ "child.pet", "@parent(Node2D)\n@owner(Node)\nextends Node\n" },
			{ "window.pet", "@parent(Window)\nextends Node\n" },
	});
	REQUIRE(answer->scenes->size() == 1);
	const auto &settings = answer->scenes->front();
	CHECK(settings.path == "res://project.godot");
	const std::multiset<std::string> expected{ "mount AbstractOne", "mount GenericOne", "mount NoNode", "mount Args", "missing_fields Fields", "not_below Child", "mount Child" };
	std::multiset<std::string> found;
	for (const auto &error : settings.errors) {
		const auto quote = error.text.find('"');
		REQUIRE(quote != std::string::npos);
		found.insert(error.code + " " + error.text.substr(quote + 1, error.text.find('"', quote + 1) - quote - 1));
	}
	CHECK(found == expected);
}

TEST_CASE("a root can find a unique name in the enclosing scene unless opened on its own") {
	if (!lean_front()) {
		return;
	}
	const std::string game = R"([gd_scene format=3]
[ext_resource type="PackedScene" path="res://pad.tscn" id="1"]
[node name="Game" type="Node"]
[node name="Pad" parent="." instance=ExtResource("1")]
[node name="Icon" type="Label" parent="."]
unique_name_in_owner = true
)";
	FileBytes files{
		{ "pad.pet", "extends Node2D\nfunc icon() -> Control:\n\treturn %Icon\n" },
		{ "pad.tscn", "[gd_scene format=3]\n[ext_resource type=\"Script\" path=\"res://pad.pet\" id=\"1\"]\n[node name=\"Pad\" type=\"Node2D\"]\nscript = ExtResource(\"1\")\n" },
		{ "game.tscn", game },
	};
	for (const std::string missing : { "", "other", "pad" }) {
		CAPTURE(missing);
		files["project.godot"] = std::string("[application]\nrun/main_scene=\"res://") + (missing == "pad" ? "pad" : "game") + ".tscn\"\n";
		auto &other = files["other.tscn"];
		other = game;
		other.replace(other.find("Label"), 5, "Button");
		if (missing == "other") {
			other.replace(other.find("true"), 4, "false");
		}
		const auto answer = check_project(files);
		REQUIRE(answer->scripts.size() == 1);
		const auto &reports = answer->scripts.front().reports;
		if (missing.empty()) {
			CHECK(reports.empty());
		} else {
			REQUIRE(reports.size() == 1);
			CHECK(reports.front().code == "no_node");
			CHECK(reports.front().text.find("res://" + missing + ".tscn:") != std::string::npos);
		}
	}
}

TEST_CASE("stored node paths use scene escapes and reject script literal syntax") {
	if (!lean_front()) {
		return;
	}
	for (const std::string value : { "NodePath(\"T\\u0069tle\")", "^\"Title\"" }) {
		CAPTURE(value);
		const auto answer = check_project({
				{ "a.pet", "extends Node\n@export pub var target: Label\n" },
				{ "sample.tscn", "[gd_scene format=3]\n[ext_resource type=\"Script\" path=\"res://a.pet\" id=\"1\"]\n[node name=\"M\" type=\"Node\" node_paths=PackedStringArray(\"target\")]\nscript = ExtResource(\"1\")\ntarget = " + value + "\n[node name=\"Title\" type=\"Label\" parent=\".\"]\n" },
		});
		const auto errors = faults(*answer);
		if (value.front() == '^') {
			CHECK(std::find(errors.begin(), errors.end(), "broken_file res://sample.tscn:5:10") != errors.end());
		} else {
			CHECK(errors.empty());
		}
	}
}
