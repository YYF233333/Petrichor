#include "compiler/engine/host_facts.h"
#include "doctest.h"
#include "front/project_files.h"

#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <set>
#include <sstream>

using namespace petrichor::tests;
using petrichor::compiler::snapshot::InputRequest;
using V = wire::ConstVal;

namespace {

class NoItems final : public petrichor::compiler::front::Items {
public:
	const wire::Bytes *find(const wire::Item &) const override { return nullptr; }
};

std::string class_name(const wire::ClassRef &p_class, ProjectFiles &p_project) {
	if (const auto *script = p_class.if_is<wire::ClassRef::Script>()) {
		return std::string(p_project.tables().paths.text(p_project.tables().paths.at(script->decl.file)));
	}
	return std::string(p_project.tables().names.text(p_project.tables().names.at(p_class.if_is<wire::ClassRef::Engine>()->name)));
}

std::string quoted(const std::string &p_text) {
	std::string text = "\"";
	for (const char next : p_text) {
		text += next == '"' || next == '\\' ? std::string("\\") + next : std::string(1, next);
	}
	return text + "\"";
}

std::string type_name(wire::Builtin p_type) {
	for (const char *name : { "Vector2", "Vector2i", "Rect2", "Rect2i", "Vector3", "Vector3i", "Vector4", "Vector4i", "Transform2D", "Plane", "Quaternion", "AABB", "Basis", "Transform3D", "Projection", "Color", "RID", "Signal", "Callable", "PackedByteArray", "PackedInt32Array", "PackedInt64Array", "PackedFloat32Array", "PackedFloat64Array", "PackedStringArray", "PackedVector2Array", "PackedVector3Array", "PackedVector4Array", "PackedColorArray" }) {
		if (petrichor::compiler::engine::value_type(name) == p_type) {
			return name;
		}
	}
	return "another type";
}

// As engine_scenes.gd shows a value.
std::string shown(const V &p_value, const wire::Saved &p_saved) {
	const auto list = [&](const auto &p_values, const auto &p_show) {
		std::string text;
		for (const auto &value : p_values) {
			text += (text.empty() ? "" : ", ") + p_show(value);
		}
		return text;
	};
	if (p_value.if_is<V::Later>()) {
		return "later";
	}
	if (p_value.if_is<V::None>()) {
		return "null";
	}
	if (const V::Bool *value = p_value.if_is<V::Bool>()) {
		return value->b ? "true" : "false";
	}
	if (const V::Int *value = p_value.if_is<V::Int>()) {
		return std::to_string(value->n);
	}
	if (const V::Float *value = p_value.if_is<V::Float>()) {
		double number = 0;
		std::memcpy(&number, &value->bits, sizeof(number));
		char text[400];
		std::snprintf(text, sizeof(text), "%.4f", number);
		return text;
	}
	if (const V::String *value = p_value.if_is<V::String>()) {
		return quoted(value->s);
	}
	if (const V::StringName *value = p_value.if_is<V::StringName>()) {
		return "&" + quoted(value->s);
	}
	if (const V::NodePath *value = p_value.if_is<V::NodePath>()) {
		return "NodePath(" + quoted(value->s) + ")";
	}
	if (const V::Value *value = p_value.if_is<V::Value>()) {
		return type_name(value->t);
	}
	if (p_value.if_is<V::Resource>()) {
		return "object";
	}
	if (const V::Object *value = p_value.if_is<V::Object>()) {
		return value->i < p_saved.objects.size() && p_saved.objects[value->i].path ? "node" : "object";
	}
	if (const V::Array *value = p_value.if_is<V::Array>()) {
		return "[" + list(value->vs, [&](const V &p_one) { return shown(p_one, p_saved); }) + "]";
	}
	if (const V::Dict *value = p_value.if_is<V::Dict>()) {
		return "{" + list(value->kvs, [&](const auto &p_one) { return shown(p_one.first, p_saved) + ": " + shown(p_one.second, p_saved); }) + "}";
	}
	return "another";
}

bool marked(const wire::SavedObject &p_object) {
	return std::any_of(p_object.given.begin(), p_object.given.end(), [](const wire::SavedValue &p_given) { return p_given.name == "unique_name_in_owner" && p_given.value == V{ V::Bool{ true } }; });
}

std::string name_of(const wire::SavedObject &p_object) {
	return p_object.path->substr(p_object.path->rfind('/') + 1);
}

// A scene as it opens, as engine_scenes.gd writes it.
std::string dump(const wire::Saved &p_saved, ProjectFiles &p_project) {
	std::ostringstream text;
	const auto path = [&](std::optional<uint32_t> p_object) { return p_object ? *p_saved.objects[*p_object].path : std::string("-"); };
	std::vector<std::string> stored;
	for (const wire::SavedObject &object : p_saved.objects) {
		for (const wire::SavedValue &given : object.given) {
			if (object.path && given.own) {
				stored.push_back("stored " + *object.path + " " + given.name + " " + shown(given.value, p_saved) + "\n");
			}
		}
	}
	std::sort(stored.begin(), stored.end());
	for (const std::string &line : stored) {
		text << line;
	}
	for (const wire::SavedObject &object : p_saved.objects) {
		if (object.path) {
			// Of two that claim one name, or have, `Saved` does not say who got it.
			const auto claims = [](const wire::SavedObject &p_other) { return std::any_of(p_other.given.begin(), p_other.given.end(), [](const wire::SavedValue &p_given) { return p_given.name == "unique_name_in_owner"; }); };
			const bool alone = std::none_of(p_saved.objects.begin(), p_saved.objects.end(), [&](const wire::SavedObject &p_other) { return &p_other != &object && p_other.path && object.owner && p_other.owner == object.owner && name_of(p_other) == name_of(object) && claims(p_other); });
			const char *unique = !marked(object) ? "" : (alone ? " unique" : " unique?");
			text << "node " << *object.path << ' ' << p_project.tables().names.text(p_project.tables().names.at(object.cls.native)) << ' ' << (object.cls.script ? class_name(*object.cls.script, p_project) : "-") << " owner " << path(object.owner) << unique << '\n';
		}
	}
	std::vector<std::string> connections;
	std::set<std::string> connected;
	for (const wire::SavedConnection &connection : p_saved.connections) {
		// The engine connects a signal to a method once, whatever the binds and flags are.
		std::ostringstream key;
		key << connection.source << ' ' << connection.signal << ' ' << connection.target.value_or(0) << ' ' << connection.method;
		if (connection.target && connected.insert(key.str()).second) {
			std::ostringstream line;
			line << "connection " << path(connection.source) << ' ' << connection.signal << ' ' << path(connection.target) << ' ' << connection.method << ' ' << (connection.flags | 2) << ' ' << connection.unbinds << ' ' << shown(V{ V::Array{ std::nullopt, connection.binds } }, p_saved) << '\n';
			connections.push_back(line.str());
		}
	}
	std::sort(connections.begin(), connections.end());
	for (const std::string &line : connections) {
		text << line;
	}
	return text.str();
}

wire::Saved saved(const ProjectFiles &p_project, uint32_t p_file) {
	const auto answer = p_project.facts().parts().scenes->saved(p_file);
	CHECK(std::holds_alternative<std::optional<wire::Saved>>(answer));
	const std::optional<wire::Saved> *found = std::get_if<0>(&answer);
	CHECK((found && *found));
	return found && *found ? **found : wire::Saved();
}

struct Scene {
	explicit Scene(FileBytes p_files) :
			project(p_files, nullptr) {}

	uint32_t file(const std::string &p_path) { return project.tables().paths.intern("res://" + p_path).index(); }
	std::string opened(const std::string &p_path) { return dump(saved(project, file(p_path)), project); }
	// The hits, the scenes where the path leads nowhere, and `?` if there may be others.
	std::string nodes(const std::string &p_class, const std::string &p_path) {
		const auto answer = project.facts().parts().scenes->nodes(wire::ClassRef{ wire::ClassRef::Script{ { file(p_class), 0 } } }, p_path, NoItems());
		CHECK(std::holds_alternative<wire::Nodes>(answer));
		const wire::Nodes *found = std::get_if<0>(&answer);
		std::string text;
		for (const wire::NodeClass &hit : found ? found->hits : std::vector<wire::NodeClass>()) {
			text += std::string(project.tables().names.text(project.tables().names.at(hit.native))) + (hit.script ? "(" + class_name(*hit.script, project) + ")" : "") + " ";
		}
		for (const uint32_t missing : found ? found->missing : std::vector<uint32_t>()) {
			text += "not in " + std::string(project.tables().paths.text(project.tables().paths.at(missing))) + " ";
		}
		return text + (found && found->unknown ? "?" : "");
	}
	std::string text_at(const std::string &p_path, const wire::SavedSpot &p_spot, const std::string &p_text) {
		const auto place = project.facts().parts().scenes->place(file(p_path), p_spot);
		return place ? p_text.substr(place->span.begin, place->span.size()) : "none";
	}

	ProjectFiles project;
};

const std::string BASE = R"([gd_scene format=3]

[ext_resource type="Script" path="res://a.pet" id="1"]

[node name="Base" type="Node2D"]
script = ExtResource("1")
speed = 1
name_text = "x"

[node name="First" type="Node" parent="."]

[node name="Second" type="Sprite2D" parent="."]
unique_name_in_owner = true

[node name="Inner" type="Label" parent="Second"]
text = "a"

[connection signal="ready" from="First" to="." method="on_ready"]
)";

} // namespace

TEST_CASE("an inherited scene is its base with what it changes") {
	const std::string derived = R"([gd_scene format=3]

[ext_resource type="PackedScene" path="base.tscn" id="1_x"]
[ext_resource type="Script" path="res://b.pet" id="2"]

[node name="Derived" instance=ExtResource("1_x")]
speed = 2

[node name="Second" parent="." index="1"]
script = ExtResource("2")

[node name="Inner" parent="Second" index="0"]
text = "b"

[node name="Between" type="Timer" parent="." index="1"]

[connection signal="timeout" from="Between" to="Second" method="on_timeout" flags=3 unbinds=1 binds= [1, "x"]]
)";
	Scene scene({ { "a.pet", "extends Node2D\n" }, { "b.pet", "extends Sprite2D\n" }, { "base.tscn", BASE }, { "derived.tscn", derived } });
	CHECK(scene.opened("derived.tscn") == R"(stored . speed 2
stored Second/Inner text "b"
node . Node2D res://a.pet owner -
node First Node - owner .
node Between Timer - owner .
node Second Sprite2D res://b.pet owner . unique
node Second/Inner Label - owner .
connection Between timeout Second on_timeout 3 1 [1, "x"]
connection First ready . on_ready 2 0 []
)");
	const wire::Saved saved = ::saved(scene.project, scene.file("derived.tscn"));
	CHECK_FALSE(saved.partial_);
	CHECK(saved.role == wire::SavedRole::Alone);
	CHECK(::saved(scene.project, scene.file("base.tscn")).role == wire::SavedRole::Used);
	std::string flags;
	for (const wire::SavedObject &object : saved.objects) {
		flags += *object.path + (object.own ? " own" : "") + (object.placed ? " placed" : "");
		for (const wire::SavedValue &given : object.given) {
			flags += " " + given.name + (given.own ? "+" : "-");
		}
		flags += '\n';
	}
	CHECK(flags == ". speed+ name_text-\nFirst\nBetween own placed\nSecond own unique_name_in_owner-\nSecond/Inner text+\n");

	using S = wire::SavedSpot;
	CHECK(scene.text_at("derived.tscn", { S::Given{ 0, "speed" } }, derived) == "speed");
	CHECK(scene.text_at("derived.tscn", { S::Given{ 0, "name_text" } }, derived) == "none");
	CHECK(scene.text_at("derived.tscn", { S::Object{ 2 } }, derived) == "Between");
	CHECK(scene.text_at("derived.tscn", { S::Object{ 1 } }, derived) == "none");
	CHECK(scene.text_at("derived.tscn", { S::Signal{ 1 } }, derived) == "timeout");
	CHECK(scene.text_at("derived.tscn", { S::Method{ 1 } }, derived) == "on_timeout");
	CHECK(scene.text_at("derived.tscn", { S::Method{ 9 } }, derived) == "none");
}

TEST_CASE("paths lead to nodes as in the engine") {
	Scene scene({
			{ "project.godot", "[application]\n\nrun/main_scene=\"res://main.tscn\"\n\n[autoload]\n\nMusic=\"res://music.tscn\"\n" },
			{ "a.pet", "extends Node2D\n" },
			{ "music.tscn", "[gd_scene format=3]\n\n[node name=\"M\" type=\"AudioStreamPlayer\"]\n\n[node name=\"Low\" type=\"Timer\" parent=\".\"]\n" },
			{ "base.tscn", BASE },
			{ "main.tscn", R"([gd_scene format=3]

[ext_resource type="PackedScene" path="res://base.tscn" id="1"]

[node name="Main" type="Control"]

[node name="One" parent="." instance=ExtResource("1")]

[node name="Late" parent="." instance_placeholder="res://base.tscn"]
)" },
	});
	CHECK(scene.nodes("a.pet", "First") == "Node ");
	CHECK(scene.nodes("a.pet", "./Second/../First/.") == "Node ");
	CHECK(scene.nodes("a.pet", "%Second/Inner") == "Label ");
	CHECK(scene.nodes("a.pet", "Second/%Second") == "Sprite2D ");
	CHECK(scene.nodes("a.pet", "%First") == "not in res://main.tscn ?");
	CHECK(scene.nodes("a.pet", "") == "not in res://base.tscn not in res://main.tscn ");
	// What stands above base.tscn alone is not known.
	CHECK(scene.nodes("a.pet", "..") == "Control ?");
	CHECK(scene.nodes("a.pet", "../Nope") == "not in res://main.tscn ?");
	CHECK(scene.nodes("a.pet", "../Late") == "InstancePlaceholder ?");
	CHECK(scene.nodes("a.pet", "../Late/First") == "?");
	CHECK(scene.nodes("a.pet", "../..") == "Window ?");
	CHECK(scene.nodes("a.pet", "../../Music/Low") == "Timer ?");
	CHECK(scene.nodes("a.pet", "/root/Music") == "AudioStreamPlayer ");
	CHECK(scene.nodes("a.pet", "/root/Main/One/First") == "Node ");
	CHECK(scene.nodes("a.pet", "/root/Later") == "?");
}

TEST_CASE("a unique name that a scene lacks can be one of the scene around it") {
	const std::string paddle = "[gd_scene format=3]\n\n[ext_resource type=\"Script\" path=\"res://paddle.pet\" id=\"1\"]\n\n[node name=\"Paddle\" type=\"Node2D\"]\nscript = ExtResource(\"1\")\n\n[node name=\"Body\" type=\"Sprite2D\" parent=\".\"]\n";
	const auto around = [](const std::string &p_icon) {
		return "[gd_scene format=3]\n\n[ext_resource type=\"PackedScene\" path=\"res://paddle.tscn\" id=\"1\"]\n\n[node name=\"Game\" type=\"Node\"]\n\n[node name=\"Paddle\" parent=\".\" instance=ExtResource(\"1\")]\n\n[node name=\"Icon\" type=\"" + p_icon + "\" parent=\".\"]\nunique_name_in_owner = true\n";
	};
	const FileBytes files = {
		{ "paddle.pet", "extends Node2D\n" },
		{ "paddle.tscn", paddle },
		{ "game.tscn", around("TextureRect") },
		{ "other.tscn", around("Label") },
	};
	Scene scene(files);
	CHECK(scene.nodes("paddle.pet", "%Icon") == "TextureRect Label ?");
	// In paddle.tscn alone nobody knows, and the two around it lack it.
	CHECK(scene.nodes("paddle.pet", "%Lives") == "not in res://game.tscn not in res://other.tscn ?");
	CHECK(scene.nodes("paddle.pet", "Body/%Icon") == "not in res://game.tscn not in res://other.tscn not in res://paddle.tscn ");
	// Opened by itself it has no scene around it.
	FileBytes entry = files;
	entry["project.godot"] = "[application]\n\nrun/main_scene=\"res://paddle.tscn\"\n";
	CHECK(Scene(entry).nodes("paddle.pet", "%Icon") == "TextureRect Label not in res://paddle.tscn ");
}

TEST_CASE("a scene that cannot be read takes nothing from the others") {
	Scene scene({
			{ "a.pet", "extends Node2D\n" },
			{ "base.tscn", BASE },
			{ "broken.tscn", R"([gd_scene format=3]

[ext_resource type="Script" path="res://a.pet" id="1"]

[node name="Broken" type="Node2D"]
script = ExtResource("1")

[node name="First" type="Button" parent="."]

[node name="Second" type= parent="."]
)" },
	});
	CHECK(scene.nodes("a.pet", "First") == "Node Button ?");
	CHECK(scene.nodes("a.pet", "Second") == "Sprite2D ?");
	CHECK(scene.nodes("a.pet", "Nope") == "not in res://base.tscn ?");
	CHECK(::saved(scene.project, scene.file("broken.tscn")).partial_);
}

TEST_CASE("the first node that claims a unique name has it") {
	Scene scene({
			{ "a.pet", "extends Node2D\n" },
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

[node name="B" type="Label" parent="."]
unique_name_in_owner = true
)" },
	});
	// The Label stands first, and is marked last.
	CHECK(scene.nodes("a.pet", "%X") == "Timer ");
	CHECK(scene.nodes("a.pet", "%B") == "Button ");
}

TEST_CASE("a class that the engine has under another name, or not at all") {
	Scene scene({
			{ "old.tscn", "[gd_scene format=3]\n\n[node name=\"Old\" type=\"Position2D\"]\n" },
			{ "gone.tscn", "[gd_scene format=3]\n\n[node name=\"Gone\" type=\"NodeOfAnExtension\"]\n" },
	});
	CHECK(scene.opened("old.tscn") == "node . Marker2D - owner -\n");
	CHECK_FALSE(::saved(scene.project, scene.file("old.tscn")).partial_);
	CHECK(scene.opened("gone.tscn") == "node . Node - owner -\n");
	CHECK(::saved(scene.project, scene.file("gone.tscn")).partial_);
}

TEST_CASE("scenes that have themselves inside end") {
	Scene scene({
			{ "a.tscn", "[gd_scene format=3]\n\n[ext_resource type=\"PackedScene\" path=\"b.tscn\" id=\"1\"]\n\n[node name=\"A\" type=\"Node\"]\n\n[node name=\"B\" parent=\".\" instance=ExtResource(\"1\")]\n" },
			{ "b.tscn", "[gd_scene format=3]\n\n[ext_resource type=\"PackedScene\" path=\"a.tscn\" id=\"1\"]\n\n[node name=\"B\" type=\"Node\"]\n\n[node name=\"A\" parent=\".\" instance=ExtResource(\"1\")]\n" },
			{ "c.tscn", "[gd_scene format=3]\n\n[ext_resource type=\"PackedScene\" path=\"c.tscn\" id=\"1\"]\n\n[node name=\"C\" instance=ExtResource(\"1\")]\n" },
	});
	CHECK(::saved(scene.project, scene.file("a.tscn")).partial_);
	CHECK(::saved(scene.project, scene.file("b.tscn")).partial_);
	CHECK(::saved(scene.project, scene.file("c.tscn")).objects.empty());
}

TEST_CASE("values of a scene file are read as the engine reads them") {
	const std::string text = R"([gd_scene format=3]

; A comment.
[ext_resource type="Script" path="res://a.pet" id="1"]

[sub_resource type="Gradient" id="G"]

[node name="N" type="Node" groups=["g"] node_paths=PackedStringArray("to", "all")]
metadata/a = [1, -2.5, 1e3, true, null, &"n", ^"x", inf]
"quoted key" = "a\"b\\c\né\u00e9\U01F600"
b = {
"k": Vector2(1, 2),
3: SubResource("G"),
}
c = Array[ExtResource("1")]([null])
d = Dictionary[String, Array]({"x": []})
e = Object(Gradient,"offsets":PackedFloat32Array(0, 1),"script":null)
f = #ff0000
to = NodePath("Child")
all = [NodePath("Child"), NodePath("Nope")]
g = NodePath("Child")
h = ExtResource("9")

[node name="Child" type="Node" parent="."]
)";
	std::string right = text;
	right.replace(right.find("^\"x\""), 4, "NodePath(\"x\")");
	Scene scene({ { "a.pet", "extends Resource\n" }, { "s.tscn", right }, { "wrong.tscn", text } });
	CHECK(scene.opened("s.tscn") == R"(stored . all [node, null]
stored . b {"k": Vector2, 3: object}
stored . c [null]
stored . d {"x": []}
stored . e object
stored . f Color
stored . g NodePath("Child")
stored . h later
stored . metadata/a [1, -2.5000, 1000.0000, true, null, &"n", NodePath("x"), inf]
stored . quoted key "a\"b\\c
éé😀"
stored . to node
node . Node - owner -
node Child Node - owner .
)");
	// `^"x"` is of the language and not of the format.
	CHECK(::saved(scene.project, scene.file("wrong.tscn")).partial_);
}

// PETRICHOR_FRONT_SCENES names folders with a project, with `;` between them. What comes of
// their scenes goes to build/tests/scenes, for engine_scenes.py.
TEST_CASE("scenes that the environment names are written down") {
	const char *projects = std::getenv("PETRICHOR_FRONT_SCENES");
	if (!projects) {
		return;
	}
	std::istringstream list(projects);
	for (std::string path; std::getline(list, path, ';');) {
		ProjectFiles project(path);
		const std::filesystem::path out = "build/tests/scenes/" + std::filesystem::path(path).filename().string() + ".txt";
		std::filesystem::create_directories(out.parent_path());
		std::ofstream text(out, std::ios::binary);
		int partial = 0;
		int scenes = 0;
		for (const uint32_t file : project.facts().parts().scenes->files()) {
			const std::string name(project.tables().paths.text(project.tables().paths.at(file)));
			if (name.size() > 5 && name.substr(name.size() - 5) == ".tscn") {
				const wire::Saved saved = ::saved(project, file);
				text << "scene " << name << '\n'
					 << dump(saved, project);
				scenes++;
				partial += saved.partial_;
			}
		}
		// What get_node() gives by a path from the nodes with a script, in all scenes.
		text << "scene paths\n";
		for (const petrichor::compiler::base::FileId id : project.state().snapshot().files()) {
			const std::string name(project.tables().paths.text(id));
			for (const char *asked : { "%Same", "%N1", "%N2", "%N3", "N1/%Same" }) {
				if (std::filesystem::path(name).extension() == ".gd") {
					const auto answer = project.facts().parts().scenes->nodes(wire::ClassRef{ wire::ClassRef::Script{ { id.index(), 0 } } }, asked, NoItems());
					const wire::Nodes &nodes = std::get<0>(answer);
					std::set<std::string> hits;
					for (const wire::NodeClass &hit : nodes.hits) {
						hits.insert(std::string(project.tables().names.text(project.tables().names.at(hit.native))) + " " + (hit.script ? class_name(*hit.script, project) : "-"));
					}
					std::set<std::string> missing;
					for (const uint32_t file : nodes.missing) {
						missing.insert(std::string(project.tables().paths.text(project.tables().paths.at(file))));
					}
					text << "path " << asked << " by " << name << ':';
					for (const std::string &hit : hits) {
						text << ' ' << hit << ',';
					}
					for (const std::string &file : missing) {
						text << " not in " << file;
					}
					text << (nodes.unknown ? " ?\n" : "\n");
				}
			}
		}
		MESSAGE(path << ": " << scenes << " scenes, " << partial << " of them not in full");
	}
}
