#include "adapter/editor/scene_compare.h"

#ifdef TOOLS_ENABLED
#include "adapter/editor/project_files.h"
#include "adapter/editor/scene_reader.h"
#include "adapter/load.h"
#include "adapter/text.h"
#include "compiler/scene/scene_facts.h"

#include <godot_cpp/classes/file_access.hpp>

#include <algorithm>
#include <cstdio>
#include <map>
#include <string>
#include <vector>

using namespace godot;

namespace petrichor {

namespace scene = compiler::scene;
using scene::SceneModel;
using scene::Value;
using scene::ValueKind;

namespace {

// A model as lines that do not depend on who read it. A file that is not there is null, as
// the engine has it. Inside of a resource a name counts as a string, a whole number as a
// float, and a dictionary has no order: the engine's setters change these.
class Lines {
public:
	explicit Lines(const SceneModel &p_model) :
			model_(p_model) {
		for (const scene::ExtResource &external : p_model.ext_resources) {
			files_[text(external.id)] = external.path == scene::NONE ? text(external.uid) : text(external.path);
		}
	}

	std::vector<std::string> nodes() const {
		std::vector<std::string> lines;
		for (const scene::Node &node : model_.nodes) {
			std::string line = "node " + text(node.parent_path) + "/" + text(node.name) + " type " + text(node.type) + " instance " + file(node.instance) + " placeholder " + text(node.instance_placeholder) + " owner " + text(node.owner_path) + " index " + std::to_string(node.index) + " id " + std::to_string(node.unique_id) + ids(node.parent_id_path) + (node.owner_path == scene::NONE ? "" : " by" + ids(node.owner_id_path));
			line += node.script_setting == scene::ScriptSetting::Set ? " script " + value(node.script) : (node.script_setting == scene::ScriptSetting::Cleared ? " script null" : "");
			std::vector<std::string> groups;
			for (const uint32_t group : node.groups) {
				groups.push_back(text(group));
			}
			std::sort(groups.begin(), groups.end());
			for (const std::string &group : groups) {
				line += " group " + group;
			}
			lines.push_back(line);
			for (uint32_t i = 0; i < node.property_count; i++) {
				const scene::PropertyValue &property = model_.properties[node.first_property + i];
				lines.push_back("  " + text(property.name) + (property.to_nodes ? " -> " : " = ") + value(property.value));
			}
		}
		for (const scene::Connection &connection : model_.connections) {
			std::string line = "connection " + text(connection.from) + " " + text(connection.signal) + " " + text(connection.to) + " " + text(connection.method) + " flags " + std::to_string(connection.flags) + " unbinds " + std::to_string(connection.unbinds) + " ids" + ids(connection.from_id_path) + " to" + ids(connection.to_id_path);
			for (const uint32_t bind : connection.binds) {
				line += " " + value(bind);
			}
			lines.push_back(line);
		}
		for (const uint32_t path : model_.editable_children) {
			lines.push_back("editable " + text(path));
		}
		return lines;
	}

	// The properties of each resource in the file, by its id, and of the file itself.
	std::map<std::string, std::map<std::string, std::string>> resources() const {
		std::map<std::string, std::map<std::string, std::string>> found;
		const auto add = [&](const std::string &p_id, uint32_t p_type, uint32_t p_first, uint32_t p_count) {
			std::map<std::string, std::string> &properties = found[p_id];
			properties["(type)"] = text(p_type);
			for (uint32_t i = p_first; i < p_first + p_count; i++) {
				properties[text(model_.properties[i].name)] = value(model_.properties[i].value, true);
			}
		};
		for (const scene::SubResource &sub : model_.sub_resources) {
			add(text(sub.id), sub.type, sub.first_property, sub.property_count);
		}
		if (model_.kind == scene::ModelKind::Resource) {
			add("(file)", model_.type, model_.first_own_property, model_.own_property_count);
		}
		return found;
	}

private:
	std::string text(uint32_t p_string) const { return p_string == scene::NONE ? std::string("-") : model_.string(p_string); }

	static std::string ids(const std::vector<int32_t> &p_ids) {
		std::string line;
		for (const int32_t id : p_ids) {
			line += "/" + std::to_string(id);
		}
		return line;
	}

	std::string file(uint32_t p_id) const {
		const auto found = files_.find(text(p_id));
		return found == files_.end() ? text(p_id) : found->second;
	}

	static std::string there(const std::string &p_path) {
		return p_path.substr(0, 6) == "uid://" || FileAccess::file_exists(godot_string(p_path)) ? "file " + p_path : "null";
	}

	std::string value(uint32_t p_value, bool p_loose = false) const {
		const Value &value = model_.values[p_value];
		std::vector<std::string> parts;
		for (uint32_t i = 0; i < value.child_count; i++) {
			parts.push_back(this->value(model_.children[value.first_child + i], p_loose));
		}
		if (p_loose && value.kind == ValueKind::Dictionary) {
			std::vector<std::string> pairs(parts.begin(), parts.begin() + value.types);
			for (size_t i = value.types; i + 1 < parts.size(); i += 2) {
				pairs.push_back(parts[i] + ": " + parts[i + 1]);
			}
			std::sort(pairs.begin() + value.types, pairs.end());
			parts = std::move(pairs);
		}
		std::string children;
		for (const std::string &part : parts) {
			children += (children.empty() ? "" : ", ") + part;
		}
		char number[40];
		switch (value.kind) {
			case ValueKind::Nil:
				return "null";
			case ValueKind::Bool:
				return value.integer ? "true" : "false";
			case ValueKind::Int:
				return std::to_string(value.integer) + (p_loose ? "f" : "");
			case ValueKind::Float:
				std::snprintf(number, sizeof(number), "%.6gf", value.real);
				return number;
			case ValueKind::String:
				return "\"" + text(value.text) + "\"";
			case ValueKind::StringName:
				return (p_loose ? "\"" : "&\"") + text(value.text) + "\"";
			case ValueKind::NodePath:
				return "^\"" + text(value.text) + "\"";
			case ValueKind::Construct:
				return text(value.text) + "(...)";
			case ValueKind::Array:
				return "[" + std::to_string(value.types) + ": " + children + "]";
			case ValueKind::Dictionary:
				return "{" + std::to_string(value.types) + ": " + children + "}";
			case ValueKind::Type:
				return "type " + text(value.text);
			case ValueKind::ExtResource:
				return there(file(value.text));
			case ValueKind::File:
				return there(text(value.text));
			case ValueKind::SubResource:
				return "sub " + text(value.text);
			case ValueKind::Object:
				return "object " + text(value.text) + "(" + children + ")";
			case ValueKind::Property:
				return text(value.text) + ": " + children;
			case ValueKind::Unread:
				return "unread " + text(value.text);
		}
		return "";
	}

	const SceneModel &model_;
	std::map<std::string, std::string> files_;
};

} // namespace

PackedStringArray compare_scenes() {
	PackedStringArray different;
	compiler::base::ProjectTables tables;
	const auto add = [&](const String &p_file, const std::string &p_what) { different.push_back(p_file + String(": ") + godot_string(p_what).replace("\n", "\\n").replace("\r", "\\r")); };
	int64_t scenes = 0;
	int64_t resources = 0;
	int64_t data = 0;
	for (const auto &[path, stat] : walk_project(project_directory())) {
		const String file = godot_string(path);
		const String extension = file.get_extension();
		if (extension != "tscn" && extension != "tres") {
			continue;
		}
		const Ref<Resource> loaded = load_resource(file);
		if (loaded.is_null()) {
			add(file, "the engine does not load it");
			continue;
		}
		const PackedByteArray bytes = FileAccess::get_file_as_bytes(file);
		const auto source = compiler::base::SourceText::make(std::string(reinterpret_cast<const char *>(bytes.ptr()), size_t(bytes.size())));
		const compiler::base::FileId id = tables.paths.intern(path);
		const std::shared_ptr<const SceneModel> written = scene::read_text({ id, "" }, *source);
		const std::shared_ptr<const SceneModel> read = read_scene(loaded, id, source->fingerprint());
		const Lines ours(*written);
		const Lines theirs(*read);
		(extension == "tscn" ? scenes : resources)++;
		const std::vector<std::string> left = ours.nodes();
		const std::vector<std::string> right = theirs.nodes();
		for (size_t i = 0; i < std::max(left.size(), right.size()); i++) {
			const std::string one = i < left.size() ? left[i] : "(nothing)";
			std::string other = i < right.size() ? right[i] : "(nothing)";
			// The engine gives an id to a node that has none in the text.
			const size_t id = one.find(" id 0");
			const size_t given = other.find(" id ");
			if (id != std::string::npos && given != std::string::npos) {
				other.replace(given, other.find(' ', given + 4) - given, " id 0");
			}
			if (one != other) {
				add(file, "node: text   " + one);
				add(file, "node: engine " + other);
			}
		}
		const auto found = theirs.resources();
		for (const auto &[resource, properties] : ours.resources()) {
			const auto same = found.find(resource);
			// It is the data of a texture, a shape and the like (`is_data` in scene_reader.cpp), or
			// inside of such.
			if (same == found.end() || (same->second.size() == 1 && properties.size() > 1)) {
				data++;
				continue;
			}
			for (const auto &[name, value] : properties) {
				const auto other = same->second.find(name);
				if (other == same->second.end() || other->second != value) {
					add(file, "inside: " + resource + "." + name + " text " + value + ", engine " + (other == same->second.end() ? std::string("(nothing)") : other->second));
				}
			}
		}
	}
	different.push_back(vformat("%d scenes and %d resources compared, without %d inner ones that are data", scenes, resources, data));
	return different;
}

} // namespace petrichor
#endif
