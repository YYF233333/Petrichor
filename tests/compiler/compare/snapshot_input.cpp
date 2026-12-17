#include "compare/snapshot_input.h"

#include "compiler/base/fingerprint.h"
#include "compiler/base/source.h"
#include "compiler/scene/scene_model.h"
#include "compiler/snapshot/engine_api.h"
#include "compiler/snapshot/foreign.h"

#include <cstdint>
#include <map>
#include <optional>
#include <string_view>
#include <utility>
#include <vector>

namespace petrichor::compare {

namespace {

namespace base = compiler::base;
namespace scene = compiler::scene;
using compiler::snapshot::Autoload;
using compiler::snapshot::EngineApiTable;
using compiler::snapshot::EngineClass;
using compiler::snapshot::EngineConstant;
using compiler::snapshot::EngineEnum;
using compiler::snapshot::EngineMethod;
using compiler::snapshot::EngineParam;
using compiler::snapshot::EngineProperty;
using compiler::snapshot::EngineSignal;
using compiler::snapshot::EngineType;
using compiler::snapshot::FileEntry;
using compiler::snapshot::FileKind;
using compiler::snapshot::FileState;
using compiler::snapshot::ForeignConstant;
using compiler::snapshot::ForeignMembers;
using compiler::snapshot::ForeignMethod;
using compiler::snapshot::ForeignParam;
using compiler::snapshot::ForeignProperty;
using compiler::snapshot::ForeignSignal;
using compiler::snapshot::GlobalClass;
using compiler::snapshot::InputStore;
using compiler::snapshot::ProjectSettings;
using compiler::snapshot::ResourceInfo;
using compiler::snapshot::ScriptClassInfo;
using compiler::snapshot::Snapshot;
using compiler::snapshot::SnapshotBuilder;
using snapshot_io::JsonErrors;
using snapshot_io::JsonFields;
using snapshot_io::JsonKind;
using snapshot_io::JsonValue;
using snapshot_io::SnapshotFile;

// String::get_extension() (core/string/ustring.cpp:5049-5056, 6b1d992), in
// lower case: the engine's loaders recognize an extension in any case
// (core/io/resource_loader.cpp:77, 6b1d992).
std::string extension_of(std::string_view p_path) {
	const size_t dot = p_path.rfind('.');
	const size_t slash = p_path.find_last_of("/\\");
	if (dot == std::string_view::npos || (slash != std::string_view::npos && dot < slash)) {
		return std::string();
	}
	std::string extension(p_path.substr(dot + 1));
	for (char &c : extension) {
		if (c >= 'A' && c <= 'Z') {
			c = char(c - 'A' + 'a');
		}
	}
	return extension;
}

// Whether `p_class` is Script or derives from it. The step bound only stops
// a loop of parents in a malformed table.
bool is_script_class(const EngineApiTable &p_engine, std::string_view p_class) {
	for (size_t steps = 0; !p_class.empty() && steps <= p_engine.classes().size(); steps++) {
		if (p_class == "Script") {
			return true;
		}
		const EngineClass *found = p_engine.find_class(p_class);
		if (!found) {
			return false;
		}
		p_class = found->parent;
	}
	return false;
}

// tests/compare/format.md §5, in its order: the first rule that holds.
FileKind kind_of(const SnapshotFile &p_file, const EngineApiTable &p_engine) {
	const std::string extension = extension_of(p_file.path);
	if (extension == "pet") {
		return FileKind::Script;
	}
	if (extension == "gd") {
		return FileKind::GDScript;
	}
	if (extension == "cs") {
		return FileKind::CSharp;
	}
	if (is_script_class(p_engine, p_file.type)) {
		return FileKind::OtherScript;
	}
	if (extension == "tscn") {
		return FileKind::TextScene;
	}
	if (extension == "tres") {
		return FileKind::TextResource;
	}
	if (extension == "scn" || p_file.type == "PackedScene") {
		return FileKind::BinaryScene;
	}
	if (extension == "res") {
		return FileKind::BinaryResource;
	}
	return FileKind::Other;
}

bool has_text(FileKind p_kind) {
	switch (p_kind) {
		case FileKind::Script:
		case FileKind::GDScript:
		case FileKind::CSharp:
		case FileKind::OtherScript:
		case FileKind::TextScene:
		case FileKind::TextResource:
			return true;
		case FileKind::BinaryScene:
		case FileKind::BinaryResource:
		case FileKind::Other:
			return false;
	}
	return false;
}

bool is_other_language(FileKind p_kind) {
	return p_kind == FileKind::GDScript || p_kind == FileKind::CSharp || p_kind == FileKind::OtherScript;
}

// FileEntry::content of a file without text, and the content of the model
// the snapshot carries for it (tests/compare/format.md §5).
base::Fingerprint content_of(const SnapshotFile &p_file) {
	base::FingerprintBuilder builder;
	builder.add_string(p_file.sha256);
	builder.add_string(p_file.import_sha256);
	return builder.finish();
}

// An optional string member; "" when absent. The writer leaves out a member
// that holds the field's default (tests/compare/format.md §1), so every
// member but a name is optional here.
std::string text_of(JsonFields &r_fields, std::string_view p_key) {
	std::string text;
	r_fields.optional(p_key, text);
	return text;
}

// Each element of the array `p_key`, absent for an empty one.
template <typename Each>
void for_each_element(JsonFields &r_fields, std::string_view p_key, Each p_each) {
	const JsonValue *array = r_fields.optional(p_key, JsonKind::Array);
	if (!array) {
		return;
	}
	const std::string where = r_fields.where(p_key);
	for (size_t i = 0; i < array->array().size(); i++) {
		p_each(array->array()[i], where + "[" + std::to_string(i) + "]");
	}
}

std::vector<std::string> read_strings(JsonFields &r_fields, std::string_view p_key) {
	std::vector<std::string> strings;
	for_each_element(r_fields, p_key, [&](const JsonValue &p_value, const std::string &p_where) {
		if (p_value.is(JsonKind::String)) {
			strings.push_back(p_value.string());
		} else {
			r_fields.errors().add(p_where, "expected a string");
		}
	});
	return strings;
}

// The PropertyInfo's fields as they are (tests/compare/format.md §5).
void read_type(JsonFields &r_fields, std::string_view p_key, EngineType &r_type) {
	const JsonValue *value = r_fields.optional(p_key, JsonKind::Object);
	if (!value) {
		return;
	}
	JsonFields fields(*value, r_fields.where(p_key), r_fields.errors());
	uint32_t variant = 0;
	if (fields.optional("variant", variant) && variant > UINT8_MAX) {
		fields.errors().add(fields.where("variant"), "not a Variant::Type");
	}
	r_type.variant = uint8_t(variant);
	fields.optional("class_name", r_type.class_name);
	fields.optional("hint", r_type.hint);
	fields.optional("hint_string", r_type.hint_string);
	fields.optional("usage", r_type.usage);
	fields.finish();
}

std::vector<EngineParam> read_engine_params(JsonFields &r_fields) {
	std::vector<EngineParam> params;
	for_each_element(r_fields, "params", [&](const JsonValue &p_value, const std::string &p_where) {
		JsonFields fields(p_value, p_where, r_fields.errors());
		EngineParam &param = params.emplace_back();
		fields.optional("name", param.name);
		read_type(fields, "type", param.type);
		fields.optional("default_value", param.default_value);
		fields.finish();
	});
	return params;
}

EngineClass read_engine_class(const JsonValue &p_value, const std::string &p_where, JsonErrors &r_errors) {
	EngineClass result;
	JsonFields fields(p_value, p_where, r_errors);
	fields.required("name", result.name);
	fields.optional("parent", result.parent);
	fields.optional("can_instantiate", result.can_instantiate);
	fields.optional("is_singleton", result.is_singleton);
	for_each_element(fields, "methods", [&](const JsonValue &p_member, const std::string &p_at) {
		JsonFields member(p_member, p_at, r_errors);
		EngineMethod &method = result.methods.emplace_back();
		member.required("name", method.name);
		member.required("owner", method.owner);
		method.params = read_engine_params(member);
		member.optional("default_count", method.default_count);
		read_type(member, "return_type", method.return_type);
		member.optional("is_vararg", method.is_vararg);
		member.optional("is_static", method.is_static);
		member.optional("is_virtual", method.is_virtual);
		member.optional("hash", method.hash);
		member.finish();
	});
	for_each_element(fields, "properties", [&](const JsonValue &p_member, const std::string &p_at) {
		JsonFields member(p_member, p_at, r_errors);
		EngineProperty &property = result.properties.emplace_back();
		member.required("name", property.name);
		read_type(member, "type", property.type);
		member.required("owner", property.owner);
		member.optional("writable", property.writable);
		member.optional("getter", property.getter);
		member.optional("setter", property.setter);
		member.optional("index", property.index);
		member.finish();
	});
	for_each_element(fields, "signals", [&](const JsonValue &p_member, const std::string &p_at) {
		JsonFields member(p_member, p_at, r_errors);
		EngineSignal &signal = result.signals.emplace_back();
		member.required("name", signal.name);
		member.required("owner", signal.owner);
		signal.params = read_engine_params(member);
		member.finish();
	});
	for_each_element(fields, "constants", [&](const JsonValue &p_member, const std::string &p_at) {
		JsonFields member(p_member, p_at, r_errors);
		EngineConstant &constant = result.constants.emplace_back();
		member.required("name", constant.name);
		member.optional("value", constant.value);
		member.optional("enum_name", constant.enum_name);
		member.finish();
	});
	for_each_element(fields, "enums", [&](const JsonValue &p_member, const std::string &p_at) {
		JsonFields member(p_member, p_at, r_errors);
		EngineEnum &engine_enum = result.enums.emplace_back();
		member.required("name", engine_enum.name);
		member.optional("is_bitfield", engine_enum.is_bitfield);
		for_each_element(member, "values", [&](const JsonValue &p_pair, const std::string &p_pair_at) {
			const std::vector<JsonValue> &pair = p_pair.array();
			if (!p_pair.is(JsonKind::Array) || pair.size() != 2 || !pair[0].is(JsonKind::String) || !pair[1].is(JsonKind::Int)) {
				r_errors.add(p_pair_at, "expected [name, integer]");
				return;
			}
			engine_enum.values.emplace_back(pair[0].string(), pair[1].integer());
		});
		member.finish();
	});
	fields.finish();
	return result;
}

std::vector<ForeignParam> read_foreign_params(JsonFields &r_fields) {
	std::vector<ForeignParam> params;
	for_each_element(r_fields, "params", [&](const JsonValue &p_value, const std::string &p_where) {
		JsonFields fields(p_value, p_where, r_fields.errors());
		ForeignParam &param = params.emplace_back();
		fields.optional("name", param.name);
		read_type(fields, "type", param.type);
		fields.optional("has_default", param.has_default);
		fields.finish();
	});
	return params;
}

void read_foreign_members(const JsonValue &p_value, const std::string &p_where, JsonErrors &r_errors, ForeignMembers &r_members) {
	JsonFields fields(p_value, p_where, r_errors);
	fields.optional("compiled", r_members.compiled);
	for_each_element(fields, "properties", [&](const JsonValue &p_member, const std::string &p_at) {
		JsonFields member(p_member, p_at, r_errors);
		ForeignProperty &property = r_members.properties.emplace_back();
		member.required("name", property.name);
		read_type(member, "type", property.type);
		member.finish();
	});
	for_each_element(fields, "methods", [&](const JsonValue &p_member, const std::string &p_at) {
		JsonFields member(p_member, p_at, r_errors);
		ForeignMethod &method = r_members.methods.emplace_back();
		member.required("name", method.name);
		method.params = read_foreign_params(member);
		read_type(member, "return_type", method.return_type);
		member.optional("is_static", method.is_static);
		member.optional("is_vararg", method.is_vararg);
		member.finish();
	});
	for_each_element(fields, "signals", [&](const JsonValue &p_member, const std::string &p_at) {
		JsonFields member(p_member, p_at, r_errors);
		ForeignSignal &signal = r_members.signals.emplace_back();
		member.required("name", signal.name);
		signal.params = read_foreign_params(member);
		member.finish();
	});
	for_each_element(fields, "constants", [&](const JsonValue &p_member, const std::string &p_at) {
		JsonFields member(p_member, p_at, r_errors);
		ForeignConstant &constant = r_members.constants.emplace_back();
		member.required("name", constant.name);
		read_type(member, "type", constant.type);
		member.optional("value_text", constant.value_text);
		member.finish();
	});
	fields.finish();
}

// Builds a model read by the engine from its SceneState (tests/compare/format.md
// §5): the strings each once, and an ext_resource for each scene and script
// its nodes refer to, numbered as they first occur.
class EngineModel {
public:
	EngineModel(base::FileId p_path, const base::Fingerprint &p_content) :
			model_(std::make_shared<scene::SceneModel>()) {
		model_->key.path = p_path;
		model_->content = p_content;
		model_->origin = scene::Origin::Engine;
		model_->kind = scene::ModelKind::Scene;
		model_->type = intern("PackedScene");
	}

	void read(const JsonValue &p_value, const std::string &p_where, JsonErrors &r_errors) {
		JsonFields fields(p_value, p_where, r_errors);
		for_each_element(fields, "nodes", [&](const JsonValue &p_node, const std::string &p_at) {
			model_->nodes.push_back(read_node(p_node, p_at, r_errors));
		});
		for_each_element(fields, "connections", [&](const JsonValue &p_connection, const std::string &p_at) {
			JsonFields member(p_connection, p_at, r_errors);
			scene::Connection &connection = model_->connections.emplace_back();
			connection.signal = required_string(member, "signal");
			connection.from = required_string(member, "from");
			connection.to = required_string(member, "to");
			connection.method = required_string(member, "method");
			member.optional("flags", connection.flags);
			member.optional("unbinds", connection.unbinds);
			member.finish();
		});
		fields.finish();
	}

	std::shared_ptr<const scene::SceneModel> take() { return std::move(model_); }

private:
	uint32_t intern(const std::string &p_text) {
		const auto added = strings_.emplace(p_text, uint32_t(model_->strings.size()));
		if (added.second) {
			model_->strings.push_back(p_text);
		}
		return added.first->second;
	}

	// The writer's "" stands for none, as an absent attribute does in text.
	uint32_t intern_or_none(const std::string &p_text) { return p_text.empty() ? scene::NONE : intern(p_text); }

	uint32_t required_string(JsonFields &r_fields, std::string_view p_key) {
		std::string text;
		return r_fields.required(p_key, text) ? intern(text) : scene::NONE;
	}

	// The id of the ext_resource for `p_path`.
	uint32_t ext_resource(const char *p_type, const std::string &p_path) {
		const auto added = ext_resources_.emplace(std::make_pair(std::string(p_type), p_path), 0);
		if (added.second) {
			scene::ExtResource resource;
			resource.id = intern(std::to_string(model_->ext_resources.size() + 1));
			resource.type = intern(p_type);
			resource.path = intern(p_path);
			model_->ext_resources.push_back(resource);
			added.first->second = resource.id;
		}
		return added.first->second;
	}

	void read_script(const JsonValue &p_value, const std::string &p_where, JsonErrors &r_errors, scene::Node &r_node) {
		JsonFields fields(p_value, p_where, r_errors);
		std::string state;
		if (fields.required("state", state)) {
			if (state == "set") {
				std::string path;
				if (fields.required("path", path)) {
					scene::Value value;
					value.kind = scene::ValueKind::ExtResource;
					value.text = ext_resource("Script", path);
					r_node.script_setting = scene::ScriptSetting::Set;
					r_node.script = uint32_t(model_->values.size());
					model_->values.push_back(value);
				}
			} else if (state == "cleared") {
				r_node.script_setting = scene::ScriptSetting::Cleared;
			} else if (state != "inherited") {
				r_errors.add(fields.where("state"), "expected \"inherited\", \"set\" or \"cleared\"");
			}
		}
		fields.finish();
	}

	scene::Node read_node(const JsonValue &p_value, const std::string &p_where, JsonErrors &r_errors) {
		JsonFields fields(p_value, p_where, r_errors);
		scene::Node node;
		node.name = required_string(fields, "name");
		node.parent_path = intern_or_none(text_of(fields, "parent"));
		node.type = intern_or_none(text_of(fields, "type"));
		const std::string instance = text_of(fields, "instance");
		if (!instance.empty()) {
			node.instance = ext_resource("PackedScene", instance);
		}
		node.instance_placeholder = intern_or_none(text_of(fields, "instance_placeholder"));
		if (const JsonValue *script = fields.optional("script", JsonKind::Object)) {
			read_script(*script, fields.where("script"), r_errors, node);
		}
		for (const std::string &group : read_strings(fields, "groups")) {
			node.groups.push_back(intern(group));
		}
		fields.optional("index", node.index);
		fields.finish();
		return node;
	}

	std::shared_ptr<scene::SceneModel> model_;
	std::map<std::string, uint32_t> strings_;
	std::map<std::pair<std::string, std::string>, uint32_t> ext_resources_;
};

} // namespace

SnapshotInput load_snapshot_input(const SnapshotDir &p_dir, compiler::base::ProjectTables &r_tables, snapshot_io::JsonErrors &r_errors) {
	const size_t errors_before = r_errors.messages.size();
	const auto document = [&](const std::string &p_relative, JsonValue &r_value) {
		std::string error;
		if (!p_dir.document(p_relative, r_value, error)) {
			r_errors.add(p_relative, error);
			return false;
		}
		return true;
	};

	std::vector<EngineClass> classes;
	{
		JsonValue engine;
		if (document("inputs/engine.json", engine)) {
			JsonFields fields(engine, "inputs/engine.json", r_errors);
			for_each_element(fields, "classes", [&](const JsonValue &p_class, const std::string &p_where) {
				classes.push_back(read_engine_class(p_class, p_where, r_errors));
			});
			fields.finish();
		}
	}
	const std::shared_ptr<const EngineApiTable> engine = std::make_shared<const EngineApiTable>(std::move(classes));
	SnapshotBuilder builder(r_tables.paths, 1, Snapshot::View::Disk, engine);

	for (const SnapshotFile &file : p_dir.manifest().files) {
		FileEntry entry;
		entry.path = r_tables.paths.intern(file.path);
		entry.kind = kind_of(file, *engine);
		if (has_text(entry.kind)) {
			std::optional<std::string> bytes = p_dir.bytes(file.path);
			if (!bytes) {
				r_errors.add(std::string(snapshot_io::MANIFEST_FILE) + ": " + file.path, "no copy of a file whose kind has text");
				continue;
			}
			entry.text = base::SourceText::make(std::move(*bytes));
			if (!entry.text) {
				entry.state = FileState::Unreadable;
			}
		}
		if (!entry.text) {
			entry.content = content_of(file);
		}
		builder.set_file(std::move(entry));
	}

	// The documents of project_api/ are the old compiler's facts, which
	// snapshot_facts.cpp reads strictly. Only their members that are also new
	// inputs are read here, and none is checked off with finish().
	ProjectSettings settings;
	JsonValue lists;
	if (document("project_api/lists.json", lists)) {
		JsonFields fields(lists, "project_api/lists.json", r_errors);
		const std::string main_scene = text_of(fields, "main_scene");
		if (!main_scene.empty()) {
			settings.main_scene = r_tables.paths.intern(main_scene);
		}
		settings.input_actions = read_strings(fields, "input_actions");
	}
	JsonValue autoloads;
	if (document("inputs/settings.json", autoloads)) {
		JsonFields fields(autoloads, "inputs/settings.json", r_errors);
		for_each_element(fields, "autoloads", [&](const JsonValue &p_value, const std::string &p_where) {
			JsonFields member(p_value, p_where, r_errors);
			Autoload autoload;
			std::string name;
			if (member.required("name", name)) {
				autoload.name = r_tables.names.intern(name);
			}
			const std::string path = text_of(member, "path");
			if (!path.empty()) {
				autoload.path = r_tables.paths.intern(path);
				const std::string extension = extension_of(path);
				autoload.is_scene = extension == "tscn" || extension == "scn";
			}
			member.optional("singleton", autoload.singleton);
			member.finish();
			settings.autoloads.push_back(autoload);
		});
		fields.finish();
	}
	builder.set_settings(std::move(settings));

	JsonValue globals;
	if (document("inputs/global_classes.json", globals)) {
		std::vector<GlobalClass> global_classes;
		JsonFields fields(globals, "inputs/global_classes.json", r_errors);
		for_each_element(fields, "classes", [&](const JsonValue &p_value, const std::string &p_where) {
			JsonFields member(p_value, p_where, r_errors);
			GlobalClass &global = global_classes.emplace_back();
			std::string name;
			if (member.required("class", name)) {
				global.name = r_tables.names.intern(name);
			}
			std::string path;
			if (member.required("path", path)) {
				global.path = r_tables.paths.intern(path);
			}
			member.optional("language", global.language);
			member.optional("base", global.base);
			member.optional("icon", global.icon);
			member.optional("is_abstract", global.is_abstract);
			member.optional("is_tool", global.is_tool);
			member.finish();
		});
		fields.finish();
		builder.set_global_classes(std::move(global_classes));
	}

	// foreign_class(path, false): what the editor knows of a script's class
	// without compiling it, which for this language's scripts the outlines say.
	JsonValue foreign_classes;
	if (document("project_api/foreign.json", foreign_classes)) {
		const JsonFields fields(foreign_classes, "project_api/foreign.json", r_errors);
		for (const auto &[path, answers] : foreign_classes.object()) {
			const SnapshotFile *file = p_dir.file(path);
			if (!file) {
				r_errors.add(fields.where(path), "not a file of the manifest");
				continue;
			}
			if (!is_other_language(kind_of(*file, *engine))) {
				continue;
			}
			JsonFields answer(answers, fields.where(path), r_errors);
			const JsonValue *plain = answer.optional("plain", JsonKind::Object);
			if (!plain) {
				continue;
			}
			JsonFields plain_fields(*plain, answer.where("plain"), r_errors);
			ScriptClassInfo info;
			info.path = r_tables.paths.intern(path);
			const std::string name = text_of(plain_fields, "name");
			if (!name.empty()) {
				info.global_name = r_tables.names.intern(name);
			}
			const std::string base_script = text_of(plain_fields, "base");
			if (!base_script.empty()) {
				info.base_script = r_tables.paths.intern(base_script);
			}
			plain_fields.optional("native", info.native_base);
			builder.set_script_class(std::move(info));
		}
	}

	JsonValue resources;
	if (document("project_api/resources.json", resources)) {
		const JsonFields fields(resources, "project_api/resources.json", r_errors);
		for (const auto &[path, answer] : resources.object()) {
			if (answer.is(JsonKind::Null)) {
				continue;
			}
			JsonFields member(answer, fields.where(path), r_errors);
			ResourceInfo info;
			member.optional("type", info.type);
			member.optional("script_class", info.script_class);
			builder.set_resource(r_tables.paths.intern(path), std::move(info));
		}
	}

	JsonValue uids;
	if (document("project_api/uids.json", uids)) {
		const JsonFields fields(uids, "project_api/uids.json", r_errors);
		for (const auto &[uid, path] : uids.object()) {
			if (!path.is(JsonKind::String)) {
				r_errors.add(fields.where(uid), "expected a path");
			} else if (!path.string().empty()) {
				builder.set_uid(uid, r_tables.paths.intern(path.string()));
			}
		}
	}

	JsonValue models;
	if (document("inputs/models.json", models)) {
		const JsonFields fields(models, "inputs/models.json", r_errors);
		for (const auto &[path, relative] : models.object()) {
			const SnapshotFile *file = p_dir.file(path);
			if (!relative.is(JsonKind::String)) {
				r_errors.add(fields.where(path), "expected the path of a model's document");
				continue;
			}
			// A file with text is read by this language's reader, and its
			// fingerprint is its text's, which a carried model must have.
			if (!file || kind_of(*file, *engine) != FileKind::BinaryScene) {
				r_errors.add(fields.where(path), "not a binary or imported scene of the manifest");
				continue;
			}
			JsonValue model;
			if (document(relative.string(), model)) {
				EngineModel built(r_tables.paths.intern(path), content_of(*file));
				built.read(model, relative.string(), r_errors);
				builder.set_scene_model(built.take());
			}
		}
	}

	std::shared_ptr<const Snapshot> snapshot = builder.build();

	// Every answer the engine gave, an uncompiled script's too: a request for
	// its members would fetch that answer.
	std::shared_ptr<InputStore> store = std::make_shared<InputStore>();
	JsonValue members;
	if (document("inputs/foreign.json", members)) {
		const JsonFields fields(members, "inputs/foreign.json", r_errors);
		for (const auto &[path, value] : members.object()) {
			const FileEntry *entry = snapshot->file(r_tables.paths.find(path));
			if (!entry || !is_other_language(entry->kind)) {
				r_errors.add(fields.where(path), "not a script of another language in the manifest");
				continue;
			}
			std::shared_ptr<ForeignMembers> foreign = std::make_shared<ForeignMembers>();
			foreign->script = entry->path;
			foreign->source = entry->fingerprint();
			read_foreign_members(value, fields.where(path), r_errors, *foreign);
			store->put_foreign_members(std::move(foreign));
		}
	}

	if (r_errors.messages.size() != errors_before) {
		return SnapshotInput();
	}
	return SnapshotInput{ std::move(snapshot), std::move(store) };
}

} // namespace petrichor::compare
