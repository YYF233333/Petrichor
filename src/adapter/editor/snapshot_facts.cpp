#include "adapter/editor/snapshot_facts.h"

#include "adapter/editor/snapshot_format.h"

#include <algorithm>
#include <iterator>

namespace petrichor::snapshot_io {

using compiler::EngineMethod;
using compiler::EngineParam;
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

namespace {

// TypeKind's names, in its order (src/compiler/types.h:17-38).
constexpr const char *TYPE_KINDS[] = { "Error", "Void", "Task", "Bool", "Int", "Float", "String", "Builtin", "Object", "Option", "Struct", "Enum", "PayloadEnum", "Function", "Signal", "None", "Variant", "Unsupported" };
static_assert(std::size(TYPE_KINDS) == size_t(TypeKind::Unsupported) + 1, "a name for each TypeKind");

// Fields equal to their member's default initializer are left out
// (tests/compare/format.md §1); a Type is always written, as its operator==
// leaves fields out.

void put_text(JsonWriter &r_writer, const char *p_key, const std::string &p_text) {
	if (!p_text.empty()) {
		r_writer.key(p_key);
		r_writer.string(p_text);
	}
}

void put_flag(JsonWriter &r_writer, const char *p_key, bool p_value, bool p_default = false) {
	if (p_value != p_default) {
		r_writer.key(p_key);
		r_writer.boolean(p_value);
	}
}

void put_number(JsonWriter &r_writer, const char *p_key, int64_t p_number, int64_t p_default = 0) {
	if (p_number != p_default) {
		r_writer.key(p_key);
		r_writer.integer(p_number);
	}
}

void put_texts(JsonWriter &r_writer, const char *p_key, const std::vector<std::string> &p_texts) {
	if (p_texts.empty()) {
		return;
	}
	r_writer.key(p_key);
	r_writer.begin_array();
	for (const std::string &text : p_texts) {
		r_writer.string(text);
	}
	r_writer.end_array();
}

void put_texts(JsonWriter &r_writer, const char *p_key, const std::set<std::string> &p_texts) {
	put_texts(r_writer, p_key, std::vector<std::string>(p_texts.begin(), p_texts.end()));
}

template <typename T>
void put_list(JsonWriter &r_writer, const char *p_key, const std::vector<T> &p_items, void (*p_write)(JsonWriter &, const T &)) {
	if (p_items.empty()) {
		return;
	}
	r_writer.key(p_key);
	r_writer.begin_array();
	for (const T &item : p_items) {
		p_write(r_writer, item);
	}
	r_writer.end_array();
}

void write_type(JsonWriter &r_writer, const Type &p_type) {
	r_writer.begin_object();
	r_writer.key("kind");
	r_writer.string(TYPE_KINDS[size_t(p_type.kind)]);
	put_text(r_writer, "name", p_type.name);
	put_flag(r_writer, "nullable", p_type.nullable);
	put_list(r_writer, "args", p_type.args, write_type);
	put_text(r_writer, "script", p_type.script);
	put_text(r_writer, "base", p_type.base);
	put_flag(r_writer, "is_interface", p_type.is_interface);
	put_flag(r_writer, "is_async", p_type.is_async);
	put_number(r_writer, "optional_params", p_type.optional_params);
	if (p_type.values) {
		r_writer.key("values");
		r_writer.begin_object();
		if (!p_type.values->list.empty()) {
			r_writer.key("list");
			r_writer.begin_array();
			for (const auto &[name, value] : p_type.values->list) {
				r_writer.begin_array();
				r_writer.string(name);
				r_writer.integer(value);
				r_writer.end_array();
			}
			r_writer.end_array();
		}
		put_flag(r_writer, "is_engine", p_type.values->is_engine);
		r_writer.end_object();
	}
	put_texts(r_writer, "names", p_type.names);
	r_writer.end_object();
}

void write_param(JsonWriter &r_writer, const EngineParam &p_param) {
	r_writer.begin_object();
	put_text(r_writer, "name", p_param.name);
	r_writer.key("type");
	write_type(r_writer, p_param.type);
	put_text(r_writer, "default_value", p_param.default_value);
	r_writer.end_object();
}

void write_method(JsonWriter &r_writer, const EngineMethod &p_method) {
	r_writer.begin_object();
	put_text(r_writer, "name", p_method.name);
	put_text(r_writer, "owner", p_method.owner);
	put_list(r_writer, "params", p_method.params, write_param);
	put_number(r_writer, "default_count", p_method.default_count);
	r_writer.key("return_type");
	write_type(r_writer, p_method.return_type);
	put_flag(r_writer, "is_vararg", p_method.is_vararg);
	put_flag(r_writer, "is_static", p_method.is_static);
	put_flag(r_writer, "is_virtual", p_method.is_virtual);
	put_number(r_writer, "hash", p_method.hash);
	r_writer.end_object();
}

void write_property(JsonWriter &r_writer, const EngineProperty &p_property) {
	r_writer.begin_object();
	put_text(r_writer, "name", p_property.name);
	r_writer.key("type");
	write_type(r_writer, p_property.type);
	put_flag(r_writer, "writable", p_property.writable, true);
	put_text(r_writer, "owner", p_property.owner);
	if (p_property.getter) {
		r_writer.key("getter");
		write_method(r_writer, *p_property.getter);
	}
	if (p_property.setter) {
		r_writer.key("setter");
		write_method(r_writer, *p_property.setter);
	}
	put_number(r_writer, "index", p_property.index, -1);
	r_writer.end_object();
}

void write_scene_value(JsonWriter &r_writer, const SceneValue &p_value) {
	r_writer.begin_object();
	put_text(r_writer, "type", p_value.type);
	put_text(r_writer, "class_name", p_value.class_name);
	put_text(r_writer, "script", p_value.script);
	put_number(r_writer, "integer", p_value.integer);
	put_flag(r_writer, "whole", p_value.whole);
	put_text(r_writer, "text", p_value.text);
	put_list(r_writer, "items", p_value.items, write_scene_value);
	put_text(r_writer, "path", p_value.path);
	put_list(r_writer, "typed", p_value.typed, write_scene_value);
	put_flag(r_writer, "to_nodes", p_value.to_nodes);
	r_writer.end_object();
}

// As [[name, value]...].
void put_named_values(JsonWriter &r_writer, const char *p_key, const std::vector<std::pair<std::string, SceneValue>> &p_values) {
	if (p_values.empty()) {
		return;
	}
	r_writer.key(p_key);
	r_writer.begin_array();
	for (const auto &[name, value] : p_values) {
		r_writer.begin_array();
		r_writer.string(name);
		write_scene_value(r_writer, value);
		r_writer.end_array();
	}
	r_writer.end_array();
}

void write_node(JsonWriter &r_writer, const SceneNode &p_node) {
	r_writer.begin_object();
	put_text(r_writer, "path", p_node.path);
	put_text(r_writer, "type", p_node.type);
	put_text(r_writer, "script", p_node.script);
	put_flag(r_writer, "is_instance", p_node.is_instance);
	put_text(r_writer, "instance_script", p_node.instance_script);
	put_flag(r_writer, "unique", p_node.unique);
	put_named_values(r_writer, "properties", p_node.properties);
	put_text(r_writer, "instance", p_node.instance);
	r_writer.end_object();
}

void write_connection(JsonWriter &r_writer, const SceneConnection &p_connection) {
	r_writer.begin_object();
	put_text(r_writer, "signal", p_connection.signal);
	put_text(r_writer, "source", p_connection.source);
	put_text(r_writer, "target", p_connection.target);
	put_text(r_writer, "method", p_connection.method);
	put_list(r_writer, "binds", p_connection.binds, write_scene_value);
	put_number(r_writer, "unbinds", p_connection.unbinds);
	put_text(r_writer, "file", p_connection.file);
	r_writer.end_object();
}

void write_place(JsonWriter &r_writer, const ScenePlace &p_place) {
	r_writer.begin_object();
	put_text(r_writer, "resource", p_place.resource);
	put_number(r_writer, "index", p_place.index);
	put_number(r_writer, "key", p_place.key);
	r_writer.end_object();
}

void write_named_member(JsonWriter &r_writer, const SceneNamedMember &p_member) {
	r_writer.begin_object();
	put_text(r_writer, "from", p_member.from);
	put_text(r_writer, "animation", p_member.animation);
	put_text(r_writer, "node", p_member.node);
	put_text(r_writer, "name", p_member.name);
	put_flag(r_writer, "method", p_member.method);
	put_list(r_writer, "places", p_member.places, write_place);
	r_writer.end_object();
}

void write_scene_resource(JsonWriter &r_writer, const SceneResource &p_resource) {
	r_writer.begin_object();
	put_text(r_writer, "path", p_resource.path);
	put_text(r_writer, "script", p_resource.script);
	put_named_values(r_writer, "properties", p_resource.properties);
	put_flag(r_writer, "unread", p_resource.unread);
	r_writer.end_object();
}

void write_scene(JsonWriter &r_writer, const Scene &p_scene) {
	r_writer.begin_object();
	put_text(r_writer, "path", p_scene.path);
	put_list(r_writer, "nodes", p_scene.nodes, write_node);
	put_list(r_writer, "connections", p_scene.connections, write_connection);
	put_text(r_writer, "base", p_scene.base);
	put_list(r_writer, "named_members", p_scene.named_members, write_named_member);
	put_list(r_writer, "resources", p_scene.resources, write_scene_resource);
	r_writer.end_object();
}

void write_foreign(JsonWriter &r_writer, const ForeignClass &p_class) {
	r_writer.begin_object();
	put_text(r_writer, "name", p_class.name);
	put_text(r_writer, "native", p_class.native);
	put_text(r_writer, "base", p_class.base);
	put_flag(r_writer, "members_known", p_class.members_known);
	put_list(r_writer, "properties", p_class.properties, write_property);
	put_list(r_writer, "methods", p_class.methods, write_method);
	put_list(r_writer, "signals", p_class.signals, write_method);
	put_list(r_writer, "constants", p_class.constants, write_property);
	r_writer.end_object();
}

void write_resource_info(JsonWriter &r_writer, const ResourceInfo &p_info) {
	r_writer.begin_object();
	put_text(r_writer, "type", p_info.type);
	put_text(r_writer, "script_class", p_info.script_class);
	r_writer.end_object();
}

template <typename T>
void put_map(JsonWriter &r_writer, const char *p_key, const std::map<std::string, T> &p_map, void (*p_write)(JsonWriter &, const T &)) {
	if (p_map.empty()) {
		return;
	}
	r_writer.key(p_key);
	r_writer.begin_object();
	for (const auto &[name, value] : p_map) {
		r_writer.key(name);
		p_write(r_writer, value);
	}
	r_writer.end_object();
}

void write_constant(JsonWriter &r_writer, const std::pair<int64_t, Type> &p_constant) {
	r_writer.begin_object();
	r_writer.key("value");
	r_writer.integer(p_constant.first);
	r_writer.key("type");
	write_type(r_writer, p_constant.second);
	r_writer.end_object();
}

// Null for a bitfield, which find_enum() gives none for.
void write_enum(JsonWriter &r_writer, const std::optional<Type> &p_enum) {
	if (p_enum) {
		write_type(r_writer, *p_enum);
	} else {
		r_writer.null();
	}
}

void write_class(JsonWriter &r_writer, const EngineFacts::Class &p_class) {
	r_writer.begin_object();
	put_text(r_writer, "parent", p_class.parent);
	put_flag(r_writer, "can_instantiate", p_class.can_instantiate);
	put_map(r_writer, "methods", p_class.methods, write_method);
	put_map(r_writer, "properties", p_class.properties, write_property);
	put_map(r_writer, "signals", p_class.signals, write_method);
	put_map(r_writer, "constants", p_class.constants, write_constant);
	put_map(r_writer, "enums", p_class.enums, write_enum);
	r_writer.end_object();
}

// Reading. Each reader starts from the default value and is false when it
// added an error.

std::string item_where(const std::string &p_where, size_t p_index) {
	return p_where + "[" + std::to_string(p_index) + "]";
}

// An entry of a map: `p_where` is a file's name or a member's path.
std::string entry_where(const std::string &p_where, const std::string &p_key) {
	return p_where + (p_where.find(": ") == std::string::npos ? ": [\"" : "[\"") + p_key + "\"]";
}

void get_texts(JsonFields &r_fields, const char *p_key, std::vector<std::string> &r_texts) {
	const JsonValue *array = r_fields.optional(p_key, JsonKind::Array);
	if (!array) {
		return;
	}
	for (size_t i = 0; i < array->array().size(); i++) {
		const JsonValue &item = array->array()[i];
		if (item.is(JsonKind::String)) {
			r_texts.push_back(item.string());
		} else {
			r_fields.errors().add(item_where(r_fields.where(p_key), i), "is not a string");
		}
	}
}

void get_texts(JsonFields &r_fields, const char *p_key, std::set<std::string> &r_texts) {
	std::vector<std::string> texts;
	get_texts(r_fields, p_key, texts);
	r_texts.insert(texts.begin(), texts.end());
}

template <typename T>
void get_list(JsonFields &r_fields, const char *p_key, std::vector<T> &r_items, bool (*p_read)(const JsonValue &, const std::string &, T &, JsonErrors &)) {
	const JsonValue *array = r_fields.optional(p_key, JsonKind::Array);
	if (!array) {
		return;
	}
	const std::string where = r_fields.where(p_key);
	for (size_t i = 0; i < array->array().size(); i++) {
		T item;
		p_read(array->array()[i], item_where(where, i), item, r_fields.errors());
		r_items.push_back(std::move(item));
	}
}

// The second of a pair [name, value] whose value is of `p_kind`, or null
// after an error.
const JsonValue *pair_value(const JsonValue &p_pair, const std::string &p_where, JsonKind p_kind, std::string &r_name, JsonErrors &r_errors) {
	if (!p_pair.is(JsonKind::Array) || p_pair.array().size() != 2 || !p_pair.array()[0].is(JsonKind::String) || !p_pair.array()[1].is(p_kind)) {
		r_errors.add(p_where, p_kind == JsonKind::Int ? "is not a pair of a name and an integer" : "is not a pair of a name and an object");
		return nullptr;
	}
	r_name = p_pair.array()[0].string();
	return &p_pair.array()[1];
}

bool read_type(const JsonValue &p_value, const std::string &p_where, Type &r_type, JsonErrors &r_errors) {
	const size_t before = r_errors.messages.size();
	r_type = Type();
	JsonFields fields(p_value, p_where, r_errors);
	std::string kind;
	if (fields.required("kind", kind)) {
		const auto found = std::find(std::begin(TYPE_KINDS), std::end(TYPE_KINDS), kind);
		if (found == std::end(TYPE_KINDS)) {
			r_errors.add(fields.where("kind"), "is \"" + kind + "\", which names no TypeKind");
		} else {
			r_type.kind = TypeKind(found - std::begin(TYPE_KINDS));
		}
	}
	fields.optional("name", r_type.name);
	fields.optional("nullable", r_type.nullable);
	get_list(fields, "args", r_type.args, read_type);
	fields.optional("script", r_type.script);
	fields.optional("base", r_type.base);
	fields.optional("is_interface", r_type.is_interface);
	fields.optional("is_async", r_type.is_async);
	fields.optional("optional_params", r_type.optional_params);
	if (const JsonValue *values = fields.optional("values", JsonKind::Object)) {
		const std::shared_ptr<EnumValues> read = std::make_shared<EnumValues>();
		JsonFields value_fields(*values, fields.where("values"), r_errors);
		if (const JsonValue *list = value_fields.optional("list", JsonKind::Array)) {
			for (size_t i = 0; i < list->array().size(); i++) {
				std::string name;
				if (const JsonValue *value = pair_value(list->array()[i], item_where(value_fields.where("list"), i), JsonKind::Int, name, r_errors)) {
					read->list.emplace_back(name, value->integer());
				}
			}
		}
		value_fields.optional("is_engine", read->is_engine);
		value_fields.finish();
		r_type.values = read;
	}
	get_texts(fields, "names", r_type.names);
	fields.finish();
	return r_errors.messages.size() == before;
}

// Reads member `p_key`, which is always written, as a Type.
void get_type(JsonFields &r_fields, const char *p_key, Type &r_type) {
	if (const JsonValue *type = r_fields.required(p_key, JsonKind::Object)) {
		read_type(*type, r_fields.where(p_key), r_type, r_fields.errors());
	}
}

bool read_param(const JsonValue &p_value, const std::string &p_where, EngineParam &r_param, JsonErrors &r_errors) {
	const size_t before = r_errors.messages.size();
	r_param = EngineParam();
	JsonFields fields(p_value, p_where, r_errors);
	fields.optional("name", r_param.name);
	get_type(fields, "type", r_param.type);
	fields.optional("default_value", r_param.default_value);
	fields.finish();
	return r_errors.messages.size() == before;
}

bool read_method(const JsonValue &p_value, const std::string &p_where, EngineMethod &r_method, JsonErrors &r_errors) {
	const size_t before = r_errors.messages.size();
	r_method = EngineMethod();
	JsonFields fields(p_value, p_where, r_errors);
	fields.optional("name", r_method.name);
	fields.optional("owner", r_method.owner);
	get_list(fields, "params", r_method.params, read_param);
	fields.optional("default_count", r_method.default_count);
	get_type(fields, "return_type", r_method.return_type);
	fields.optional("is_vararg", r_method.is_vararg);
	fields.optional("is_static", r_method.is_static);
	fields.optional("is_virtual", r_method.is_virtual);
	fields.optional("hash", r_method.hash);
	fields.finish();
	return r_errors.messages.size() == before;
}

void get_method(JsonFields &r_fields, const char *p_key, std::optional<EngineMethod> &r_method) {
	if (const JsonValue *method = r_fields.optional(p_key, JsonKind::Object)) {
		r_method.emplace();
		read_method(*method, r_fields.where(p_key), *r_method, r_fields.errors());
	}
}

bool read_property(const JsonValue &p_value, const std::string &p_where, EngineProperty &r_property, JsonErrors &r_errors) {
	const size_t before = r_errors.messages.size();
	r_property = EngineProperty();
	JsonFields fields(p_value, p_where, r_errors);
	fields.optional("name", r_property.name);
	get_type(fields, "type", r_property.type);
	fields.optional("writable", r_property.writable);
	fields.optional("owner", r_property.owner);
	get_method(fields, "getter", r_property.getter);
	get_method(fields, "setter", r_property.setter);
	fields.optional("index", r_property.index);
	fields.finish();
	return r_errors.messages.size() == before;
}

bool read_scene_value(const JsonValue &p_value, const std::string &p_where, SceneValue &r_value, JsonErrors &r_errors) {
	const size_t before = r_errors.messages.size();
	r_value = SceneValue();
	JsonFields fields(p_value, p_where, r_errors);
	fields.optional("type", r_value.type);
	fields.optional("class_name", r_value.class_name);
	fields.optional("script", r_value.script);
	fields.optional("integer", r_value.integer);
	fields.optional("whole", r_value.whole);
	fields.optional("text", r_value.text);
	get_list(fields, "items", r_value.items, read_scene_value);
	fields.optional("path", r_value.path);
	get_list(fields, "typed", r_value.typed, read_scene_value);
	fields.optional("to_nodes", r_value.to_nodes);
	fields.finish();
	return r_errors.messages.size() == before;
}

void get_named_values(JsonFields &r_fields, const char *p_key, std::vector<std::pair<std::string, SceneValue>> &r_values) {
	const JsonValue *array = r_fields.optional(p_key, JsonKind::Array);
	if (!array) {
		return;
	}
	for (size_t i = 0; i < array->array().size(); i++) {
		const std::string where = item_where(r_fields.where(p_key), i);
		std::string name;
		if (const JsonValue *value = pair_value(array->array()[i], where, JsonKind::Object, name, r_fields.errors())) {
			SceneValue read;
			read_scene_value(*value, item_where(where, 1), read, r_fields.errors());
			r_values.emplace_back(name, std::move(read));
		}
	}
}

bool read_node(const JsonValue &p_value, const std::string &p_where, SceneNode &r_node, JsonErrors &r_errors) {
	const size_t before = r_errors.messages.size();
	r_node = SceneNode();
	JsonFields fields(p_value, p_where, r_errors);
	fields.optional("path", r_node.path);
	fields.optional("type", r_node.type);
	fields.optional("script", r_node.script);
	fields.optional("is_instance", r_node.is_instance);
	fields.optional("instance_script", r_node.instance_script);
	fields.optional("unique", r_node.unique);
	get_named_values(fields, "properties", r_node.properties);
	fields.optional("instance", r_node.instance);
	fields.finish();
	return r_errors.messages.size() == before;
}

bool read_connection(const JsonValue &p_value, const std::string &p_where, SceneConnection &r_connection, JsonErrors &r_errors) {
	const size_t before = r_errors.messages.size();
	r_connection = SceneConnection();
	JsonFields fields(p_value, p_where, r_errors);
	fields.optional("signal", r_connection.signal);
	fields.optional("source", r_connection.source);
	fields.optional("target", r_connection.target);
	fields.optional("method", r_connection.method);
	get_list(fields, "binds", r_connection.binds, read_scene_value);
	fields.optional("unbinds", r_connection.unbinds);
	fields.optional("file", r_connection.file);
	fields.finish();
	return r_errors.messages.size() == before;
}

bool read_place(const JsonValue &p_value, const std::string &p_where, ScenePlace &r_place, JsonErrors &r_errors) {
	const size_t before = r_errors.messages.size();
	r_place = ScenePlace();
	JsonFields fields(p_value, p_where, r_errors);
	fields.optional("resource", r_place.resource);
	fields.optional("index", r_place.index);
	fields.optional("key", r_place.key);
	fields.finish();
	return r_errors.messages.size() == before;
}

bool read_named_member(const JsonValue &p_value, const std::string &p_where, SceneNamedMember &r_member, JsonErrors &r_errors) {
	const size_t before = r_errors.messages.size();
	r_member = SceneNamedMember();
	JsonFields fields(p_value, p_where, r_errors);
	fields.optional("from", r_member.from);
	fields.optional("animation", r_member.animation);
	fields.optional("node", r_member.node);
	fields.optional("name", r_member.name);
	fields.optional("method", r_member.method);
	get_list(fields, "places", r_member.places, read_place);
	fields.finish();
	return r_errors.messages.size() == before;
}

bool read_scene_resource(const JsonValue &p_value, const std::string &p_where, SceneResource &r_resource, JsonErrors &r_errors) {
	const size_t before = r_errors.messages.size();
	r_resource = SceneResource();
	JsonFields fields(p_value, p_where, r_errors);
	fields.optional("path", r_resource.path);
	fields.optional("script", r_resource.script);
	get_named_values(fields, "properties", r_resource.properties);
	fields.optional("unread", r_resource.unread);
	fields.finish();
	return r_errors.messages.size() == before;
}

bool read_scene(const JsonValue &p_value, const std::string &p_where, Scene &r_scene, JsonErrors &r_errors) {
	const size_t before = r_errors.messages.size();
	r_scene = Scene();
	JsonFields fields(p_value, p_where, r_errors);
	fields.optional("path", r_scene.path);
	get_list(fields, "nodes", r_scene.nodes, read_node);
	get_list(fields, "connections", r_scene.connections, read_connection);
	fields.optional("base", r_scene.base);
	get_list(fields, "named_members", r_scene.named_members, read_named_member);
	get_list(fields, "resources", r_scene.resources, read_scene_resource);
	fields.finish();
	return r_errors.messages.size() == before;
}

bool read_foreign(const JsonValue &p_value, const std::string &p_where, ForeignClass &r_class, JsonErrors &r_errors) {
	const size_t before = r_errors.messages.size();
	r_class = ForeignClass();
	JsonFields fields(p_value, p_where, r_errors);
	fields.optional("name", r_class.name);
	fields.optional("native", r_class.native);
	fields.optional("base", r_class.base);
	fields.optional("members_known", r_class.members_known);
	get_list(fields, "properties", r_class.properties, read_property);
	get_list(fields, "methods", r_class.methods, read_method);
	get_list(fields, "signals", r_class.signals, read_method);
	get_list(fields, "constants", r_class.constants, read_property);
	fields.finish();
	return r_errors.messages.size() == before;
}

bool read_resource_info(const JsonValue &p_value, const std::string &p_where, ResourceInfo &r_info, JsonErrors &r_errors) {
	const size_t before = r_errors.messages.size();
	r_info = ResourceInfo();
	JsonFields fields(p_value, p_where, r_errors);
	fields.optional("type", r_info.type);
	fields.optional("script_class", r_info.script_class);
	fields.finish();
	return r_errors.messages.size() == before;
}

template <typename T>
void get_map(JsonFields &r_fields, const char *p_key, std::map<std::string, T> &r_map, bool (*p_read)(const JsonValue &, const std::string &, T &, JsonErrors &)) {
	const JsonValue *map = r_fields.optional(p_key, JsonKind::Object);
	if (!map) {
		return;
	}
	const std::string where = r_fields.where(p_key);
	for (const auto &[name, value] : map->object()) {
		p_read(value, entry_where(where, name), r_map[name], r_fields.errors());
	}
}

bool read_constant(const JsonValue &p_value, const std::string &p_where, std::pair<int64_t, Type> &r_constant, JsonErrors &r_errors) {
	const size_t before = r_errors.messages.size();
	r_constant = std::pair<int64_t, Type>();
	JsonFields fields(p_value, p_where, r_errors);
	fields.required("value", r_constant.first);
	get_type(fields, "type", r_constant.second);
	fields.finish();
	return r_errors.messages.size() == before;
}

bool read_enum(const JsonValue &p_value, const std::string &p_where, std::optional<Type> &r_enum, JsonErrors &r_errors) {
	r_enum.reset();
	if (p_value.is(JsonKind::Null)) {
		return true;
	}
	r_enum.emplace();
	return read_type(p_value, p_where, *r_enum, r_errors);
}

bool read_class(const JsonValue &p_value, const std::string &p_where, EngineFacts::Class &r_class, JsonErrors &r_errors) {
	const size_t before = r_errors.messages.size();
	r_class = EngineFacts::Class();
	JsonFields fields(p_value, p_where, r_errors);
	fields.optional("parent", r_class.parent);
	fields.optional("can_instantiate", r_class.can_instantiate);
	get_map(fields, "methods", r_class.methods, read_method);
	get_map(fields, "properties", r_class.properties, read_property);
	get_map(fields, "signals", r_class.signals, read_method);
	get_map(fields, "constants", r_class.constants, read_constant);
	get_map(fields, "enums", r_class.enums, read_enum);
	fields.finish();
	return r_errors.messages.size() == before;
}

// Files of a snapshot, by their paths relative to its directory.

std::string in_dir(const std::string &p_dir, const std::string &p_relative) {
	return p_dir + "/" + p_relative;
}

bool write_document(const std::string &p_dir, const std::string &p_relative, JsonWriter &r_writer, std::string &r_error) {
	return write_file(in_dir(p_dir, p_relative), r_writer.take(), r_error);
}

bool read_document(const std::string &p_dir, const std::string &p_relative, JsonValue &r_value, JsonErrors &r_errors) {
	const std::optional<std::string> text = read_file(in_dir(p_dir, p_relative));
	if (!text) {
		r_errors.add(p_relative, "cannot be read");
		return false;
	}
	std::string error;
	if (!parse_json(*text, r_value, error)) {
		r_errors.add(p_relative, error);
		return false;
	}
	return true;
}

// A document that maps keys to answers, member by member.
bool is_map(const JsonValue &p_value, const std::string &p_where, JsonErrors &r_errors) {
	if (!p_value.is(JsonKind::Object)) {
		r_errors.add(p_where, "is not an object");
		return false;
	}
	return true;
}

// Every map of the facts answers for exactly the keys of its domain.
template <typename Map>
void check_domain(const std::set<std::string> &p_domain, const Map &p_answers, const std::string &p_where, JsonErrors &r_errors) {
	for (const std::string &key : p_domain) {
		if (!p_answers.count(key)) {
			r_errors.add(p_where, "has no answer for \"" + key + "\", which the domain lists");
		}
	}
	for (const auto &answer : p_answers) {
		if (!p_domain.count(answer.first)) {
			r_errors.add(p_where, "answers for \"" + answer.first + "\", which the domain does not list");
		}
	}
}

const std::string PROJECT_API = std::string(PROJECT_API_DIR) + "/";
const std::string LISTS = PROJECT_API + "lists.json";
const std::string SCENES = PROJECT_API + "scenes.json";
const std::string RESOURCES = PROJECT_API + "resources.json";
const std::string DEPENDENCIES = PROJECT_API + "dependencies.json";
const std::string UIDS = PROJECT_API + "uids.json";
const std::string AUTOLOADS = PROJECT_API + "autoloads.json";
const std::string SOURCES = PROJECT_API + "sources.json";
const std::string FOREIGN = PROJECT_API + "foreign.json";
const std::string CLASSES = std::string(ENGINE_API_DIR) + "/classes.json";

} // namespace

bool write_project_facts(const compiler::ProjectApi &p_project, const ProjectDomain &p_domain, const std::string &p_dir, std::string &r_error) {
	const std::set<std::string> files(p_domain.files.begin(), p_domain.files.end());
	const std::set<std::string> embedded(p_domain.embedded_scenes.begin(), p_domain.embedded_scenes.end());
	const std::set<std::string> scripts(p_domain.scripts.begin(), p_domain.scripts.end());
	const std::set<std::string> foreign(p_domain.foreign_scripts.begin(), p_domain.foreign_scripts.end());
	const std::set<std::string> uids(p_domain.uids.begin(), p_domain.uids.end());
	const std::set<std::string> autoloads(p_domain.autoloads.begin(), p_domain.autoloads.end());

	JsonWriter writer;
	writer.begin_object();
	put_texts(writer, "scene_paths", p_project.scene_paths());
	put_text(writer, "main_scene", p_project.main_scene());
	const std::map<std::string, std::string> global_classes = p_project.global_class_paths();
	if (!global_classes.empty()) {
		writer.key("global_class_paths");
		writer.begin_object();
		for (const auto &[name, path] : global_classes) {
			writer.key(name);
			writer.string(path);
		}
		writer.end_object();
	}
	put_texts(writer, "autoload_names", p_project.autoload_names());
	put_texts(writer, "resource_files", p_project.resource_files());
	put_texts(writer, "input_actions", p_project.input_actions());
	put_texts(writer, "script_paths", p_project.script_paths());
	writer.key("domain");
	writer.begin_object();
	put_texts(writer, "files", files);
	put_texts(writer, "embedded_scenes", embedded);
	put_texts(writer, "scripts", scripts);
	put_texts(writer, "foreign_scripts", foreign);
	put_texts(writer, "uids", uids);
	put_texts(writer, "autoloads", autoloads);
	writer.end_object();
	writer.end_object();
	if (!write_document(p_dir, LISTS, writer, r_error)) {
		return false;
	}

	std::set<std::string> scene_keys = files;
	scene_keys.insert(embedded.begin(), embedded.end());
	writer.begin_object();
	size_t count = 0;
	for (const std::string &path : scene_keys) {
		writer.key(path);
		const std::optional<Scene> scene = p_project.scene(path);
		if (!scene) {
			writer.null();
			continue;
		}
		const std::string name = PROJECT_API + "scenes/" + std::to_string(count++) + ".json";
		writer.string(name);
		JsonWriter one;
		write_scene(one, *scene);
		if (!write_document(p_dir, name, one, r_error)) {
			return false;
		}
	}
	writer.end_object();
	if (!write_document(p_dir, SCENES, writer, r_error)) {
		return false;
	}

	writer.begin_object();
	for (const std::string &path : files) {
		writer.key(path);
		const std::optional<ResourceInfo> resource = p_project.resource(path);
		if (resource) {
			write_resource_info(writer, *resource);
		} else {
			writer.null();
		}
	}
	writer.end_object();
	if (!write_document(p_dir, RESOURCES, writer, r_error)) {
		return false;
	}

	writer.begin_object();
	for (const std::string &path : files) {
		writer.key(path);
		writer.begin_array();
		for (const std::string &dependency : p_project.dependencies(path)) {
			writer.string(dependency);
		}
		writer.end_array();
	}
	writer.end_object();
	if (!write_document(p_dir, DEPENDENCIES, writer, r_error)) {
		return false;
	}

	writer.begin_object();
	for (const std::string &uid : uids) {
		writer.key(uid);
		writer.string(p_project.uid_path(uid));
	}
	writer.end_object();
	if (!write_document(p_dir, UIDS, writer, r_error)) {
		return false;
	}

	writer.begin_object();
	for (const std::string &name : autoloads) {
		writer.key(name);
		writer.string(p_project.autoload_path(name));
	}
	writer.end_object();
	if (!write_document(p_dir, AUTOLOADS, writer, r_error)) {
		return false;
	}

	writer.begin_object();
	count = 0;
	for (const std::string &path : scripts) {
		writer.key(path);
		const std::optional<std::string> source = p_project.script_source(path);
		if (!source) {
			writer.null();
			continue;
		}
		const std::string name = PROJECT_API + "sources/" + std::to_string(count++) + ".txt";
		writer.string(name);
		if (!write_file(in_dir(p_dir, name), *source, r_error)) {
			return false;
		}
	}
	writer.end_object();
	if (!write_document(p_dir, SOURCES, writer, r_error)) {
		return false;
	}

	// `plain` for each script, `members` for each of another language; an
	// answer of none is null.
	std::set<std::string> foreign_keys = scripts;
	foreign_keys.insert(foreign.begin(), foreign.end());
	writer.begin_object();
	for (const std::string &path : foreign_keys) {
		writer.key(path);
		writer.begin_object();
		for (const bool members : { false, true }) {
			if (!(members ? foreign : scripts).count(path)) {
				continue;
			}
			writer.key(members ? "members" : "plain");
			const std::optional<ForeignClass> answer = p_project.foreign_class(path, members);
			if (answer) {
				write_foreign(writer, *answer);
			} else {
				writer.null();
			}
		}
		writer.end_object();
	}
	writer.end_object();
	return write_document(p_dir, FOREIGN, writer, r_error);
}

bool write_engine_facts(const compiler::EngineApi &p_engine, const EngineDomain &p_domain, const std::string &p_dir, std::string &r_error) {
	JsonWriter writer;
	writer.begin_object();
	std::set<std::string> singletons;
	for (const std::string &name : p_domain.singletons) {
		if (p_engine.is_singleton(name)) {
			singletons.insert(name);
		}
	}
	put_texts(writer, "singletons", singletons);
	if (!p_domain.classes.empty()) {
		writer.key("classes");
		writer.begin_object();
		for (const auto &[name, own] : p_domain.classes) {
			EngineFacts::Class answers;
			answers.parent = p_engine.parent_class(name);
			answers.can_instantiate = p_engine.can_instantiate(name);
			// A name that EngineApi gives no answer for here is left out; the
			// replay then walks on to the parent, as EngineApi does.
			for (const std::string &member : own.methods) {
				if (const std::optional<EngineMethod> method = p_engine.find_method(name, member)) {
					answers.methods.emplace(member, *method);
				}
			}
			for (const std::string &member : own.properties) {
				if (const std::optional<EngineProperty> property = p_engine.find_property(name, member)) {
					answers.properties.emplace(member, *property);
				}
			}
			for (const std::string &member : own.signals) {
				if (const std::optional<EngineMethod> signal = p_engine.find_signal(name, member)) {
					answers.signals.emplace(member, *signal);
				}
			}
			for (const std::string &member : own.constants) {
				if (const std::optional<int64_t> value = p_engine.find_constant(name, member)) {
					answers.constants.emplace(member, std::pair<int64_t, Type>(*value, p_engine.constant_type(name, member)));
				}
			}
			for (const std::string &member : own.enums) {
				answers.enums.emplace(member, p_engine.find_enum(name, member));
			}
			writer.key(name);
			write_class(writer, answers);
		}
		writer.end_object();
	}
	writer.end_object();
	return write_document(p_dir, CLASSES, writer, r_error);
}

bool read_project_facts(const std::string &p_dir, ProjectFacts &r_facts, JsonErrors &r_errors) {
	const size_t before = r_errors.messages.size();
	r_facts = ProjectFacts();
	JsonValue document;
	if (!read_document(p_dir, LISTS, document, r_errors)) {
		return false;
	}
	std::set<std::string> embedded;
	std::set<std::string> scripts;
	std::set<std::string> foreign;
	std::set<std::string> uids;
	std::set<std::string> autoloads;
	{
		JsonFields fields(document, LISTS, r_errors);
		get_texts(fields, "scene_paths", r_facts.scene_paths);
		fields.optional("main_scene", r_facts.main_scene);
		if (const JsonValue *classes = fields.optional("global_class_paths", JsonKind::Object)) {
			for (const auto &[name, path] : classes->object()) {
				if (path.is(JsonKind::String)) {
					r_facts.global_class_paths[name] = path.string();
				} else {
					r_errors.add(entry_where(fields.where("global_class_paths"), name), "is not a string");
				}
			}
		}
		get_texts(fields, "autoload_names", r_facts.autoload_names);
		get_texts(fields, "resource_files", r_facts.resource_files);
		get_texts(fields, "input_actions", r_facts.input_actions);
		get_texts(fields, "script_paths", r_facts.script_paths);
		if (const JsonValue *domain = fields.required("domain", JsonKind::Object)) {
			JsonFields domain_fields(*domain, fields.where("domain"), r_errors);
			get_texts(domain_fields, "files", r_facts.files);
			get_texts(domain_fields, "embedded_scenes", embedded);
			get_texts(domain_fields, "scripts", scripts);
			get_texts(domain_fields, "foreign_scripts", foreign);
			get_texts(domain_fields, "uids", uids);
			get_texts(domain_fields, "autoloads", autoloads);
			domain_fields.finish();
		}
		fields.finish();
	}

	if (read_document(p_dir, SCENES, document, r_errors) && is_map(document, SCENES, r_errors)) {
		for (const auto &[path, file] : document.object()) {
			std::optional<Scene> &answer = r_facts.scenes[path];
			if (file.is(JsonKind::Null)) {
				continue;
			}
			JsonValue scene;
			if (!file.is(JsonKind::String)) {
				r_errors.add(entry_where(SCENES, path), "is neither null nor the name of a file");
			} else if (read_document(p_dir, file.string(), scene, r_errors)) {
				answer.emplace();
				read_scene(scene, file.string(), *answer, r_errors);
			}
		}
		std::set<std::string> scene_keys = r_facts.files;
		scene_keys.insert(embedded.begin(), embedded.end());
		check_domain(scene_keys, r_facts.scenes, SCENES, r_errors);
	}

	if (read_document(p_dir, RESOURCES, document, r_errors) && is_map(document, RESOURCES, r_errors)) {
		for (const auto &[path, info] : document.object()) {
			std::optional<ResourceInfo> &answer = r_facts.resources[path];
			if (!info.is(JsonKind::Null)) {
				answer.emplace();
				read_resource_info(info, entry_where(RESOURCES, path), *answer, r_errors);
			}
		}
		check_domain(r_facts.files, r_facts.resources, RESOURCES, r_errors);
	}

	if (read_document(p_dir, DEPENDENCIES, document, r_errors) && is_map(document, DEPENDENCIES, r_errors)) {
		for (const auto &[path, list] : document.object()) {
			std::vector<std::string> &answer = r_facts.dependencies[path];
			const std::string where = entry_where(DEPENDENCIES, path);
			if (!list.is(JsonKind::Array)) {
				r_errors.add(where, "is not an array");
				continue;
			}
			for (size_t i = 0; i < list.array().size(); i++) {
				if (list.array()[i].is(JsonKind::String)) {
					answer.push_back(list.array()[i].string());
				} else {
					r_errors.add(item_where(where, i), "is not a string");
				}
			}
		}
		check_domain(r_facts.files, r_facts.dependencies, DEPENDENCIES, r_errors);
	}

	// Maps of names to paths.
	const auto read_paths = [&](const std::string &p_file, std::map<std::string, std::string> &r_answers, const std::set<std::string> &p_domain) {
		if (!read_document(p_dir, p_file, document, r_errors) || !is_map(document, p_file, r_errors)) {
			return;
		}
		for (const auto &[key, path] : document.object()) {
			if (path.is(JsonKind::String)) {
				r_answers[key] = path.string();
			} else {
				r_errors.add(entry_where(p_file, key), "is not a string");
			}
		}
		check_domain(p_domain, r_answers, p_file, r_errors);
	};
	read_paths(UIDS, r_facts.uid_paths, uids);
	read_paths(AUTOLOADS, r_facts.autoload_paths, autoloads);

	if (read_document(p_dir, SOURCES, document, r_errors) && is_map(document, SOURCES, r_errors)) {
		for (const auto &[path, file] : document.object()) {
			std::optional<std::string> &answer = r_facts.sources[path];
			if (file.is(JsonKind::Null)) {
				continue;
			}
			if (!file.is(JsonKind::String)) {
				r_errors.add(entry_where(SOURCES, path), "is neither null nor the name of a file");
				continue;
			}
			answer = read_file(in_dir(p_dir, file.string()));
			if (!answer) {
				r_errors.add(file.string(), "cannot be read");
			}
		}
		check_domain(scripts, r_facts.sources, SOURCES, r_errors);
	}

	if (read_document(p_dir, FOREIGN, document, r_errors) && is_map(document, FOREIGN, r_errors)) {
		for (const auto &[path, entry] : document.object()) {
			JsonFields fields(entry, entry_where(FOREIGN, path), r_errors);
			for (const bool members : { false, true }) {
				const char *key = members ? "members" : "plain";
				// Absent: not asked; null: asked, and no such class.
				const bool asked = entry.find(key) != nullptr;
				const JsonValue *answer = fields.optional(key, JsonKind::Object);
				if (!asked) {
					continue;
				}
				std::optional<ForeignClass> &read = (members ? r_facts.foreign_members : r_facts.foreign_plain)[path];
				if (answer) {
					read.emplace();
					read_foreign(*answer, fields.where(key), *read, r_errors);
				}
			}
			fields.finish();
		}
		check_domain(scripts, r_facts.foreign_plain, FOREIGN + ": plain", r_errors);
		check_domain(foreign, r_facts.foreign_members, FOREIGN + ": members", r_errors);
	}
	return r_errors.messages.size() == before;
}

bool read_engine_facts(const std::string &p_dir, EngineFacts &r_facts, JsonErrors &r_errors) {
	const size_t before = r_errors.messages.size();
	r_facts = EngineFacts();
	JsonValue document;
	if (!read_document(p_dir, CLASSES, document, r_errors)) {
		return false;
	}
	JsonFields fields(document, CLASSES, r_errors);
	get_texts(fields, "singletons", r_facts.singletons);
	get_map(fields, "classes", r_facts.classes, read_class);
	fields.finish();
	return r_errors.messages.size() == before;
}

void write_value(JsonWriter &r_writer, const Type &p_type) {
	write_type(r_writer, p_type);
}

void write_value(JsonWriter &r_writer, const EngineMethod &p_method) {
	write_method(r_writer, p_method);
}

void write_value(JsonWriter &r_writer, const EngineProperty &p_property) {
	write_property(r_writer, p_property);
}

void write_value(JsonWriter &r_writer, const Scene &p_scene) {
	write_scene(r_writer, p_scene);
}

void write_value(JsonWriter &r_writer, const ForeignClass &p_class) {
	write_foreign(r_writer, p_class);
}

void write_value(JsonWriter &r_writer, const ResourceInfo &p_info) {
	write_resource_info(r_writer, p_info);
}

bool read_value(const JsonValue &p_value, const std::string &p_where, Type &r_type, JsonErrors &r_errors) {
	return read_type(p_value, p_where, r_type, r_errors);
}

bool read_value(const JsonValue &p_value, const std::string &p_where, EngineMethod &r_method, JsonErrors &r_errors) {
	return read_method(p_value, p_where, r_method, r_errors);
}

bool read_value(const JsonValue &p_value, const std::string &p_where, EngineProperty &r_property, JsonErrors &r_errors) {
	return read_property(p_value, p_where, r_property, r_errors);
}

bool read_value(const JsonValue &p_value, const std::string &p_where, Scene &r_scene, JsonErrors &r_errors) {
	return read_scene(p_value, p_where, r_scene, r_errors);
}

bool read_value(const JsonValue &p_value, const std::string &p_where, ForeignClass &r_class, JsonErrors &r_errors) {
	return read_foreign(p_value, p_where, r_class, r_errors);
}

bool read_value(const JsonValue &p_value, const std::string &p_where, ResourceInfo &r_info, JsonErrors &r_errors) {
	return read_resource_info(p_value, p_where, r_info, r_errors);
}

} // namespace petrichor::snapshot_io
