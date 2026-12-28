#include "compiler/engine/host_facts.h"

#include "compiler/builtin_api.h"
#include "compiler/engine/foreign_scripts.h"
#include "compiler/engine/written_value.h"
#include "compiler/syntax/cst.h"
#include "ops/bindings.h"

#include <algorithm>
#include <charconv>
#include <iterator>
#include <string>
#include <string_view>
#include <unordered_map>

namespace petrichor::compiler::engine {

namespace wire = front::wire;
using front::Answer;
using front::Missing;
using front::wire::NameId;
using front::wire::View;

namespace {

// PropertyInfo as ClassDB gives it (extension_api-4-8.json, PropertyUsageFlags and
// PropertyHint).
constexpr uint32_t USAGE_CLASS_IS_ENUM = 1 << 16;
constexpr uint32_t USAGE_NIL_IS_VARIANT = 1 << 17;
constexpr uint32_t USAGE_ARRAY = 1 << 18; // Without a type, a row of the inspector alone.
constexpr uint32_t HINT_ARRAY_TYPE = 31;
constexpr uint32_t HINT_DICTIONARY_TYPE = 38;

// ClassDB also has members that the engine keeps to itself or to the inspector. Its
// documentation and extension_api.json leave them out by these rules
// (core/extension/extension_api_dump.cpp:1096-1240 at 6b1d992), so nobody could know that
// a name is taken. A method that a script declares for the engine to call begins with `_`
// too, and is not hidden.
bool is_hidden(std::string_view p_name) {
	return p_name.substr(0, 1) == "_" || p_name.find('/') != std::string_view::npos;
}

// The engine's value types by the number of their Variant::Type.
struct ValueType {
	const char *name;
	std::optional<wire::Builtin> type;
};
const ValueType VALUE_TYPES[] = {
	{ "Nil", std::nullopt },
	{ "bool", wire::Builtin::Bool },
	{ "int", wire::Builtin::Int },
	{ "float", wire::Builtin::Float },
	{ "String", wire::Builtin::String },
	{ "Vector2", wire::Builtin::Vector2 },
	{ "Vector2i", wire::Builtin::Vector2i },
	{ "Rect2", wire::Builtin::Rect2 },
	{ "Rect2i", wire::Builtin::Rect2i },
	{ "Vector3", wire::Builtin::Vector3 },
	{ "Vector3i", wire::Builtin::Vector3i },
	{ "Transform2D", wire::Builtin::Transform2D },
	{ "Vector4", wire::Builtin::Vector4 },
	{ "Vector4i", wire::Builtin::Vector4i },
	{ "Plane", wire::Builtin::Plane },
	{ "Quaternion", wire::Builtin::Quaternion },
	{ "AABB", wire::Builtin::Aabb },
	{ "Basis", wire::Builtin::Basis },
	{ "Transform3D", wire::Builtin::Transform3D },
	{ "Projection", wire::Builtin::Projection },
	{ "Color", wire::Builtin::Color },
	{ "StringName", wire::Builtin::StringName },
	{ "NodePath", wire::Builtin::NodePath },
	{ "RID", wire::Builtin::Rid },
	{ "Object", std::nullopt },
	{ "Callable", wire::Builtin::BareCallable },
	{ "Signal", wire::Builtin::BareSignal },
	{ "Dictionary", wire::Builtin::BareDict },
	{ "Array", wire::Builtin::BareArray },
	{ "PackedByteArray", wire::Builtin::PackedByteArray },
	{ "PackedInt32Array", wire::Builtin::PackedInt32Array },
	{ "PackedInt64Array", wire::Builtin::PackedInt64Array },
	{ "PackedFloat32Array", wire::Builtin::PackedFloat32Array },
	{ "PackedFloat64Array", wire::Builtin::PackedFloat64Array },
	{ "PackedStringArray", wire::Builtin::PackedStringArray },
	{ "PackedVector2Array", wire::Builtin::PackedVector2Array },
	{ "PackedVector3Array", wire::Builtin::PackedVector3Array },
	{ "PackedColorArray", wire::Builtin::PackedColorArray },
	{ "PackedVector4Array", wire::Builtin::PackedVector4Array },
};
constexpr uint8_t INT = 2;
constexpr uint8_t OBJECT = 24;

} // namespace

std::optional<wire::Builtin> value_type(std::string_view p_name) {
	for (const ValueType &type : VALUE_TYPES) {
		if (p_name == type.name) {
			return type.type;
		}
	}
	return std::nullopt;
}

namespace {

const char *name_of(wire::Builtin p_type) {
	for (const ValueType &type : VALUE_TYPES) {
		if (type.type == p_type) {
			return type.name;
		}
	}
	return "";
}

// HostBuiltin.single: what the engine makes of its `real_t`, and Color.
bool is_single(wire::Builtin p_type) {
	switch (p_type) {
		case wire::Builtin::Color:
			return true;
		case wire::Builtin::Vector2:
		case wire::Builtin::Vector3:
		case wire::Builtin::Vector4:
		case wire::Builtin::Rect2:
		case wire::Builtin::Transform2D:
		case wire::Builtin::Transform3D:
		case wire::Builtin::Plane:
		case wire::Builtin::Quaternion:
		case wire::Builtin::Aabb:
		case wire::Builtin::Basis:
		case wire::Builtin::Projection:
			return !builtin::DOUBLE_PRECISION;
		default:
			return false;
	}
}

// By the numbers of syntax::BinaryOp and UnaryOp, which are those of a question.
const char *const BINARY_OPERATORS[] = { "or", "and", "in", nullptr, "==", "!=", "<", "<=", ">", ">=", "|", "^", "&", "<<", ">>", "+", "-", "*", "/", "%", "**" };
static_assert(std::size(BINARY_OPERATORS) == size_t(syntax::BinaryOp::Power) + 1);
const char *const UNARY_OPERATORS[] = { "unary-", "unary+", "~", "not" };
static_assert(std::size(UNARY_OPERATORS) == size_t(syntax::UnaryOp::Not) + 1);

std::optional<wire::IntRange> range_of(const snapshot::EngineMethod &p_method, uint32_t p_index) {
	const auto range = ops::param_int_range(p_method.owner, p_method.name, p_index);
	return range ? std::optional<wire::IntRange>(wire::IntRange(uint32_t(*range))) : std::nullopt;
}
static_assert(uint32_t(ops::IntRange::INT8) == uint32_t(wire::IntRange::Int8) && uint32_t(ops::IntRange::UINT4) == uint32_t(wire::IntRange::Uint4));

wire::NameKind kind_of(builtin::MemberName::Kind p_kind) {
	switch (p_kind) {
		case builtin::MemberName::Kind::Method:
			return wire::NameKind::Method;
		case builtin::MemberName::Kind::Property:
			return wire::NameKind::Property;
		case builtin::MemberName::Kind::Signal:
			return wire::NameKind::Signal;
	}
	return wire::NameKind::Method;
}

View value_of(wire::Builtin p_type) {
	return View{ View::Builtin{ p_type } };
}

wire::HostMember number_member(const View &p_type, std::optional<int64_t> p_number) {
	std::optional<wire::ConstVal> value;
	if (p_number) {
		value = wire::ConstVal{ wire::ConstVal::Int{ *p_number } };
	}
	return wire::HostMember{ wire::HostMember::Const{ p_type, value } };
}

// `A.B` in two. Without a dot the first is empty.
std::pair<std::string_view, std::string_view> split(std::string_view p_name) {
	const size_t dot = p_name.find('.');
	return dot == std::string_view::npos ? std::make_pair(std::string_view(), p_name) : std::make_pair(p_name.substr(0, dot), p_name.substr(dot + 1));
}

constexpr NameId NO_OWNER = 0xFFFFFFFFu;

uint64_t enum_key(NameId p_owner, NameId p_name) {
	return uint64_t(p_owner) << 32 | p_name;
}

using Members = std::unordered_map<NameId, wire::HostMember>;

} // namespace

// What a state has of the engine. The tables follow from the engine alone, so states
// share them until an extension comes or goes.
struct HostFacts::Data {
	struct Class {
		wire::HostClass entry;
		Members members;
	};
	struct Value {
		wire::HostBuiltin entry;
		Members members;
	};
	struct Tables {
		std::unordered_map<NameId, Class> classes;
		std::unordered_map<uint32_t, Value> values; // By wire::Builtin.
		std::unordered_map<uint64_t, wire::HostEnum> enums; // By enum_key().
		std::unordered_map<NameId, wire::Global> globals;
	};

	base::ProjectTables *tables = nullptr;
	std::shared_ptr<const snapshot::Snapshot> snapshot;
	const snapshot::InputStore *inputs = nullptr;
	std::shared_ptr<const Tables> engine;
	uint64_t since_engine = 1;
	std::unique_ptr<const ForeignScripts> foreign;

	static std::shared_ptr<const Tables> tables_of(base::NameTable &p_names, const snapshot::EngineApiTable &p_engine);

	const Class *find(const wire::ClassRef &p_class) const {
		const wire::ClassRef::Engine *name = p_class.if_is<wire::ClassRef::Engine>();
		const auto found = name ? engine->classes.find(name->name) : engine->classes.end();
		return found == engine->classes.end() ? nullptr : &found->second;
	}
	class Reading;
	struct Chain;
};

// Turns what the engine says of itself into the language's types.
class HostFacts::Data::Reading {
public:
	// `p_named` are the classes of scripts that a type can name, or null.
	Reading(base::NameTable &p_names, const snapshot::EngineApiTable &p_engine, const ForeignScripts::Named *p_named = nullptr) :
			names_(p_names), engine_(p_engine), named_(p_named) {}

	NameId id(std::string_view p_text) const { return names_.intern(p_text).index(); }
	wire::ClassRef engine_class(std::string_view p_name) const { return wire::ClassRef{ wire::ClassRef::Engine{ id(p_name) } }; }

	// A type as the extension API writes it, such as `float`, `Node`,
	// `enum::Node.ProcessMode` or `typedarray::Node`. An object can be null if
	// `p_nullable`. What the language has no type for, such as a pointer, is a Variant.
	View written(std::string_view p_type, bool p_nullable) const {
		if (p_type.empty()) {
			return View{ View::Void{} };
		}
		const size_t colons = p_type.find("::");
		if (colons != std::string_view::npos) {
			const std::string_view kind = p_type.substr(0, colons);
			const std::string_view rest = p_type.substr(colons + 2);
			if (kind == "enum") {
				return enum_type(rest);
			}
			if (kind == "typedarray") {
				return array_of(rest);
			}
			return kind == "typeddictionary" ? dictionary_of(rest) : value_of(wire::Builtin::Int);
		}
		if (const std::optional<wire::Builtin> type = value_type(p_type)) {
			return value_of(*type);
		}
		wire::ClassRef cls = engine_class(p_type);
		if (!engine_.find_class(p_type)) {
			const auto script = named_ ? named_->find(id(p_type)) : ForeignScripts::Named::const_iterator();
			if (!named_ || script == named_->end()) {
				return View{ View::Variant{} };
			}
			cls = script->second;
		}
		View object{ View::Cls{ std::move(cls), {} } };
		return p_nullable ? View{ View::Option{ wire::Box<View>(std::move(object)) } } : object;
	}

	// The same from a PropertyInfo.
	View reported(const snapshot::EngineType &p_type, bool p_result, bool p_nullable) const {
		if (p_type.variant == 0) {
			return p_result && !(p_type.usage & USAGE_NIL_IS_VARIANT) ? View{ View::Void{} } : View{ View::Variant{} };
		}
		if (p_type.variant == OBJECT) {
			return written(p_type.class_name.empty() ? std::string_view("Object") : std::string_view(p_type.class_name), p_nullable);
		}
		if (p_type.variant == INT && (p_type.usage & USAGE_CLASS_IS_ENUM) && !p_type.class_name.empty()) {
			return enum_type(p_type.class_name);
		}
		if (p_type.hint == HINT_ARRAY_TYPE && !p_type.hint_string.empty()) {
			return array_of(p_type.hint_string);
		}
		if (p_type.hint == HINT_DICTIONARY_TYPE && !p_type.hint_string.empty()) {
			return dictionary_of(p_type.hint_string);
		}
		return numbered(p_type.variant);
	}

	// A constant or parameter default written in the extension API.
	wire::ConstVal value_in(std::string_view p_text, const View &p_type) const {
		const WrittenTypes types{
			[this](std::string_view p_name) { return written(p_name, false); },
			[](wire::Builtin p_builtin) { return is_single(p_builtin) || p_builtin == wire::Builtin::PackedFloat32Array; },
		};
		return written_value(p_text, p_type, types);
	}

	View enum_type(std::string_view p_name) const {
		const auto [owner, name] = split(p_name);
		const snapshot::EngineClass *cls = owner.empty() ? nullptr : engine_.find_class(owner);
		bool known = !cls && builtin::find_enum(p_name);
		if (cls) {
			for (const snapshot::EngineEnum &found : cls->enums) {
				known = known || (found.name == name && !found.is_bitfield);
			}
		}
		if (!known) {
			return value_of(wire::Builtin::Int);
		}
		return View{ View::Enum{ wire::EnumRef{ wire::EnumRef::Engine{ owner.empty() ? std::nullopt : std::optional<NameId>(id(owner)), id(name) } }, {} } };
	}

	wire::HostEnum enum_entry(bool p_bitfield, const std::vector<std::pair<std::string_view, int64_t>> &p_cases) const {
		wire::HostEnum result;
		result.bitfield = p_bitfield;
		// An engine enum is open. Its integer range contains zero even
		// when none of its named constants have that value (§2.2.3).
		result.has_zero = true;
		for (const auto &[name, value] : p_cases) {
			result.cases.emplace_back(id(name), value);
		}
		return result;
	}

	// Of a value type, or outside every class.
	wire::HostFunc function(const builtin::Argument *p_arguments, uint32_t p_count, std::string_view p_result, uint32_t p_hash, bool p_vararg, bool p_static, bool p_changes = false) const {
		wire::HostFunc made;
		for (uint32_t i = 0; i < p_count; i++) {
			View type = written(p_arguments[i].type, false);
			std::optional<wire::ConstVal> given = p_arguments[i].has_default ? std::optional<wire::ConstVal>(value_in(p_arguments[i].default_value, type)) : std::nullopt;
			made.params.push_back({ id(p_arguments[i].name), std::move(type), std::move(given), std::nullopt });
		}
		if (p_vararg) {
			made.rest = View{ View::Variant{} };
		}
		made.result = written(p_result, true);
		made.static_ = p_static;
		made.changes = p_changes;
		made.hash = p_hash;
		return made;
	}

	// Of an object that the engine hands over, null is possible unless the engine or
	// binding_metadata.txt says that it is not: a result, and a parameter of a method that
	// the engine calls. An object that a script hands over is never null, unless something
	// shows that the engine takes it: a default that is null, or that the method sets a
	// property which can be null (docs/spec 06 §6.2 point 2).
	wire::HostFunc method(const snapshot::EngineMethod &p_method, bool p_sets_nullable) const {
		wire::HostFunc made;
		const size_t count = p_method.params.size();
		const size_t first_default = count - std::min<size_t>(p_method.default_count, count);
		for (size_t i = 0; i < count; i++) {
			const snapshot::EngineParam &param = p_method.params[i];
			const bool takes_null = p_method.is_virtual || param.default_value == "null" || (p_sets_nullable && i + 1 == count);
			const bool nullable = takes_null && !builtin::param_non_null(p_method.owner, p_method.name, uint32_t(i));
			View type = reported(param.type, false, nullable);
			std::optional<wire::ConstVal> given = i >= first_default ? std::optional<wire::ConstVal>(value_in(param.default_value, type)) : std::nullopt;
			made.params.push_back({ id(param.name), std::move(type), std::move(given), range_of(p_method, uint32_t(i)) });
		}
		if (p_method.is_vararg) {
			made.rest = View{ View::Variant{} };
		}
		made.result = reported(p_method.return_type, true, !p_method.is_virtual && !builtin::returns_non_null(p_method.owner, p_method.name));
		made.static_ = p_method.is_static;
		made.virtual_ = p_method.is_virtual;
		made.hash = p_method.hash;
		if (const int filter = builtin::class_filter_param(p_method.owner, p_method.name); filter >= 0) {
			made.filter = uint32_t(filter);
		}
		if (const char *getter = ops::error_getter(p_method.owner + "." + p_method.name)) {
			made.error = id(getter);
		}
		if (const std::optional<builtin::MemberName> name = builtin::member_name_param(p_method.owner, p_method.name)) {
			const auto index = [](int p_index) { return p_index >= 0 ? std::optional<uint32_t>(uint32_t(p_index)) : std::nullopt; };
			wire::NameArg argument;
			argument.index = name->index;
			argument.target = index(name->target);
			argument.kind = kind_of(name->kind);
			argument.query = name->query;
			argument.path = name->path;
			argument.value = index(name->value);
			made.names.push_back(argument);
		}
		return made;
	}

	View signal(const snapshot::EngineSignal &p_signal) const {
		View::Signal made;
		std::vector<NameId> names;
		for (size_t i = 0; i < p_signal.params.size(); i++) {
			made.params.push_back(reported(p_signal.params[i].type, false, builtin::signal_param_nullable(p_signal.owner, p_signal.name, uint32_t(i))));
			names.push_back(id(p_signal.params[i].name));
		}
		if (!names.empty()) {
			made.names = std::move(names);
		}
		return View{ std::move(made) };
	}

	// Of a script of another language, whose objects can always be null (docs/spec 07 §7.3.1).
	wire::HostFunc method(const snapshot::ForeignMethod &p_method) const {
		wire::HostFunc made;
		for (const snapshot::ForeignParam &param : p_method.params) {
			made.params.push_back({ id(param.name), reported(param.type, false, true), param.has_default ? std::optional<wire::ConstVal>(wire::ConstVal{ wire::ConstVal::Later{} }) : std::nullopt, std::nullopt });
		}
		if (p_method.is_vararg) {
			made.rest = View{ View::Variant{} };
		}
		made.result = reported(p_method.return_type, true, true);
		made.static_ = p_method.is_static;
		return made;
	}

	// The member that the script itself declares.
	std::optional<wire::HostMember> member(const snapshot::ForeignMembers &p_members, std::string_view p_name) const {
		const auto find = [&](const auto &p_list) {
			const auto found = std::find_if(p_list.begin(), p_list.end(), [&](const auto &p_member) { return p_member.name == p_name; });
			return found == p_list.end() ? nullptr : &*found;
		};
		if (const snapshot::ForeignMethod *found = find(p_members.methods)) {
			return wire::HostMember{ wire::HostMember::Method{ method(*found) } };
		}
		if (const snapshot::ForeignProperty *found = find(p_members.properties)) {
			const View type = reported(found->type, false, true);
			return wire::HostMember{ wire::HostMember::Prop{ type, type, std::nullopt, std::nullopt, std::nullopt } };
		}
		if (find(p_members.signals)) {
			return wire::HostMember{ wire::HostMember::Signal{ value_of(wire::Builtin::BareSignal) } };
		}
		if (const snapshot::ForeignConstant *found = find(p_members.constants)) {
			return number_member(reported(found->type, false, false), found->number);
		}
		return std::nullopt;
	}

	Class cls(const snapshot::EngineClass &p_class, std::unordered_map<uint64_t, wire::HostEnum> &r_enums) const;
	Value value(const char *p_name) const;

private:
	View numbered(uint32_t p_variant) const {
		if (p_variant == OBJECT) {
			return written("Object", false);
		}
		return p_variant < std::size(VALUE_TYPES) && VALUE_TYPES[p_variant].type ? value_of(*VALUE_TYPES[p_variant].type) : View{ View::Variant{} };
	}
	// `Node`, `int`, or `24/17:Texture2D`: the number of a type, its hint, and after the
	// colon the class.
	View element(std::string_view p_type) const {
		const size_t colon = p_type.find(':');
		if (colon == std::string_view::npos) {
			return written(p_type, false);
		}
		uint32_t variant = 0;
		std::from_chars(p_type.data(), p_type.data() + p_type.size(), variant);
		return variant == OBJECT ? written(p_type.substr(colon + 1), false) : numbered(variant);
	}
	View array_of(std::string_view p_element) const { return View{ View::Array{ wire::Box<View>(element(p_element)) } }; }
	View dictionary_of(std::string_view p_types) const {
		const size_t middle = p_types.find(';');
		if (middle == std::string_view::npos) {
			return value_of(wire::Builtin::BareDict);
		}
		return View{ View::Dict{ wire::Box<View>(element(p_types.substr(0, middle))), wire::Box<View>(element(p_types.substr(middle + 1))) } };
	}
	std::optional<wire::HostAccessor> accessor(const snapshot::EngineMethod *p_method) const {
		if (!p_method || p_method->is_static || p_method->is_vararg || p_method->is_virtual) {
			return std::nullopt;
		}
		wire::HostAccessor result;
		result.name = id(p_method->name);
		for (uint32_t i = 0; i < p_method->params.size(); i++) {
			result.ranges.push_back(range_of(*p_method, i));
		}
		return result;
	}

	const snapshot::EngineMethod *find_method(const snapshot::EngineClass &p_class, std::string_view p_name) const {
		for (const snapshot::EngineClass *cls = p_name.empty() ? nullptr : &p_class; cls; cls = engine_.find_class(cls->parent)) {
			for (const snapshot::EngineMethod &method : cls->methods) {
				if (method.name == p_name) {
					return &method;
				}
			}
		}
		return nullptr;
	}

	base::NameTable &names_;
	const snapshot::EngineApiTable &engine_;
	const ForeignScripts::Named *named_;
};

// The scripts from a class up, as the loaded scripts name each other. It ends at a class of
// the engine, or where the scripts lead back to one that it has seen.
struct HostFacts::Data::Chain {
	const Data &data;
	std::vector<uint32_t> seen;

	// The members of the script `p_at`, or what has to be fetched for them.
	Answer<std::shared_ptr<const snapshot::ForeignMembers>> members(const wire::ClassRef &p_at) {
		const base::FileId file = data.tables->paths.at(p_at.if_is<wire::ClassRef::Script>()->decl.file);
		seen.push_back(file.index());
		std::shared_ptr<const snapshot::ForeignMembers> found = data.inputs->foreign_members(file, data.foreign->version());
		if (!found) {
			return Missing{ snapshot::InputRequest{ snapshot::ForeignMembersRequest{ file, data.foreign->version() } } };
		}
		return found;
	}

	std::optional<wire::ClassRef> above(const wire::ClassRef &p_at, const snapshot::ForeignMembers &p_members) const {
		wire::ClassRef next = data.foreign->find(p_at)->base;
		if (p_members.base_script.is_valid()) {
			next = wire::ClassRef{ wire::ClassRef::Script{ { p_members.base_script.index(), 0 } } };
		} else if (!p_members.native_base.empty()) {
			next = wire::ClassRef{ wire::ClassRef::Engine{ data.tables->names.intern(p_members.native_base).index() } };
		}
		const wire::ClassRef::Script *script = next.if_is<wire::ClassRef::Script>();
		return script && std::count(seen.begin(), seen.end(), script->decl.file) ? std::nullopt : std::optional<wire::ClassRef>(next);
	}
};

// Two members of one name are a mistake of an extension. The first counts.
HostFacts::Data::Class HostFacts::Data::Reading::cls(const snapshot::EngineClass &p_class, std::unordered_map<uint64_t, wire::HostEnum> &r_enums) const {
	Class made;
	for (const snapshot::EngineClass *up = engine_.find_class(p_class.parent); up; up = engine_.find_class(up->parent)) {
		made.entry.depth++;
	}
	if (!p_class.parent.empty()) {
		made.entry.base = engine_class(p_class.parent);
	}
	made.entry.singleton = p_class.is_singleton;
	made.entry.extension = p_class.is_extension;
	if (p_class.can_instantiate) {
		wire::HostFunc create;
		create.result = written(p_class.name, false);
		made.entry.create = std::move(create);
	}

	std::unordered_map<std::string_view, bool> sets_nullable;
	for (const snapshot::EngineProperty &property : p_class.properties) {
		if (is_hidden(property.name) || (property.type.variant == 0 && (property.type.usage & USAGE_ARRAY))) {
			continue;
		}
		const snapshot::EngineMethod *getter = find_method(p_class, property.getter);
		const snapshot::EngineMethod *setter = find_method(p_class, property.setter);
		const bool nullable = !builtin::property_non_null(property.owner, property.name);
		wire::HostMember::Prop prop;
		// The list of properties gives an enum as an int, and the hint of a resource as
		// its class (scene/main/node.cpp:4046, scene/main/canvas_item.cpp:1601 at 6b1d992).
		prop.read = getter ? reported(getter->return_type, true, nullable && !builtin::returns_non_null(getter->owner, getter->name)) : reported(property.type, false, nullable);
		const bool can_be_null = prop.read.kind() == View::Kind::Option;
		if (setter && !setter->params.empty()) {
			const uint32_t last = uint32_t(setter->params.size() - 1);
			prop.write = reported(setter->params[last].type, false, can_be_null && !builtin::param_non_null(setter->owner, setter->name, last));
			sets_nullable[setter->name] = can_be_null;
		} else if (property.writable) {
			prop.write = prop.read;
		}
		prop.get = accessor(getter);
		prop.set = accessor(setter);
		if (property.index >= 0) {
			prop.index = property.index;
		}
		made.members.emplace(id(property.name), wire::HostMember{ std::move(prop) });
	}
	for (const snapshot::EngineMethod &found : p_class.methods) {
		if (is_hidden(found.name) && !found.is_virtual) {
			continue;
		}
		const auto sets = sets_nullable.find(found.name);
		made.members.emplace(id(found.name), wire::HostMember{ wire::HostMember::Method{ method(found, sets != sets_nullable.end() && sets->second) } });
	}
	for (const snapshot::EngineSignal &found : p_class.signals) {
		if (is_hidden(found.name)) {
			continue;
		}
		made.members.emplace(id(found.name), wire::HostMember{ wire::HostMember::Signal{ signal(found) } });
	}
	for (const snapshot::EngineEnum &found : p_class.enums) {
		const std::vector<std::pair<std::string_view, int64_t>> cases(found.values.begin(), found.values.end());
		r_enums.emplace(enum_key(id(p_class.name), id(found.name)), enum_entry(found.is_bitfield, cases));
		made.members.emplace(id(found.name), wire::HostMember{ wire::HostMember::Enum{ found.is_bitfield } });
		for (const auto &[name, number] : cases) {
			made.members.emplace(id(name), number_member(enum_type(p_class.name + "." + found.name), number));
		}
	}
	for (const snapshot::EngineConstant &constant : p_class.constants) {
		const View type = constant.enum_name.empty() ? value_of(wire::Builtin::Int) : enum_type(p_class.name + "." + constant.enum_name);
		made.members.emplace(id(constant.name), number_member(type, constant.value));
	}
	return made;
}

HostFacts::Data::Value HostFacts::Data::Reading::value(const char *p_name) const {
	Value made;
	const wire::Builtin type = *value_type(p_name);
	made.entry.single = is_single(type);
	const builtin::Class *cls = builtin::find_class(p_name);
	if (!cls) {
		return made;
	}
	for (uint32_t i = 0; i < cls->constructor_count; i++) {
		made.entry.create.push_back(function(cls->constructors[i].arguments, cls->constructors[i].argument_count, p_name, 0, false, false));
	}
	if (*cls->index_type) {
		made.entry.index = written(cls->index_type, true);
	}
	for (uint32_t i = 0; i < cls->member_count; i++) {
		const View member = written(cls->members[i].type, true);
		made.members.emplace(id(cls->members[i].name), wire::HostMember{ wire::HostMember::Prop{ member, member, std::nullopt, std::nullopt, std::nullopt } });
	}
	for (uint32_t i = 0; i < cls->method_count; i++) {
		const builtin::Method &found = cls->methods[i];
		made.members.emplace(id(found.name), wire::HostMember{ wire::HostMember::Method{ function(found.arguments, found.argument_count, found.return_type, found.hash, found.is_vararg, found.is_static, !found.is_static && !found.is_const) } });
	}
	size_t enum_count = 0;
	const builtin::Enum *enums = builtin::enums(enum_count);
	for (size_t i = 0; i < enum_count; i++) {
		const auto [owner, name] = split(enums[i].name);
		if (owner != p_name) {
			continue;
		}
		made.members.emplace(id(name), wire::HostMember{ wire::HostMember::Enum{ enums[i].is_bitfield } });
		for (uint32_t k = 0; k < enums[i].value_count; k++) {
			made.members.emplace(id(enums[i].values[k].name), number_member(enum_type(enums[i].name), enums[i].values[k].value));
		}
	}
	for (uint32_t i = 0; i < cls->constant_count; i++) {
		const builtin::Constant &constant = cls->constants[i];
		const View declared = written(constant.type, false);
		const wire::ConstVal value = value_in(constant.value, declared);
		std::optional<wire::ConstVal> known;
		if (!value.if_is<wire::ConstVal::Later>()) {
			known = value;
		}
		made.members.emplace(id(constant.name), wire::HostMember{ wire::HostMember::Const{ declared, known } });
	}
	return made;
}

std::shared_ptr<const HostFacts::Data::Tables> HostFacts::Data::tables_of(base::NameTable &p_names, const snapshot::EngineApiTable &p_engine) {
	const auto made = std::make_shared<Tables>();
	const Reading reading(p_names, p_engine);
	for (const ValueType &type : VALUE_TYPES) {
		if (type.type) {
			made->values.emplace(uint32_t(*type.type), reading.value(type.name));
		}
	}
	for (const snapshot::EngineClass &cls : p_engine.classes()) {
		const NameId name = reading.id(cls.name);
		made->classes.emplace(name, reading.cls(cls, made->enums));
		made->globals.emplace(name, wire::Global{ wire::Global::Host{ wire::ClassRef{ wire::ClassRef::Engine{ name } } } });
	}
	size_t enum_count = 0;
	const builtin::Enum *enums = builtin::enums(enum_count);
	for (size_t i = 0; i < enum_count; i++) {
		std::vector<std::pair<std::string_view, int64_t>> cases;
		for (uint32_t k = 0; k < enums[i].value_count; k++) {
			cases.emplace_back(enums[i].values[k].name, enums[i].values[k].value);
		}
		const auto [owner, name] = split(enums[i].name);
		made->enums.emplace(enum_key(owner.empty() ? NO_OWNER : reading.id(owner), reading.id(name)), reading.enum_entry(enums[i].is_bitfield, cases));
		if (owner.empty()) {
			made->globals.emplace(reading.id(name), wire::Global{ wire::Global::Enum{ enums[i].is_bitfield } });
		}
	}
	std::vector<std::string> types;
	std::vector<std::string> values;
	builtin::global_names(types, values);
	for (const std::string &name : values) {
		if (const builtin::Utility *found = builtin::find_utility(name)) {
			made->globals.emplace(reading.id(name), wire::Global{ wire::Global::Utility{ reading.function(found->arguments, found->argument_count, found->return_type, found->hash, found->is_vararg, true) } });
		} else if (const std::optional<int64_t> number = builtin::global_constant(name)) {
			const builtin::Enum *of = builtin::global_constant_enum(name);
			made->globals.emplace(reading.id(name), wire::Global{ wire::Global::Const{ of && !of->is_bitfield ? reading.enum_type(of->name) : value_of(wire::Builtin::Int), number } });
		}
	}
	return made;
}

HostFacts::HostFacts(base::ProjectTables &p_tables, std::shared_ptr<const snapshot::Snapshot> p_snapshot, const snapshot::InputStore &p_inputs, ForeignScripts::Named p_named, const HostFacts *p_before, uint64_t p_revision) {
	const auto data = std::make_shared<Data>();
	data_ = data;
	data->tables = &p_tables;
	data->snapshot = std::move(p_snapshot);
	data->inputs = &p_inputs;
	const snapshot::EngineApiTable &engine = data->snapshot->engine();
	const Data *before = p_before ? p_before->data_.get() : nullptr;
	const bool same_engine = before && before->snapshot->engine().fingerprint() == engine.fingerprint();
	data->engine = same_engine ? before->engine : Data::tables_of(p_tables.names, engine);
	data->since_engine = same_engine ? before->since_engine : p_revision;
	const auto depth = [&](NameId p_name) {
		const auto found = data->engine->classes.find(p_name);
		return found == data->engine->classes.end() ? std::nullopt : std::optional<uint32_t>(found->second.entry.depth);
	};
	data->foreign = std::make_unique<const ForeignScripts>(p_tables, *data->snapshot, depth, std::move(p_named), before ? before->foreign.get() : nullptr, p_revision);
}

HostFacts::~HostFacts() = default;

std::optional<wire::HostClass> HostFacts::host_class(const wire::ClassRef &p_class) const {
	if (const ForeignScripts::Script *script = data_->foreign->find(p_class)) {
		wire::HostClass made;
		made.base = script->base;
		made.depth = script->depth;
		made.global = script->global;
		return made;
	}
	const Data::Class *found = data_->find(p_class);
	return found ? std::optional<wire::HostClass>(found->entry) : std::nullopt;
}

Answer<std::vector<NameId>> HostFacts::names(const wire::ClassRef &p_class) const {
	std::vector<NameId> names;
	if (data_->foreign->find(p_class)) {
		const auto members = Data::Chain{ *data_, {} }.members(p_class);
		if (const Missing *missing = std::get_if<Missing>(&members)) {
			return *missing;
		}
		const snapshot::ForeignMembers &found = *std::get<0>(members);
		const auto add = [&](const auto &p_list) {
			for (const auto &member : p_list) {
				names.push_back(data_->tables->names.intern(member.name).index());
			}
		};
		add(found.methods);
		add(found.properties);
		add(found.signals);
		add(found.constants);
	} else if (const Data::Class *found = data_->find(p_class)) {
		for (const auto &[name, member] : found->members) {
			names.push_back(name);
		}
	}
	const base::NameTable &table = data_->tables->names;
	std::sort(names.begin(), names.end(), [&](NameId p_a, NameId p_b) { return table.text(table.at(p_a)) < table.text(table.at(p_b)); });
	return names;
}

Answer<std::optional<HostFacts::Member>> HostFacts::member(const wire::HostRef &p_host, NameId p_name) const {
	if (const wire::HostRef::Builtin *type = p_host.if_is<wire::HostRef::Builtin>()) {
		const auto value = data_->engine->values.find(uint32_t(type->b));
		if (value != data_->engine->values.end()) {
			if (const auto found = value->second.members.find(p_name); found != value->second.members.end()) {
				return std::optional<Member>(Member{ std::nullopt, found->second });
			}
		}
		return std::optional<Member>();
	}
	std::optional<wire::ClassRef> at = p_host.if_is<wire::HostRef::Cls>()->c;
	std::optional<wire::ClassRef> unknown; // The first that may have it.
	const std::string_view name = data_->tables->names.text(data_->tables->names.at(p_name));
	const Data::Reading reading(data_->tables->names, data_->snapshot->engine(), &data_->foreign->named());
	Data::Chain chain{ *data_, {} };
	// `new` is a static method of a script, and takes what the nearest `_init` does. That
	// there is none in the lists does not say that `new` takes nothing (docs/spec 07 §7.3.1).
	const std::optional<wire::ClassRef> made = name == "new" && data_->foreign->find(*at) ? at : std::nullopt;
	while (at) {
		if (data_->foreign->find(*at)) {
			const auto answer = chain.members(*at);
			if (const Missing *missing = std::get_if<Missing>(&answer)) {
				return *missing;
			}
			const snapshot::ForeignMembers &members = *std::get<0>(answer);
			if (made && at == made && members.is_abstract) {
				return std::optional<Member>();
			}
			if (std::optional<wire::HostMember> found = reading.member(members, made ? std::string_view("_init") : name)) {
				if (wire::HostMember::Method *method = made ? std::get_if<wire::HostMember::Method>(&found->v) : nullptr) {
					method->f.static_ = true;
					method->f.result = View{ View::Cls{ *made, {} } };
				}
				return std::optional<Member>(Member{ made ? made : at, std::move(*found) });
			}
			unknown = unknown || members.complete ? unknown : at;
			at = chain.above(*at, members);
			continue;
		}
		const Data::Class *cls = data_->find(*at);
		if (made || !cls) {
			// A script that the project does not know, above one that it does.
			unknown = chain.seen.empty() ? unknown : unknown.value_or(*at);
			break;
		}
		if (const auto found = cls->members.find(p_name); found != cls->members.end()) {
			return std::optional<Member>(Member{ at, found->second });
		}
		at = cls->entry.base;
	}
	unknown = made ? made : unknown;
	return unknown ? std::optional<Member>(Member{ unknown, wire::HostMember{ wire::HostMember::Unknown{} } }) : std::nullopt;
}

std::optional<wire::HostEnum> HostFacts::host_enum(std::optional<NameId> p_owner, NameId p_name) const {
	const auto found = data_->engine->enums.find(enum_key(p_owner.value_or(NO_OWNER), p_name));
	return found == data_->engine->enums.end() ? std::nullopt : std::optional<wire::HostEnum>(found->second);
}

wire::HostBuiltin HostFacts::builtin(wire::Builtin p_type) const {
	return data_->engine->values.at(uint32_t(p_type)).entry;
}

std::vector<std::pair<std::optional<View>, View>> HostFacts::operators(bool p_unary, uint8_t p_operator, wire::Builtin p_left) const {
	std::vector<std::pair<std::optional<View>, View>> found;
	const char *name = nullptr;
	if (p_unary) {
		name = p_operator < std::size(UNARY_OPERATORS) ? UNARY_OPERATORS[p_operator] : nullptr;
	} else {
		name = p_operator < std::size(BINARY_OPERATORS) ? BINARY_OPERATORS[p_operator] : nullptr;
	}
	const builtin::Class *cls = builtin::find_class(name_of(p_left));
	if (!name || !cls) {
		return found;
	}
	const Data::Reading reading(data_->tables->names, data_->snapshot->engine());
	for (uint32_t i = 0; i < cls->operator_count; i++) {
		const builtin::Operator &op = cls->operators[i];
		if (std::string_view(op.name) == name) {
			found.emplace_back(*op.right_type ? std::optional<View>(reading.written(op.right_type, true)) : std::nullopt, reading.written(op.return_type, true));
		}
	}
	return found;
}

std::optional<wire::Global> HostFacts::global(NameId p_name) const {
	const auto found = data_->engine->globals.find(p_name);
	return found == data_->engine->globals.end() ? std::nullopt : std::optional<wire::Global>(found->second);
}

void HostFacts::questions(std::vector<wire::Fact> &r_questions) const {
	using F = wire::Fact;
	const Data::Tables &engine = *data_->engine;
	const auto sorted = [](const auto &p_map) {
		std::vector<std::decay_t<decltype(p_map.begin()->first)>> keys;
		for (const auto &[at, value] : p_map) {
			keys.push_back(at);
		}
		std::sort(keys.begin(), keys.end());
		return keys;
	};
	for (const NameId name : sorted(engine.globals)) {
		r_questions.push_back({ F::Global{ name } });
	}
	for (const uint64_t at : sorted(engine.enums)) {
		const NameId owner = NameId(at >> 32);
		r_questions.push_back({ F::HostEnum{ owner == NO_OWNER ? std::nullopt : std::optional<NameId>(owner), NameId(at) } });
	}
	for (const NameId name : sorted(engine.classes)) {
		const wire::ClassRef cls{ wire::ClassRef::Engine{ name } };
		r_questions.push_back({ F::HostClass{ cls } });
		r_questions.push_back({ F::HostNames{ cls } });
		for (const NameId member : sorted(engine.classes.at(name).members)) {
			r_questions.push_back({ F::HostMember{ wire::HostRef{ wire::HostRef::Cls{ cls } }, member } });
		}
	}
	for (const base::FileId file : data_->snapshot->files()) {
		const wire::ClassRef cls{ wire::ClassRef::Script{ { file.index(), 0 } } };
		if (data_->foreign->find(cls)) {
			r_questions.push_back({ F::HostClass{ cls } });
		}
	}
	for (const uint32_t at : sorted(engine.values)) {
		const wire::Builtin type = wire::Builtin(at);
		r_questions.push_back({ F::Builtin{ type } });
		for (const NameId member : sorted(engine.values.at(at).members)) {
			r_questions.push_back({ F::HostMember{ wire::HostRef{ wire::HostRef::Builtin{ type } }, member } });
		}
		const auto add_operators = [&](bool p_unary, size_t p_count) {
			for (uint8_t op = 0; op < p_count; op++) {
				if (!operators(p_unary, op, type).empty()) {
					r_questions.push_back({ F::Operators{ p_unary, op, type } });
				}
			}
		};
		add_operators(false, std::size(BINARY_OPERATORS));
		add_operators(true, std::size(UNARY_OPERATORS));
	}
}

uint64_t HostFacts::since_engine() const {
	return data_->since_engine;
}

uint64_t HostFacts::since(const wire::ClassRef &p_class) const {
	return std::max(data_->since_engine, data_->foreign->since(p_class));
}

uint64_t HostFacts::since_members(const wire::ClassRef &p_class) const {
	return data_->foreign->find(p_class) ? std::max(since(p_class), data_->foreign->since_members()) : since(p_class);
}

const base::Fingerprint &HostFacts::foreign_version() const {
	return data_->foreign->version();
}

} // namespace petrichor::compiler::engine
