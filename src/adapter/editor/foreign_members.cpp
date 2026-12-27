#include "adapter/editor/foreign_members.h"

#ifdef TOOLS_ENABLED
#include "adapter/editor/engine_classes.h"
#include "adapter/text.h"

#include <godot_cpp/classes/global_constants.hpp>
#include <godot_cpp/variant/typed_array.hpp>

#include <functional>
#include <string>
#include <string_view>
#include <vector>

using namespace godot;

namespace petrichor {

namespace snapshot = compiler::snapshot;

namespace {

using List = std::function<Array(Script &)>;

Array variables(const Array &p_infos) {
	Array found;
	for (const Variant &each : p_infos) {
		if (int64_t(Dictionary(each).get("usage", 0)) & PROPERTY_USAGE_SCRIPT_VARIABLE) {
			found.push_back(each); // And not the head of a group in the inspector.
		}
	}
	return found;
}

// What the script itself adds to a list that has its bases' too: at the front in those of
// Script, and at the back in the properties of the script object (engine 6b1d992
// modules/gdscript/gdscript.cpp:297-355, 1064-1088; modules/mono/csharp_script.cpp:2710-2745,
// 2913-2983).
Array own(Script &r_script, const List &p_list, bool p_front = true) {
	const Ref<Script> base = r_script.get_base_script();
	const Array all = p_list(r_script);
	const int64_t inherited = base.is_valid() ? p_list(*base.ptr()).size() : 0;
	return p_front ? all.slice(0, all.size() - inherited) : all.slice(inherited);
}

std::string name_of(const Dictionary &p_info) {
	return utf8_of(p_info.get("name", String()));
}

std::vector<snapshot::ForeignParam> params_of(const Dictionary &p_method) {
	const Array arguments = p_method.get("args", Array());
	const int64_t first_default = arguments.size() - Array(p_method.get("default_args", Array())).size();
	std::vector<snapshot::ForeignParam> params;
	for (int64_t i = 0; i < arguments.size(); i++) {
		params.push_back({ name_of(arguments[i]), type_of(arguments[i]), i >= first_default });
	}
	return params;
}

// Of a variable. An exported one with item types has them only in what the inspector is told,
// as `24/34:Node` (engine 6b1d992 modules/gdscript/gdscript_parser.cpp:4997).
snapshot::ForeignType type_of_variable(const Dictionary &p_info) {
	snapshot::ForeignType type = type_of(p_info);
	if (type.hint == PROPERTY_HINT_TYPE_STRING && (type.variant == Variant::ARRAY || type.variant == Variant::DICTIONARY)) {
		type.hint = type.variant == Variant::ARRAY ? PROPERTY_HINT_ARRAY_TYPE : PROPERTY_HINT_DICTIONARY_TYPE;
	}
	return type;
}

// Of a constant. An object has the class by which a script can name it.
snapshot::ForeignType type_of_value(const Variant &p_value) {
	snapshot::ForeignType type;
	type.variant = uint8_t(p_value.get_type());
	if (p_value.get_type() == Variant::OBJECT) {
		const Object *object = p_value;
		if (!object) {
			type.variant = Variant::NIL;
			return type;
		}
		const Ref<Script> script = object->get_script();
		const String named = script.is_valid() ? String(script->get_global_name()) : String();
		type.class_name = utf8_of(named.is_empty() ? object->get_class() : named);
	} else if (p_value.get_type() == Variant::ARRAY) {
		const Array array = p_value;
		if (array.is_typed()) {
			const bool objects = array.get_typed_builtin() == Variant::OBJECT;
			type.hint = PROPERTY_HINT_ARRAY_TYPE;
			type.hint_string = utf8_of(objects ? String(array.get_typed_class_name()) : Variant::get_type_name(Variant::Type(array.get_typed_builtin())));
		}
	}
	return type;
}

} // namespace

std::shared_ptr<snapshot::ForeignMembers> unread_members(const snapshot::ForeignMembersRequest &p_request) {
	const auto members = std::make_shared<snapshot::ForeignMembers>();
	members->script = p_request.script;
	members->source = p_request.source;
	return members;
}

std::shared_ptr<const snapshot::ForeignMembers> read_foreign_members(const Ref<Script> &p_script, const snapshot::Snapshot &p_snapshot, const snapshot::ForeignMembersRequest &p_request, compiler::base::ProjectTables &r_tables) {
	const auto members = unread_members(p_request);
	const snapshot::FileEntry *file = p_snapshot.file(p_request.script);
	const bool gdscript = file && file->kind == snapshot::FileKind::GDScript;
	// Empty until the script has compiled for the first time. After a mistake in a later
	// version the script goes on with the lists of the last one that compiled.
	const String native = p_script.is_valid() ? String(p_script->get_instance_base_type()) : String();
	if (gdscript && p_script.is_valid() && file->text) {
		std::string_view text = file->text->text();
		if (text.substr(0, 3) == "\xEF\xBB\xBF") {
			text.remove_prefix(3); // A String has none.
		}
		if (utf8_of(p_script->get_source_code()) != text) {
			return nullptr;
		}
	}
	if (native.is_empty()) {
		return members;
	}
	Script &script = *p_script.ptr();
	members->native_base = utf8_of(native);
	const Ref<Script> base = script.get_base_script();
	const String above = base.is_valid() ? base->get_path() : String();
	const bool in_file = !above.is_empty() && !above.contains("::");
	if (in_file) {
		members->base_script = r_tables.paths.intern(utf8_of(above));
	}
	members->is_abstract = script.is_abstract();
	// A class inside another script cannot be asked for, so nobody tells what it has.
	members->complete = gdscript && (in_file || base.is_null());
	for (const Variant &each : own(script, [](Script &r_of) -> Array { return r_of.get_script_method_list(); })) {
		const Dictionary info = each;
		const int64_t flags = info.get("flags", 0);
		snapshot::ForeignMethod method;
		method.name = name_of(info);
		if (method.name[0] == '@') {
			continue; // An accessor, or what gives the variables their values.
		}
		method.params = params_of(info);
		method.return_type = type_of(info.get("return", Dictionary()));
		method.is_static = flags & METHOD_FLAG_STATIC;
		method.is_vararg = flags & METHOD_FLAG_VARARG;
		members->methods.push_back(std::move(method));
	}
	const auto add = [&](const Array &p_infos) {
		for (const Variant &info : p_infos) {
			members->properties.push_back({ name_of(info), type_of_variable(info) });
		}
	};
	add(own(script, [](Script &r_of) { return variables(r_of.get_script_property_list()); }));
	add(own(script, [](Script &r_of) { return variables(r_of.get_property_list()); }, false)); // The static ones.
	for (const Variant &info : own(script, [](Script &r_of) -> Array { return r_of.get_script_signal_list(); })) {
		members->signals.push_back({ name_of(info) });
	}
	const Dictionary constants = script.get_script_constant_map();
	for (const Variant &name : constants.keys()) {
		const Variant value = constants[name];
		members->constants.push_back({ utf8_of(name), type_of_value(value), value.get_type() == Variant::INT ? std::optional<int64_t>(int64_t(value)) : std::nullopt });
	}
	return members;
}

} // namespace petrichor
#endif
