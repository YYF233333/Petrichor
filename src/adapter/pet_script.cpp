#include "adapter/pet_script.h"

#include "adapter/pet_compiled.h"
#include "adapter/pet_instance.h"
#include "adapter/pet_language.h"
#include "adapter/pet_placeholder.h"
#include "runtime/method_callable.h"
#include "runtime/text.h"

#ifdef TOOLS_ENABLED
#include "adapter/editor/script_compiler.h"
#include "compiler/parser.h"

#include <godot_cpp/classes/display_server.hpp>
#include <godot_cpp/classes/editor_interface.hpp>
#include <godot_cpp/classes/editor_toaster.hpp>
#endif

#include <godot_cpp/classes/class_db_singleton.hpp>
#include <godot_cpp/classes/engine.hpp>
#include <godot_cpp/classes/file_access.hpp>
#include <godot_cpp/classes/node.hpp>
#include <godot_cpp/classes/resource_loader.hpp>
#include <godot_cpp/core/class_db.hpp>
#include <godot_cpp/core/error_macros.hpp>
#include <godot_cpp/variant/utility_functions.hpp>

#include <algorithm>
#include <set>

using namespace godot;

namespace petrichor {

using bytecode::ValueType;

namespace {
std::mutex scripts_mutex;
std::set<PetScript *> scripts;
} //namespace

PetScript::PetScript() {
	std::lock_guard<std::mutex> lock(scripts_mutex);
	scripts.insert(this);
}

PetScript::~PetScript() {
	std::lock_guard<std::mutex> lock(scripts_mutex);
	scripts.erase(this);
}

static const StringName &init_name() {
	static const StringName name("_init");
	return name;
}

// Whether other languages may construct the class with new(...): its nearest
// _init() is pub, or it has none (spec §4.2, §10.1).
static bool constructible(const ClassImage &p_image) {
	return p_image.user_init < 0 || p_image.module.functions[p_image.user_init].is_pub;
}

static Dictionary property_dict(Variant::Type p_type, const StringName &p_name, uint32_t p_usage, const StringName &p_class_name = StringName()) {
	Dictionary dict;
	dict["name"] = p_name;
	dict["class_name"] = p_class_name;
	dict["type"] = p_type;
	dict["hint"] = PROPERTY_HINT_NONE;
	dict["hint_string"] = String();
	dict["usage"] = p_usage;
	return dict;
}

static Dictionary method_dict(const StringName &p_name, const Array &p_args, const Dictionary &p_return, uint32_t p_flags) {
	Dictionary dict;
	dict["name"] = p_name;
	dict["args"] = p_args;
	dict["default_args"] = Array();
	dict["flags"] = p_flags;
	dict["id"] = 0;
	dict["return"] = p_return;
	return dict;
}

// A value of the type as the engine and GDScript see it: an object as its
// class, T and T? alike, a struct as a Dictionary (spec §10.1); a Variant
// slot, or int?, is NIL to the engine, which reads that as void unless told
// otherwise.
static Dictionary value_dict(const TypeImage &p_type, const StringName &p_name, uint32_t p_usage) {
	const bool object = p_type.storage == bytecode::ValueType::Object || p_type.storage == bytecode::ValueType::Task;
	const uint32_t usage = p_type.storage == bytecode::ValueType::Variant || p_type.kind == bytecode::TypeKind::Option ? p_usage | PROPERTY_USAGE_NIL_IS_VARIANT : p_usage;
	return property_dict(variant_type(p_type), p_name, usage, object ? p_type.check.class_name : StringName());
}

static String element_name(bytecode::ValueType p_type, const StringName &p_class) {
	return p_type == bytecode::ValueType::Object ? String(p_class) : Variant::get_type_name(variant_type(p_type));
}

// Array[T] and Dictionary[K, V] are the engine's typed containers, which it
// describes with a hint.
static Dictionary typed(Dictionary p_dict, const TypeImage &p_type) {
	const ValueCheck &check = p_type.check;
	if (check.key != bytecode::ValueType::Void) {
		p_dict["hint"] = PROPERTY_HINT_DICTIONARY_TYPE;
		p_dict["hint_string"] = element_name(check.key, check.key_class_name) + ";" + element_name(check.element, check.class_name);
	} else if (check.element != bytecode::ValueType::Void) {
		p_dict["hint"] = PROPERTY_HINT_ARRAY_TYPE;
		p_dict["hint_string"] = element_name(check.element, check.class_name);
	}
	return p_dict;
}

static Dictionary function_info(const ClassImage &p_image, int p_index) {
	const bytecode::Function &function = p_image.module.functions[p_index];
	Array args;
	// A rest parameter is no argument of the list, as GDScript reports one
	// (modules/gdscript/gdscript_compiler.cpp:2352-2355).
	for (size_t i = 0; i < function.fixed_params(); i++) {
		const bytecode::Slot &param = function.params[i];
		args.push_back(typed(value_dict(p_image.types[param.type], to_godot(param.name), PROPERTY_USAGE_DEFAULT), p_image.types[param.type]));
	}
	const TypeImage &returned = p_image.types[function.result.type];
	const Dictionary result = function.is_async ? property_dict(Variant::NIL, StringName(), PROPERTY_USAGE_DEFAULT | PROPERTY_USAGE_NIL_IS_VARIANT, StringName()) : typed(value_dict(returned, StringName(), PROPERTY_USAGE_DEFAULT), returned);
	// An abstract method as GDScript reports one (modules/gdscript/gdscript_compiler.cpp:2327-2329).
	const uint32_t flags = METHOD_FLAGS_DEFAULT | (function.is_static ? METHOD_FLAG_STATIC : 0) | (function.is_abstract ? METHOD_FLAG_VIRTUAL_REQUIRED : 0) | (function.is_vararg ? METHOD_FLAG_VARARG : 0);
	Dictionary method = method_dict(p_image.function_names[p_index], args, result, flags);
	Array defaults;
	for (const int32_t value : function.defaults) {
		defaults.push_back(reflected_value(p_image, value));
	}
	method["default_args"] = defaults;
	return method;
}

// How the inspector picks an object of the engine class, as for GDScript's
// exports: from resources or from nodes
// (modules/gdscript/gdscript_parser.cpp:4811-4819; ed1daf0).
static PropertyHint picker_of(const String &p_class) {
	ClassDBSingleton *db = ClassDBSingleton::get_singleton();
	if (p_class == "Resource" || db->is_parent_class(p_class, "Resource")) {
		return PROPERTY_HINT_RESOURCE_TYPE;
	}
	if (p_class == "Node" || db->is_parent_class(p_class, "Node")) {
		return PROPERTY_HINT_NODE_TYPE;
	}
	return PROPERTY_HINT_NONE;
}

// The inspector's drop-down of an enum, "Idle:0,Run:1", as GDScript writes it
// (modules/gdscript/gdscript_parser.cpp:4832-4845; ed1daf0).
static String enum_hint(const TypeImage &p_enum) {
	PackedStringArray values;
	for (const auto &[name, value] : p_enum.enum_declared) {
		values.push_back(name.capitalize().xml_escape() + ":" + String::num_int64(value).xml_escape());
	}
	return String(",").join(values);
}

Dictionary property_info(const ClassImage &p_image, const bytecode::Member &p_member) {
	// Exported members are stored in scenes and shown in the inspector, as
	// their annotation says; public ones are only visible to other code.
	const TypeImage &type = p_image.types[p_member.type];
	Dictionary dict = value_dict(type, to_godot(p_member.name), PROPERTY_USAGE_SCRIPT_VARIABLE | p_member.usage);
	// The inspector picks a class of a script by the name the compiler wrote,
	// which loads no script.
	const auto named = [](const StringName &p_class, const std::string &p_written) {
		return p_written.empty() ? String(p_class) : to_godot(p_written);
	};
	// An exported element: "type/hint:class", as GDScript writes it.
	const auto exported = [&](ValueType p_element, const StringName &p_class, const std::string &p_written) {
		return p_element == ValueType::Object ? vformat("%d/%d:%s", Variant::OBJECT, picker_of(p_class), named(p_class, p_written)) : vformat("%d:", variant_type(p_element));
	};
	const ValueType element = type.check.element;
	if (p_member.hint != 0 || !p_member.hint_string.empty()) {
		dict["hint"] = p_member.hint;
		dict["hint_string"] = to_godot(p_member.hint_string);
	} else if (p_member.is_export && type.kind == bytecode::TypeKind::Enum) {
		dict["hint"] = PROPERTY_HINT_ENUM;
		dict["hint_string"] = enum_hint(type);
	} else if (p_member.is_export && type.item && type.item->kind == bytecode::TypeKind::Enum && type.check.key == ValueType::Void) {
		dict["hint"] = PROPERTY_HINT_TYPE_STRING;
		dict["hint_string"] = vformat("%d/%d:%s", Variant::INT, PROPERTY_HINT_ENUM, enum_hint(*type.item));
	} else if (p_member.is_export && type.storage == ValueType::Object) {
		dict["hint"] = picker_of(type.check.class_name);
		dict["hint_string"] = named(type.check.class_name, p_member.export_class);
	} else if (p_member.is_export && element != ValueType::Void) {
		// A typed array, or a typed Dictionary with its key first.
		dict["hint"] = PROPERTY_HINT_TYPE_STRING;
		const String elements = exported(element, type.check.class_name, p_member.export_class);
		dict["hint_string"] = type.check.key == ValueType::Void ? elements : exported(type.check.key, type.check.key_class_name, p_member.export_key_class) + ";" + elements;
	} else {
		dict = typed(dict, type);
	}
	return dict;
}

// Headings from @export_category, @export_group and @export_subgroup.
static Dictionary group_info(const bytecode::ExportGroup &p_group) {
	static const uint32_t usages[] = { PROPERTY_USAGE_CATEGORY, PROPERTY_USAGE_GROUP, PROPERTY_USAGE_SUBGROUP };
	Dictionary dict = property_dict(Variant::NIL, to_godot(p_group.name), usages[p_group.level]);
	dict["hint_string"] = to_godot(p_group.prefix);
	return dict;
}

TypedArray<Dictionary> visible_properties(const ClassImage &p_image) {
	TypedArray<Dictionary> list;
	const bytecode::Module &module = p_image.module;
	for (size_t i = 0; i <= module.members.size(); i++) {
		for (const bytecode::ExportGroup &group : module.groups) {
			if (group.before_member == i) {
				list.push_back(group_info(group));
			}
		}
		if (i < module.members.size() && PetScript::is_visible(p_image, module.members[i])) {
			list.push_back(property_info(p_image, module.members[i]));
		}
	}
	return list;
}

TypedArray<Dictionary> visible_methods(const ClassImage &p_image) {
	TypedArray<Dictionary> list;
	for (size_t i = 0; i < p_image.module.functions.size(); i++) {
		if (PetScript::is_visible(p_image.module.functions[i])) {
			list.push_back(function_info(p_image, int(i)));
		}
	}
	return list;
}

// Built for each request, so that no two holders share an array, and late,
// so that the script that types an array has been loaded.
Variant initial_value(const ClassImage &p_image, size_t p_member) {
	return reflected_value(p_image, p_image.module.members[p_member].initial);
}

PetHeader parse_header(const String &p_source) {
	PetHeader header;
#ifdef TOOLS_ENABLED
	std::vector<compiler::Diagnostic> errors;
	const compiler::ClassDecl decl = compiler::parse(to_utf8(p_source), errors, true);
	header.class_name = to_godot(decl.class_name);
	header.icon = to_godot(decl.icon);
	header.is_abstract = decl.is_abstract;
	header.is_tool = decl.is_tool;
#endif
	return header;
}

bool has_statics(const ClassImage &p_image) {
	if (!p_image.module.statics.empty() || p_image.module.static_init_function >= 0) {
		return true;
	}
	for (const std::shared_ptr<const ClassImage> &inner : p_image.inner_classes) {
		if (has_statics(*inner)) {
			return true;
		}
	}
	return false;
}

// Whether code of this language on an object runs in this process (spec
// §12.6): in the game always; in the editor only a class with @tool, or one
// that new() makes, as new() and static functions run there too.
static bool runs_attached(const ClassImage &p_image) {
	static const bool editor = Engine::get_singleton()->is_editor_hint();
	return !editor || p_image.module.is_tool || attaching_new();
}

#if GODOT_VERSION_MINOR < 5
// While retire() sets the script again, the engine makes a placeholder.
static thread_local bool retiring = false;
#endif

String header_icon_path(const PetHeader &p_header, const String &p_path) {
	if (p_header.icon.is_empty() || p_header.icon.is_absolute_path()) {
		return p_header.icon.simplify_path();
	}
	return p_path.get_base_dir().path_join(p_header.icon).simplify_path();
}

/* PetScript */

void PetScript::_bind_methods() {
	MethodInfo info;
	info.name = "new";
	ClassDB::bind_vararg_method(METHOD_FLAGS_DEFAULT, "new", &PetScript::_new, info);
}

Variant PetScript::_new(const Variant **p_args, GDExtensionInt p_argcount, GDExtensionCallError &r_error) {
	r_error.error = GDEXTENSION_CALL_OK;
	const std::shared_ptr<const ClassImage> current = runnable_image();
	ERR_FAIL_COND_V_MSG(!current, Variant(), get_script_path() + " cannot be constructed: it has errors.");
	if (!constructible(*current)) {
		r_error.error = GDEXTENSION_CALL_ERROR_INVALID_METHOD;
		ERR_FAIL_V_MSG(Variant(), get_script_path() + " cannot be constructed here: its _init() is not pub.");
	}
	return construct(current, Ref<PetScript>(this), p_args, int(p_argcount), r_error);
}

String PetScript::get_script_path() const {
	return inner_path.is_empty() ? get_path() : inner_path;
}

Ref<PetScript> PetScript::get_inner_script(const StringName &p_name) const {
	compile_pending();
	std::lock_guard<std::mutex> lock(mutex);
	const auto found = inner_scripts.find(p_name);
	return found == inner_scripts.end() ? Ref<PetScript>() : found->value;
}

// Each inner class's script takes its image (spec §4.1); one that is gone is
// dropped, and its instances keep it.
void PetScript::update_inner_scripts(const std::shared_ptr<const ClassImage> &p_image) {
	if (!p_image) {
		return;
	}
	HashMap<StringName, Ref<PetScript>> next;
	for (const std::shared_ptr<const ClassImage> &inner : p_image->inner_classes) {
		const StringName name = to_godot(inner->module.name);
		Ref<PetScript> script = get_inner_script(name);
		if (script.is_null()) {
			script.instantiate();
			// The image's path: while the file loads, its own is not set yet.
			script->inner_path = inner->path;
		}
		script->set_image(inner->self());
		next.insert(name, script);
	}
	std::lock_guard<std::mutex> lock(mutex);
	inner_scripts = next;
}

std::shared_ptr<const ClassImage> PetScript::get_image() const {
	compile_pending();
	std::lock_guard<std::mutex> lock(mutex);
	return image;
}

std::shared_ptr<const ClassImage> PetScript::linked_image() const {
	compile_pending();
	std::lock_guard<std::mutex> lock(mutex);
	if (image) {
		image->linked = true;
	}
	return image;
}

std::shared_ptr<const ClassImage> PetScript::declared() const {
	compile_pending();
	std::lock_guard<std::mutex> lock(mutex);
	return image ? image : last_good;
}

// For its declarations only, as the question may come while another file
// loads (architecture §2.4). A question from another thread meanwhile waits
// for the image; one from this thread, as the image is set, gets it.
void PetScript::compile_pending() const {
#ifdef TOOLS_ENABLED
	if (compile_state == CompileState::Compiled) {
		return;
	}
	std::lock_guard<std::recursive_mutex> lock(compiling);
	if (compile_state != CompileState::Pending) {
		return;
	}
	compile_state = CompileState::Compiling;
	const_cast<PetScript *>(this)->set_image(compile_script(get_script_path(), source, nullptr, true, compiler::CheckMode::Declarations));
	compile_state = CompileState::Compiled;
#endif
}

std::shared_ptr<const ClassImage> PetScript::runnable_image() const {
	std::shared_ptr<const ClassImage> current = get_image();
	if (!current || !current->module.declarations_only) {
		return current;
	}
	// An inner class takes its image with its file's.
	const Ref<PetScript> file = inner_path.is_empty() ? Ref<PetScript>() : Ref<PetScript>(load_resource(inner_path.get_slice("::", 0)));
	if (file.is_valid()) {
		file->compile_in_full();
	} else {
		const_cast<PetScript *>(this)->compile_in_full();
	}
	return get_image();
}

// From the saved text, as saving compiles it, through the analysis, which
// reads the scenes that type the class's node paths. Code runs after the file
// that held it loaded (architecture §2.4).
void PetScript::compile_in_full() {
#ifdef TOOLS_ENABLED
	std::lock_guard<std::recursive_mutex> lock(compiling);
	const std::shared_ptr<const ClassImage> current = get_image();
	if (!current || !current->module.declarations_only || full_failed) {
		return;
	}
	const String path = get_script_path();
	const String saved = FileAccess::file_exists(path) ? FileAccess::get_file_as_string(path) : source;
	const std::shared_ptr<const ClassImage> full = compile_script(path, saved, nullptr, true);
	if (!full) {
		full_failed = true;
		return;
	}
	set_image(full);
	// The editor's process is one run, where the static variables stay (spec §12.6).
	if (has_statics(*full)) {
		PetLanguage::get_singleton()->keep_loaded(Ref<PetScript>(this));
	}
#endif
}

void PetScript::set_loaded(const String &p_source, const std::shared_ptr<const ClassImage> &p_image, const Ref<PetScript> &p_base) {
	source = p_source;
	described = p_source;
	header = Engine::get_singleton()->is_editor_hint() ? parse_header(p_source) : PetHeader();
	set_image(p_image, p_base);
	if (!p_image && Engine::get_singleton()->is_editor_hint()) {
		compile_state = CompileState::Pending;
	}
}

void PetScript::set_image(const std::shared_ptr<const ClassImage> &p_image, const Ref<PetScript> &p_base) {
	std::lock_guard<std::recursive_mutex> compile_lock(compiling);
	// A pending script is published once it has its image, as compile_pending()
	// publishes it: another thread meanwhile waits.
	const bool pending = compile_state == CompileState::Pending;
	if (pending) {
		compile_state = CompileState::Compiling;
	}
	const bool replaced = image && p_image != image;
	full_failed = false;
	std::vector<PetInstance *> retired;
	{
		std::lock_guard<std::mutex> lock(mutex);
		// In the game a new image of the class has the same declarations
		// (_reload()), and keeps the static variables and the constants' values
		// (spec §4.5, §4.8, §12.4); in the editor its compile took them
		// (share_values()).
		if (p_image && image && p_image != image && !Engine::get_singleton()->is_editor_hint()) {
			p_image->adopt_statics(*image);
			p_image->adopt_constants(*image);
		}
		if (p_image) {
			p_image->script = ObjectID(get_instance_id());
			last_good = p_image;
		}
		if (replaced && image->linked) {
			linked_before.push_back(image);
		}
		image = p_image;
		if (p_base.is_valid()) {
			base_script = p_base;
		} else if (!p_image || p_image->module.base_script.empty() || (base_script.is_valid() && base_script->get_script_path() != to_godot(p_image->module.base_script))) {
			base_script.unref();
		}
		// The instances switch to new code that keeps their layout, and frames
		// already running finish with the old (spec §12.4); in the game a reload
		// gets here only then (_reload()). In the editor other changes turn them
		// into placeholders (§12.6), and an image of declarations only, as of
		// unsaved text, leaves them their code.
		std::shared_ptr<const ClassImage> compared; // The instances share a few images at most.
		bool same = false;
		for (PetInstance *instance : instances) {
			if (!p_image || p_image->module.declarations_only) {
				break;
			}
			if (const std::shared_ptr<const ClassImage> own = instance->current_image(); own != compared) {
				compared = own;
				same = p_image->same_declarations(*own);
			}
			if (same) {
				instance->replace_image(p_image);
			} else {
				retired.push_back(instance);
			}
		}
	}
	retire(retired);
	// Typing gives images of declarations only, which reload nothing (spec §12.6).
	if (p_image && !p_image->module.declarations_only) {
		vm::forget_errors(p_image->source);
	}
	// After the image, so that a link made meanwhile to the old one is of the
	// generation before (ClassImage::link_class()).
	if (replaced) {
		next_link_generation();
	}
	update_inner_scripts(p_image);
	// Once the file's scripts hold its images, the constants that hold
	// containers of its classes find them as it loads (spec §7.6). Those hold
	// the script, so it stays until the language clears them at exit.
	if (p_image && inner_path.is_empty() && p_image->waits()) {
		begin_loading(p_image);
		p_image->finish_constants();
		end_loading();
		PetLanguage::get_singleton()->keep_loaded(Ref<PetScript>(this));
	}
	if (p_image) {
		update_placeholders();
	}
	if (pending) {
		compile_state = CompileState::Compiled;
	}
}

// The instances become placeholders that keep the values they store, which the
// inspector then edits (spec §12.6). Their coroutines end as when the object
// is freed, and the scenes that hold them are named, to be reopened.
void PetScript::retire(const std::vector<PetInstance *> &p_instances) {
	PackedStringArray scenes;
	for (PetInstance *instance : p_instances) {
		Object *owner = instance->owner_object;
		const std::shared_ptr<const ClassImage> old = instance->current_image();
		std::vector<std::pair<StringName, Variant>> stored;
		for (size_t i = 0; i < old->module.members.size(); i++) {
			const bytecode::Member &member = old->module.members[i];
			if (is_visible(*old, member) && (member.usage & PROPERTY_USAGE_STORAGE) && !(member.tracks_assignment() && !old->assigned(instance->storage->members, i))) {
				stored.emplace_back(old->member_names[i], vm::read_variable(old, member, instance->storage->members + member.offset, instance->context(), false));
			}
		}
#if GODOT_VERSION_MINOR >= 5
		// Frees the instance, and emits nothing (core/object/object.cpp:998-1008; ed1daf0).
		gdextension_interface::object_set_script_instance(owner->_owner, _placeholder_instance_create(owner));
		owner->notify_property_list_changed();
#else
		// The extension cannot set the instance before 4.5 (engine facts). Setting
		// the script again frees it and emits script_changed twice, on which the
		// scene dock only redraws the node (core/object/object.cpp:972-990,
		// editor/gui/scene_tree_editor.cpp:742-750; 4.4.1-stable).
		retiring = true;
		owner->set_script(Variant());
		owner->set_script(Ref<PetScript>(this));
		retiring = false;
#endif
		for (const auto &[name, value] : stored) {
			owner->set(name, value);
		}
		if (const Node *node = Object::cast_to<Node>(owner)) {
			while (node->get_owner()) {
				node = node->get_owner();
			}
			if (!node->get_scene_file_path().is_empty() && !scenes.has(node->get_scene_file_path())) {
				scenes.push_back(node->get_scene_file_path());
			}
		}
	}
	if (p_instances.empty()) {
		return;
	}
	const String message = vformat("%s changed more than function bodies, so %d of its objects in the editor stopped running it.%s", get_script_path(), int64_t(p_instances.size()), scenes.is_empty() ? String() : " Reopen these scenes to run the new version: " + String(", ").join(scenes));
	UtilityFunctions::push_warning(message);
#ifdef TOOLS_ENABLED
	// Headless, the output alone.
	if (DisplayServer::get_singleton()->get_name() != "headless") {
		EditorInterface::get_singleton()->get_editor_toaster()->push_toast(message, EditorToaster::SEVERITY_WARNING);
	}
#endif
}

namespace {
// The file of a class's path, which an inner class's continues (spec §4.1).
String file_of(const String &p_path) {
	return p_path.get_slice("::", 0);
}

// Whether the class or one of its inner classes extends a class of the file.
bool depends_on(const ClassImage &p_image, const String &p_file) {
	for (auto base = p_image.base; base; base = base->base) {
		if (file_of(base->path) == p_file) {
			return true;
		}
	}
	for (const std::shared_ptr<const ClassImage> &inner : p_image.inner_classes) {
		if (depends_on(*inner, p_file)) {
			return true;
		}
	}
	return false;
}

// The image again with `p_new` in place of the image of its file wherever it
// extends one of that file's classes.
std::shared_ptr<const ClassImage> rebased(const std::shared_ptr<const ClassImage> &p_image, const std::shared_ptr<const ClassImage> &p_new, String &r_error) {
	if (file_of(p_image->path) == p_new->path) {
		const auto found = p_new->find_class(p_image->path);
		if (!found) {
			r_error = p_image->path + String(" is gone.");
		}
		return found;
	}
	if (!depends_on(*p_image, p_new->path)) {
		return p_image;
	}
	std::shared_ptr<const ClassImage> base;
	if (p_image->base) {
		base = rebased(p_image->base, p_new, r_error);
		if (!base) {
			return nullptr;
		}
	}
	return ClassImage::load(bytecode::Module(p_image->module), p_image->path, r_error, base, [&](const String &p_path) {
		const auto current = script_image(p_path);
		return current ? rebased(current, p_new, r_error) : nullptr;
	});
}
} //namespace

bool PetScript::apply_image(const std::shared_ptr<const ClassImage> &p_image, const Ref<PetScript> &p_base, bool p_report) {
	if (!p_image) {
		// The editor's script has errors: its placeholders keep what scenes
		// give them (_is_placeholder_fallback_enabled()), as GDScript's do
		// after a failed reload (modules/gdscript/gdscript.cpp:575-576, 811).
		set_image(nullptr);
		return false;
	}
	std::vector<std::pair<Ref<PetScript>, std::shared_ptr<const ClassImage>>> updates;
	String error;
	for (const Ref<PetScript> &script : loaded()) {
		// An inner class takes its image with its file's, and a pending script
		// compiles against this one when asked.
		if (script.ptr() == this || !script->inner_path.is_empty() || script->is_pending()) {
			continue;
		}
		const auto old = script->get_image();
		bool dependent = old && depends_on(*old, p_image->path);
#ifdef TOOLS_ENABLED
		if (!old && Engine::get_singleton()->is_editor_hint()) {
			dependent = script_extends(script->get_script_path(), script->_get_source_code(), p_image->path);
		}
#endif
		if (!dependent) {
			continue;
		}
		std::shared_ptr<const ClassImage> next;
#ifdef TOOLS_ENABLED
		if (Engine::get_singleton()->is_editor_hint()) {
			// Declarations of unsaved text give theirs only, which leave the
			// instances their code.
			const bool declarations = p_image->module.declarations_only || (old && old->module.declarations_only);
			next = compile_script(script->get_script_path(), script->_get_source_code(), nullptr, p_report, declarations ? compiler::CheckMode::Declarations : compiler::CheckMode::Program);
		} else
#endif
		{
			next = rebased(old, p_image, error);
			if (!next || !next->same_declarations(*old)) {
				PetLanguage::get_singleton()->reloads_refused = true;
				WARN_PRINT("Inherited declarations changed; restart the game. " + error);
				return false;
			}
		}
		updates.emplace_back(script, next);
	}
	set_image(p_image, p_base);
	for (const auto &update : updates) {
		update.first->set_image(update.second);
	}
	return true;
}

void PetScript::instance_made(PetInstance *p_instance) {
	std::lock_guard<std::mutex> lock(mutex);
	instances.insert(p_instance);
}

void PetScript::instance_freed(PetInstance *p_instance) {
	std::lock_guard<std::mutex> lock(mutex);
	instances.erase(p_instance);
}

bool PetScript::is_visible(const ClassImage &p_image, const bytecode::Member &p_member) {
	uint32_t type = p_member.type;
	while (p_image.module.types[type].kind == bytecode::TypeKind::Option) {
		type = p_image.module.types[type].element;
	}
	const bytecode::TypeKind kind = p_image.module.types[type].kind;
	const bool container = kind == bytecode::TypeKind::Array || kind == bytecode::TypeKind::Dictionary;
	return p_member.is_pub && !(container && bytecode::is_boxed(p_image.module.types, type));
}

int PetScript::find_visible_function(const ClassImage &p_image, const StringName &p_name) {
	const int index = p_image.find_function(p_name);
	return index >= 0 && is_visible(p_image.module.functions[index]) ? index : -1;
}

bool PetScript::_editor_can_reload_from_file() {
	return true;
}

void PetScript::placeholder_freed(PetPlaceholder *p_placeholder) {
	std::lock_guard<std::mutex> lock(mutex);
	placeholders.erase(p_placeholder);
}

void PetScript::update_warnings() {
	std::vector<uint64_t> owners;
	{
		std::lock_guard<std::mutex> lock(scripts_mutex);
		for (PetScript *script : scripts) {
			std::lock_guard<std::mutex> placeholders_lock(script->mutex);
			for (PetPlaceholder *placeholder : script->placeholders) {
				owners.push_back(placeholder->owner->get_instance_id());
			}
		}
	}
	for (const uint64_t owner : owners) {
		if (Node *node = Object::cast_to<Node>(ObjectDB::get_instance(owner))) {
			node->update_configuration_warnings();
		}
	}
}

std::vector<Ref<PetScript>> PetScript::loaded() {
	std::vector<Ref<PetScript>> live;
	std::lock_guard<std::mutex> lock(scripts_mutex);
	for (PetScript *script : scripts) {
		// A script whose last reference went on another thread is still listed
		// until its destructor takes the lock; it gives a null Ref.
		Ref<PetScript> ref(script);
		if (ref.is_valid()) {
			live.push_back(ref);
		}
	}
	return live;
}

void PetScript::clear_values() {
	if (is_pending()) {
		return;
	}
	std::vector<std::shared_ptr<const ClassImage>> images;
	{
		std::lock_guard<std::mutex> lock(mutex);
		images.swap(linked_before);
		const std::shared_ptr<const ClassImage> &current = image ? image : last_good;
		if (current && std::find(images.begin(), images.end(), current) == images.end()) {
			images.push_back(current);
		}
	}
	// An inner class's script holds its file's image, which may outlive the
	// file's script and link the inner class's.
	for (const std::shared_ptr<const ClassImage> &each : images) {
		(each->file_image ? *each->file_image : *each).clear_values();
	}
}

std::vector<std::pair<String, Site>> PetScript::live_instances() {
	std::vector<std::pair<String, Site>> made;
#ifdef DEBUG_ENABLED
	std::lock_guard<std::mutex> lock(scripts_mutex);
	for (PetScript *script : scripts) {
		std::lock_guard<std::mutex> instances_lock(script->mutex);
		for (PetInstance *instance : script->instances) {
			const std::shared_ptr<const ClassImage> image = instance->current_image();
			made.emplace_back(image->global_name == StringName() ? image->path : String(image->global_name), instance->storage->made);
		}
	}
#endif
	return made;
}

bool PetScript::_can_instantiate() const {
#if GODOT_VERSION_MINOR < 5
	if (retiring) {
		return false;
	}
#endif
	const std::shared_ptr<const ClassImage> current = get_image();
	if (!current || current->module.is_abstract || !runs_attached(*current)) {
		return false;
	}
	const std::shared_ptr<const ClassImage> runnable = runnable_image();
	return runnable && !runnable->module.declarations_only;
}

Ref<Script> PetScript::_get_base_script() const {
	{
		std::lock_guard<std::mutex> lock(mutex);
		if (base_script.is_valid()) {
			return base_script;
		}
	}
	const auto current = get_image();
	String path = current ? to_godot(current->module.base_script) : String();
#ifdef TOOLS_ENABLED
	if (!current && Engine::get_singleton()->is_editor_hint()) {
		path = script_base_path(get_script_path(), _get_source_code());
	}
#endif
	if (path.is_empty()) {
		return Ref<Script>();
	}
	thread_local std::set<String> resolving;
	if (!resolving.insert(path).second) {
		return Ref<Script>();
	}
	Ref<PetScript> base = load_resource(path);
	resolving.erase(path);
	if (base.ptr() == this) {
		return Ref<Script>();
	}
	std::lock_guard<std::mutex> lock(mutex);
	base_script = base;
	return base_script;
}

StringName PetScript::_get_global_name() const {
	const std::shared_ptr<const ClassImage> current = get_image();
	return current ? current->global_name : StringName(header.class_name);
}

bool PetScript::_inherits_script(const Ref<Script> &p_script) const {
	if (p_script.ptr() == this) {
		return true;
	}
	const Ref<PetScript> other = p_script;
	if (other.is_null()) {
		return false;
	}
	const std::shared_ptr<const ClassImage> snapshot = get_image();
	for (const ClassImage *current = snapshot.get(); current; current = current->base.get()) {
		if (current->path == other->get_script_path()) {
			return true;
		}
	}
	return false;
}

StringName PetScript::_get_instance_base_type() const {
	const std::shared_ptr<const ClassImage> current = get_image();
#ifdef TOOLS_ENABLED
	if (!current && Engine::get_singleton()->is_editor_hint()) {
		return StringName(script_native_base(get_script_path(), _get_source_code()));
	}
#endif
	return current ? current->base_class : StringName("RefCounted");
}

void *PetScript::_instance_create(Object *p_for_object) const {
	const std::shared_ptr<const ClassImage> current = runnable_image();
	ERR_FAIL_COND_V_MSG(!current, nullptr, get_script_path() + " has errors and cannot be instantiated.");
	ERR_FAIL_COND_V_MSG(current->module.declarations_only, nullptr, get_script_path() + " was only described for the editor; it runs once the project is built.");
	if (!ClassDBSingleton::get_singleton()->is_parent_class(p_for_object->get_class(), current->base_class)) {
		ERR_PRINT(vformat("%s extends %s and cannot be attached to %s.", get_script_path(), current->base_class, p_for_object->get_class()));
		return nullptr;
	}
	return create_instance(const_cast<PetScript *>(this), current, p_for_object);
}

void *PetScript::_placeholder_instance_create(Object *p_for_object) const {
	PetPlaceholder *placeholder = memnew(PetPlaceholder(const_cast<PetScript *>(this), p_for_object));
	{
		std::lock_guard<std::mutex> lock(mutex);
		placeholders.insert(placeholder);
	}
	return gdextension_interface::script_instance_create3(&PetPlaceholder::info, placeholder);
}

bool PetScript::_has_source_code() const {
	return !source.is_empty();
}

String PetScript::_get_source_code() const {
	return source;
}

void PetScript::_set_source_code(const String &p_code) {
	source = p_code;
	header = parse_header(p_code);
}

Error PetScript::_reload(bool p_keep_state) {
	if (!inner_path.is_empty()) {
		return OK; // Its file's script reloads it.
	}
	const String path = get_script_path();
#ifdef TOOLS_ENABLED
	if (Engine::get_singleton()->is_editor_hint()) {
		described = source;
		return apply_image(compile_script(path, source, nullptr, true)) ? OK : ERR_PARSE_ERROR;
	}
#endif
	// Only function bodies change in a running game. After any other change
	// it keeps the code it has, for this script and every later reload, so
	// that a class has one version in a run (spec §12.4). The refusal said
	// so; a later reload reads nothing, as its bytecode may be one the editor
	// could not compile against the files then.
	PetLanguage *language = PetLanguage::get_singleton();
	if (language->reloads_refused) {
		return OK;
	}
	// In the game, the editor has already compiled the new source into the cache.
	if (!FileAccess::file_exists(path)) {
		return OK; // An exported game has no sources to reload from.
	}
	const String new_source = FileAccess::get_file_as_string(path);
	String error;
	Ref<PetScript> base;
	const std::shared_ptr<const ClassImage> loaded = load_compiled(cache_path(path), path, &new_source, error, &base);
	if (!loaded) {
		ERR_PRINT(vformat("%s %s", path, error));
		return ERR_FILE_CORRUPT;
	}
	const std::shared_ptr<const ClassImage> current = get_image();
	if (current && !loaded->same_declarations(*current)) {
		language->reloads_refused = true;
		WARN_PRINT(vformat("%s: more than function bodies changed, so the running game keeps its code, and reloads no script until it runs again.", path));
		return OK;
	}
	source = new_source;
	return apply_image(loaded, base) ? OK : ERR_INVALID_DATA;
}

StringName PetScript::_get_doc_class_name() const {
#ifdef TOOLS_ENABLED
	return class_doc_name(get_script_path());
#else
	return StringName();
#endif
}

TypedArray<Dictionary> PetScript::_get_documentation() const {
#ifdef TOOLS_ENABLED
	// Its file's script has the documentation of the inner classes too, as
	// GDScript's has (modules/gdscript/gdscript.cpp:472-474).
	if (inner_path.is_empty()) {
		return script_documentation(get_path(), source);
	}
#endif
	return TypedArray<Dictionary>();
}

String PetScript::_get_class_icon_path() const {
	return header_icon_path(header, get_script_path());
}

bool PetScript::_has_method(const StringName &p_method) const {
	const std::shared_ptr<const ClassImage> current = get_image();
	return current && (find_visible_function(*current, p_method) >= 0 || (p_method == init_name() && constructible(*current)));
}

bool PetScript::_has_static_method(const StringName &p_method) const {
	const std::shared_ptr<const ClassImage> current = get_image();
	return p_method == init_name() && current && constructible(*current);
}

Variant PetScript::_get_script_method_argument_count(const StringName &p_method) const {
	// One snapshot: a reload may replace the image between two reads.
	const std::shared_ptr<const ClassImage> current = get_image();
	const int index = current ? find_visible_function(*current, p_method) : -1;
	if (index < 0) {
		return Variant();
	}
	return int64_t(current->module.functions[index].fixed_params());
}

Dictionary PetScript::_get_method_info(const StringName &p_method) const {
	const std::shared_ptr<const ClassImage> current = get_image();
	if (!current) {
		return Dictionary();
	}
	if (p_method == init_name()) {
		// A static method with the parameters of the nearest _init(), returning
		// the class, which is how GDScript types `new` (spec §10.1).
		if (!constructible(*current)) {
			return Dictionary();
		}
		const StringName type_name = current->global_name == StringName() ? current->base_class : current->global_name;
		Dictionary method = current->user_init >= 0 ? function_info(*current, current->user_init) : method_dict(init_name(), Array(), Dictionary(), METHOD_FLAGS_DEFAULT);
		method["return"] = property_dict(Variant::OBJECT, StringName(), PROPERTY_USAGE_DEFAULT, type_name);
		// A rest parameter keeps METHOD_FLAG_VARARG, by which GDScript lets
		// more arguments through (modules/gdscript/gdscript_analyzer.cpp:6070, 6078; ed1daf0).
		method["flags"] = uint32_t(method["flags"]) | METHOD_FLAG_STATIC;
		return method;
	}
	const int index = find_visible_function(*current, p_method);
	return index >= 0 ? function_info(*current, index) : Dictionary();
}

// From the header in the editor, as _is_abstract(), without compiling.
bool PetScript::_is_tool() const {
	if (inner_path.is_empty() && Engine::get_singleton()->is_editor_hint()) {
		return header.is_tool;
	}
	const std::shared_ptr<const ClassImage> current = get_image();
	return current && current->module.is_tool;
}

bool PetScript::_is_valid() const {
	return bool(get_image());
}

// From the header, as the global class list has it, also while the script
// has errors; the engine then gives no object this script
// (core/object/object.cpp:976).
bool PetScript::_is_abstract() const {
	if (inner_path.is_empty() && Engine::get_singleton()->is_editor_hint()) {
		return header.is_abstract;
	}
	const std::shared_ptr<const ClassImage> current = get_image();
	return current && current->module.is_abstract;
}

ScriptLanguage *PetScript::_get_language() const {
	return PetLanguage::get_singleton();
}

// The engine checks a script's signal by name when this language connects or
// emits it too, so a non-pub one is found by the name only it uses, and is
// not listed (spec §10.5).
bool PetScript::_has_script_signal(const StringName &p_signal) const {
	const std::shared_ptr<const ClassImage> current = declared();
	if (!current) {
		return false;
	}
	for (const bytecode::SignalInfo &signal : current->module.signals) {
		if (p_signal == StringName(to_godot(bytecode::engine_signal_name(signal.name, signal.is_pub)))) {
			return true;
		}
	}
	return false;
}

TypedArray<Dictionary> PetScript::_get_script_signal_list() const {
	TypedArray<Dictionary> list;
	if (const std::shared_ptr<const ClassImage> current = declared()) {
		for (const bytecode::SignalInfo &signal : current->module.signals) {
			if (!signal.is_pub) {
				continue;
			}
			Array args;
			for (const bytecode::Slot &param : signal.params) {
				args.push_back(typed(value_dict(current->types[param.type], to_godot(param.name), PROPERTY_USAGE_DEFAULT), current->types[param.type]));
			}
			list.push_back(method_dict(to_godot(signal.name), args, property_dict(Variant::NIL, StringName(), PROPERTY_USAGE_DEFAULT), METHOD_FLAGS_DEFAULT));
		}
	}
	return list;
}

// Only in the editor's build, as GDScript's: an exported game reports no
// default, so what pack() and ResourceSaver store at run time is the same
// (modules/gdscript/gdscript.cpp:390-404, ed1daf0).
bool PetScript::_has_property_default_value(const StringName &p_property) const {
#ifdef TOOLS_ENABLED
	const std::shared_ptr<const ClassImage> current = declared();
	if (!current) {
		return false;
	}
	// A constant initial value is a default. Every export has one, as in
	// GDScript (modules/gdscript/gdscript.cpp:557-563), since a placeholder
	// takes a value only for a property that has a default
	// (core/object/script_language.cpp:680-707): None where code computes the
	// value or the scene must assign it, so that the scene stores only what was
	// set (spec §6.1, §7.5).
	const int index = current->find_member(p_property);
	if (index < 0 || !is_visible(*current, current->module.members[index])) {
		return false;
	}
	const bytecode::Member &member = current->module.members[index];
	return member.has_initial || member.is_export;
#else
	return false;
#endif
}

Variant PetScript::_get_property_default_value(const StringName &p_property) const {
	const std::shared_ptr<const ClassImage> current = declared();
	if (!current) {
		return Variant();
	}
	const int index = current->find_member(p_property);
	return index >= 0 ? initial_value(*current, size_t(index)) : Variant();
}

// The script editor gives the script its tab's text after each check that
// passes, and asks for the exports (editor/script/script_text_editor.cpp:874-878),
// as packing a scene asks too (scene/resources/packed_scene.cpp:982,
// scene/property_utils.cpp:156-161; ed1daf0). A text not compiled yet is
// compiled for its declarations, so that the placeholders take the members it
// declares, and those of the scripts extending it, as GDScript's do
// (modules/gdscript/gdscript.cpp:630-655; ed1daf0). Nothing is saved, so the
// game does not reload.
void PetScript::_update_exports() {
#ifdef TOOLS_ENABLED
	if (Engine::get_singleton()->is_editor_hint() && inner_path.is_empty() && source != described) {
		described = source;
		if (const std::shared_ptr<const ClassImage> compiled = compile_script(get_script_path(), source, nullptr, false, compiler::CheckMode::Declarations)) {
			apply_image(compiled, Ref<PetScript>(), false);
			return;
		}
	}
#endif
	update_placeholders();
}

void PetScript::update_placeholders() {
	if (!get_image()) {
		return; // The placeholders keep what they have (_is_placeholder_fallback_enabled()).
	}
	Vector<PetPlaceholder *> targets;
	{
		std::lock_guard<std::mutex> lock(mutex);
		for (PetPlaceholder *placeholder : placeholders) {
			targets.push_back(placeholder);
		}
	}
	for (PetPlaceholder *placeholder : targets) {
		placeholder->update(true);
	}
}

TypedArray<Dictionary> PetScript::_get_script_method_list() const {
	const std::shared_ptr<const ClassImage> current = get_image();
	return current ? visible_methods(*current) : TypedArray<Dictionary>();
}

TypedArray<Dictionary> PetScript::_get_script_property_list() const {
	const std::shared_ptr<const ClassImage> current = get_image();
	return current ? visible_properties(*current) : TypedArray<Dictionary>();
}

// Where Go to Method of the Node dock and of a method track goes
// (editor/script/script_editor_plugin.cpp:3590-3598; ed1daf0): the line of a
// function the class declares, from 1, as GDScript gives it
// (modules/gdscript/editor/gdscript_docgen.cpp:411).
int32_t PetScript::_get_member_line(const StringName &p_member) const {
	const std::shared_ptr<const ClassImage> current = declared();
	const int index = current ? current->find_function(p_member) : -1;
	if (index < 0 || current->module.functions[index].is_inherited) {
		return -1;
	}
	return int32_t(current->module.functions[index].line);
}

// The pub constants (spec §4.5, §10.5), which the debugger and GDScript's
// editor read (scene/debugger/scene_debugger_object.cpp:107-120,
// modules/gdscript/gdscript_editor.cpp:1358-1364).
Dictionary PetScript::_get_constants() const {
	Dictionary constants;
	if (const std::shared_ptr<const ClassImage> current = get_image()) {
		for (const bytecode::NamedConstant &constant : current->module.named_constants) {
			Variant value;
			const StringName name = to_godot(constant.name);
			if (pub_constant(*current, name, value)) {
				constants[name] = value;
			}
		}
		// And the pub inner classes, as GDScript lists its inner classes
		// (modules/gdscript/gdscript_compiler.cpp:3003).
		for (const std::shared_ptr<const ClassImage> &inner : current->inner_classes) {
			const StringName name = to_godot(inner->module.name);
			if (inner->module.is_pub) {
				constants[name] = get_inner_script(name);
			}
		}
	}
	return constants;
}

static bool declares_static(std::shared_ptr<const ClassImage> p_image, const StringName &p_name) {
	for (; p_image; p_image = p_image->base) {
		if (p_image->find_static(p_name) >= 0) {
			return true;
		}
	}
	return false;
}

// GDScript reads a constant of a class of another language by name from the
// script (modules/gdscript/gdscript_compiler.cpp:834-835,
// modules/gdscript/gdscript_vm.cpp:1260-1287), which Object::get asks after
// the script instance, which a script has none of (core/object/object.cpp:316-389).
bool PetScript::_get(const StringName &p_name, Variant &r_value) const {
	const std::shared_ptr<const ClassImage> current = get_image();
	if (!current) {
		return false;
	}
	if (pub_constant(*current, p_name, r_value)) {
		return true;
	}
	for (const std::shared_ptr<const ClassImage> &inner : current->inner_classes) {
		if (inner->module.is_pub && to_godot(inner->module.name) == String(p_name)) {
			r_value = get_inner_script(p_name);
			return true;
		}
	}
	// And its pub static variables, as GDScript's scripts give theirs
	// (modules/gdscript/gdscript.cpp:973-985; spec §4.8), which their
	// initializers give first, also in the editor (§12.6).
	return declares_static(current, p_name) && vm::get_static(runnable_image(), p_name, r_value);
}

bool PetScript::_set(const StringName &p_name, const Variant &p_value) {
	const std::shared_ptr<const ClassImage> current = get_image();
	return current && declares_static(current, p_name) && vm::set_static(runnable_image(), p_name, p_value);
}

TypedArray<StringName> PetScript::_get_members() const {
	TypedArray<StringName> members;
	if (const std::shared_ptr<const ClassImage> current = get_image()) {
		for (size_t i = 0; i < current->module.members.size(); i++) {
			if (is_visible(*current, current->module.members[i])) {
				members.push_back(current->member_names[i]);
			}
		}
	}
	return members;
}

// While the script has errors, placeholders keep the properties and values they
// had, and take any value a scene sets, so that saving the scene loses none, as
// for GDScript (modules/gdscript/gdscript.cpp:575-581,
// core/object/script_language.cpp:854-884).
bool PetScript::_is_placeholder_fallback_enabled() const {
	return !get_image();
}

// The methods with @rpc, as SceneRPCInterface reads them
// (modules/multiplayer/scene_rpc_interface.cpp:75-95).
Variant PetScript::_get_rpc_config() const {
	Dictionary config;
	const std::shared_ptr<const ClassImage> current = get_image();
	for (size_t i = 0; current && i < current->module.functions.size(); i++) {
		const bytecode::Rpc &rpc = current->module.functions[i].rpc;
		if (rpc.mode == 0) {
			continue;
		}
		Dictionary method;
		method["rpc_mode"] = rpc.mode;
		method["transfer_mode"] = rpc.transfer_mode;
		method["call_local"] = rpc.call_local;
		method["channel"] = rpc.channel;
		config[current->function_names[i]] = method;
	}
	return config;
}

// 4.7 no longer calls it (core/object/script_language.h:204, ed1daf0), but in
// 4.4 to 4.6 Script.instance_has() reaches it (4.4-stable:
// core/object/script_language.h:148), and 0.4 builds for those.
bool PetScript::_instance_has(Object *p_object) const {
	return find_instance(p_object) != nullptr;
}

PetInstance *PetScript::find_instance(Object *p_object) const {
	if (!p_object) {
		return nullptr;
	}
	std::lock_guard<std::mutex> lock(mutex);
	for (PetInstance *instance : instances) {
		if (instance->owner == p_object->_owner) {
			return instance;
		}
	}
	return nullptr;
}

bool PetScript::has_placeholder(Object *p_object) const {
	std::lock_guard<std::mutex> lock(mutex);
	for (const PetPlaceholder *placeholder : placeholders) {
		if (placeholder->owner == p_object) {
			return true;
		}
	}
	return false;
}

} // namespace petrichor
