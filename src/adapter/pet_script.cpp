#include "adapter/pet_script.h"

#include "adapter/exec_test.h"
#include "adapter/pet_language.h"
#include "adapter/runtime.h"

#include <godot_cpp/classes/file_access.hpp>
#include <godot_cpp/core/class_db.hpp>
#include <godot_cpp/core/error_macros.hpp>
#include <godot_cpp/godot.hpp>

#include <set>

using namespace godot;

namespace petrichor {

namespace {

struct Instance {
	Object *owner;
	Ref<PetScript> script;
};

Instance *self(GDExtensionScriptInstanceDataPtr p_instance) {
	return static_cast<Instance *>(p_instance);
}

const StringName &as_name(GDExtensionConstStringNamePtr p_name) {
	return *reinterpret_cast<const StringName *>(p_name);
}

void call(Instance *p_instance, int32_t p_entry, const Variant **p_args, int p_count, Variant &r_return, GDExtensionCallError &r_error) {
	r_return = Runtime::get().call(p_instance->script->image, uint32_t(p_entry), p_instance->owner, p_args, p_count, r_error);
}

GDExtensionScriptInstanceInfo3 instance_info() {
	GDExtensionScriptInstanceInfo3 info = {};
	info.set_func = [](GDExtensionScriptInstanceDataPtr, GDExtensionConstStringNamePtr, GDExtensionConstVariantPtr) -> GDExtensionBool { return false; };
	info.get_func = [](GDExtensionScriptInstanceDataPtr, GDExtensionConstStringNamePtr, GDExtensionVariantPtr) -> GDExtensionBool { return false; };
	// Editor builds ask for these after every other lookup by name has
	// failed, and read an uninitialized bool without them
	// (core/object/object.cpp:289-293, 364-368; ed1daf0).
	info.set_fallback_func = info.set_func;
	info.get_fallback_func = info.get_func;
	info.get_property_list_func = [](GDExtensionScriptInstanceDataPtr, uint32_t *r_count) -> const GDExtensionPropertyInfo * {
		*r_count = 0;
		return nullptr;
	};
	info.free_property_list_func = [](GDExtensionScriptInstanceDataPtr, const GDExtensionPropertyInfo *, uint32_t) {};
	info.get_owner_func = [](GDExtensionScriptInstanceDataPtr p_instance) -> GDExtensionObjectPtr { return self(p_instance)->owner->_owner; };
	info.get_method_list_func = [](GDExtensionScriptInstanceDataPtr, uint32_t *r_count) -> const GDExtensionMethodInfo * {
		*r_count = 0;
		return nullptr;
	};
	info.free_method_list_func = [](GDExtensionScriptInstanceDataPtr, const GDExtensionMethodInfo *, uint32_t) {};
	info.get_property_type_func = [](GDExtensionScriptInstanceDataPtr, GDExtensionConstStringNamePtr, GDExtensionBool *r_is_valid) -> GDExtensionVariantType {
		*r_is_valid = false;
		return GDEXTENSION_VARIANT_TYPE_NIL;
	};
	info.validate_property_func = [](GDExtensionScriptInstanceDataPtr, GDExtensionPropertyInfo *) -> GDExtensionBool { return false; };
	info.has_method_func = [](GDExtensionScriptInstanceDataPtr p_instance, GDExtensionConstStringNamePtr p_name) -> GDExtensionBool {
		return self(p_instance)->script->find(as_name(p_name)) >= 0;
	};
	info.get_method_argument_count_func = [](GDExtensionScriptInstanceDataPtr p_instance, GDExtensionConstStringNamePtr p_name, GDExtensionBool *r_is_valid) -> GDExtensionInt {
		const Variant count = self(p_instance)->script->_get_script_method_argument_count(as_name(p_name));
		*r_is_valid = count.get_type() == Variant::INT;
		return int64_t(count);
	};
	info.call_func = [](GDExtensionScriptInstanceDataPtr p_instance, GDExtensionConstStringNamePtr p_method, const GDExtensionConstVariantPtr *p_args, GDExtensionInt p_count, GDExtensionVariantPtr r_return, GDExtensionCallError *r_error) {
		const int32_t entry = self(p_instance)->script->find(as_name(p_method));
		if (entry < 0) {
			r_error->error = GDEXTENSION_CALL_ERROR_INVALID_METHOD;
			return;
		}
		call(self(p_instance), entry, reinterpret_cast<const Variant **>(const_cast<GDExtensionConstVariantPtr *>(p_args)), int(p_count), *reinterpret_cast<Variant *>(r_return), *r_error);
	};
	info.notification_func = [](GDExtensionScriptInstanceDataPtr p_instance, int32_t p_what, GDExtensionBool) {
		PetExecTest::mark_stack();
		static const StringName notification("_notification");
		const int32_t entry = self(p_instance)->script->find(notification);
		if (entry < 0) {
			return;
		}
		const Variant what = int64_t(p_what);
		const Variant *args[] = { &what };
		Variant result;
		GDExtensionCallError error;
		call(self(p_instance), entry, args, 1, result, error);
	};
	info.to_string_func = [](GDExtensionScriptInstanceDataPtr, GDExtensionBool *r_is_valid, GDExtensionStringPtr) { *r_is_valid = false; };
	// Without it the engine answers false, and a RefCounted owner is never
	// freed (docs/engine-facts.md, script_instance_create3).
	info.refcount_decremented_func = [](GDExtensionScriptInstanceDataPtr) -> GDExtensionBool { return true; };
	info.get_script_func = [](GDExtensionScriptInstanceDataPtr p_instance) -> GDExtensionObjectPtr { return self(p_instance)->script->_owner; };
	info.is_placeholder_func = [](GDExtensionScriptInstanceDataPtr) -> GDExtensionBool { return false; };
	info.get_language_func = [](GDExtensionScriptInstanceDataPtr) -> GDExtensionScriptLanguagePtr { return PetLanguage::get_singleton()->_owner; };
	info.free_func = [](GDExtensionScriptInstanceDataPtr p_instance) { memdelete(self(p_instance)); };
	return info;
}

const GDExtensionScriptInstanceInfo3 INSTANCE_INFO = instance_info();

} // namespace

void PetScript::_bind_methods() {
	ClassDB::bind_vararg_method(METHOD_FLAGS_DEFAULT, "new", &PetScript::_new, MethodInfo(Variant::OBJECT, "new"));
}

Variant PetScript::_new(const Variant **p_args, GDExtensionInt p_count, GDExtensionCallError &r_error) {
	r_error.error = GDEXTENSION_CALL_OK;
	if (p_count != 0) {
		r_error.error = GDEXTENSION_CALL_ERROR_TOO_MANY_ARGUMENTS;
		r_error.expected = 0;
		return Variant();
	}
	Variant object = ClassDB::instantiate(base);
	Object *o = object;
	ERR_FAIL_NULL_V(o, Variant());
	o->set_script(this);
	return object;
}

int32_t PetScript::find(const StringName &p_method) const {
	return image ? image->find_entry(String(p_method).utf8().get_data()) : -1;
}

void *PetScript::_instance_create(Object *p_for_object) const {
	Instance *instance = memnew(Instance);
	instance->owner = p_for_object;
	instance->script = Ref<PetScript>(this);
	return gdextension_interface::script_instance_create3(&INSTANCE_INFO, instance);
}

bool PetScript::_instance_has(Object *p_object) const {
	return p_object && p_object->get_script() == Variant(this);
}

Variant PetScript::_get_script_method_argument_count(const StringName &p_method) const {
	const int32_t entry = find(p_method);
	if (entry < 0) {
		return Variant();
	}
	const k::Entry &e = image->program().entries[uint32_t(entry)];
	int64_t count = 0;
	for (const auto &[var, type] : e.blocks[0].params) {
		k::TyId inner;
		const exec::ValueKind kind = image->kind(type, inner);
		count += kind != exec::ValueKind::CTX && !(kind == exec::ValueKind::OBJECT && image->str(e.vars[var]) == "self");
	}
	return count;
}

Dictionary PetScript::_get_method_info(const StringName &p_method) const {
	Dictionary info;
	if (find(p_method) >= 0) {
		info["name"] = p_method;
	}
	return info;
}

ScriptLanguage *PetScript::_get_language() const {
	return PetLanguage::get_singleton();
}

TypedArray<Dictionary> PetScript::_get_script_method_list() const {
	TypedArray<Dictionary> list;
	for (size_t i = 0; image && i < image->program().entries.size(); i++) {
		Dictionary method;
		method["name"] = String(image->entry(uint32_t(i)).name.c_str());
		list.push_back(method);
	}
	return list;
}

bool PetLoader::unadmitted = false;

PackedStringArray PetLoader::_get_recognized_extensions() const {
	return PackedStringArray({ "petk" });
}

bool PetLoader::_handles_type(const StringName &p_type) const {
	return p_type == StringName("Script") || p_type == PetScript::get_class_static();
}

String PetLoader::_get_resource_type(const String &p_path) const {
	if (p_path.get_extension().to_lower() != "petk") {
		return String();
	}
	return PetScript::get_class_static();
}

Variant PetLoader::_load(const String &p_path, const String &p_original_path, bool p_use_sub_threads, int32_t p_cache_mode) const {
	const PackedByteArray bytes = FileAccess::get_file_as_bytes(p_path);
	if (FileAccess::get_open_error() != OK) {
		return FileAccess::get_open_error();
	}
	exec::LoadError error;
	std::shared_ptr<const exec::Image> image = exec::load(bytes.ptr(), size_t(bytes.size()), Runtime::get(), !unadmitted, error);
	if (!image) {
		ERR_PRINT(vformat("%s does not load: %s", p_original_path, String(error.detail.c_str())));
		return ERR_FILE_CORRUPT;
	}
	// The class of every parameter named self.
	std::set<std::string> bases;
	for (const k::Entry &e : image->program().entries) {
		for (const auto &[var, type] : e.blocks[0].params) {
			k::TyId inner;
			if (image->str(e.vars[var]) == "self" && image->kind(type, inner) == exec::ValueKind::OBJECT) {
				bases.insert(image->type_text(type));
			}
		}
	}
	if (bases.size() > 1) {
		ERR_PRINT(vformat("%s: the entries take self of different classes", p_original_path));
		return ERR_FILE_CORRUPT;
	}
	Ref<PetScript> script;
	script.instantiate();
	script->image = std::move(image);
	if (bases.empty()) {
		script->base = "RefCounted";
	} else {
		script->base = StringName(bases.begin()->c_str());
	}
	return script;
}

} // namespace petrichor
