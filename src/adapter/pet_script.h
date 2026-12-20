#pragma once

#include "exec/exec.h"

#include <godot_cpp/classes/resource_format_loader.hpp>
#include <godot_cpp/classes/script_extension.hpp>
#include <godot_cpp/classes/script_language.hpp>

#include <memory>

// A script whose code is a Core-K artifact (.petk), until the front end
// compiles .pet: its methods are the program's entries. A parameter of type
// Ctx takes the entry's context, one named self the object the script is
// attached to, whose class is the base of the script (RefCounted when no
// entry has a self).

namespace petrichor {

class PetScript : public godot::ScriptExtension {
	GDCLASS(PetScript, godot::ScriptExtension);

protected:
	static void _bind_methods();

public:
	std::shared_ptr<const exec::Image> image;

	// An object of the base class with this script, as GDScript's new().
	godot::Variant _new(const godot::Variant **p_args, GDExtensionInt p_count, GDExtensionCallError &r_error);
	godot::StringName base;

	int32_t find(const godot::StringName &p_method) const;

	bool _editor_can_reload_from_file() override { return false; }
	bool _can_instantiate() const override { return image != nullptr; }
	godot::Ref<godot::Script> _get_base_script() const override { return godot::Ref<godot::Script>(); }
	godot::StringName _get_global_name() const override { return godot::StringName(); }
	bool _inherits_script(const godot::Ref<godot::Script> &p_script) const override { return p_script.ptr() == this; }
	godot::StringName _get_instance_base_type() const override { return base; }
	void *_instance_create(godot::Object *p_for_object) const override;
	void *_placeholder_instance_create(godot::Object *p_for_object) const override { return nullptr; }
	bool _instance_has(godot::Object *p_object) const override;
	bool _has_source_code() const override { return false; }
	godot::String _get_source_code() const override { return godot::String(); }
	void _set_source_code(const godot::String &p_code) override {}
	godot::Error _reload(bool p_keep_state) override { return godot::OK; }
	godot::StringName _get_doc_class_name() const override { return godot::StringName(); }
	godot::TypedArray<godot::Dictionary> _get_documentation() const override { return {}; }
	godot::String _get_class_icon_path() const override { return godot::String(); }
	bool _has_method(const godot::StringName &p_method) const override { return find(p_method) >= 0; }
	bool _has_static_method(const godot::StringName &p_method) const override { return false; }
	godot::Variant _get_script_method_argument_count(const godot::StringName &p_method) const override;
	godot::Dictionary _get_method_info(const godot::StringName &p_method) const override;
	bool _is_tool() const override { return false; }
	bool _is_valid() const override { return image != nullptr; }
	bool _is_abstract() const override { return false; }
	godot::ScriptLanguage *_get_language() const override;
	bool _has_script_signal(const godot::StringName &p_signal) const override { return false; }
	godot::TypedArray<godot::Dictionary> _get_script_signal_list() const override { return {}; }
	bool _has_property_default_value(const godot::StringName &p_property) const override { return false; }
	godot::Variant _get_property_default_value(const godot::StringName &p_property) const override { return godot::Variant(); }
	void _update_exports() override {}
	godot::TypedArray<godot::Dictionary> _get_script_method_list() const override;
	godot::TypedArray<godot::Dictionary> _get_script_property_list() const override { return {}; }
	int32_t _get_member_line(const godot::StringName &p_member) const override { return -1; }
	godot::Dictionary _get_constants() const override { return godot::Dictionary(); }
	godot::TypedArray<godot::StringName> _get_members() const override { return {}; }
	bool _is_placeholder_fallback_enabled() const override { return false; }
	godot::Variant _get_rpc_config() const override { return godot::Variant(); }
};

class PetLoader : public godot::ResourceFormatLoader {
	GDCLASS(PetLoader, godot::ResourceFormatLoader);

protected:
	static void _bind_methods() {}

public:
	// Tests of programs outside the checker's subset turn this on
	// (PetExecTest.allow_unadmitted).
	static bool unadmitted;

	godot::PackedStringArray _get_recognized_extensions() const override;
	bool _handles_type(const godot::StringName &p_type) const override;
	godot::String _get_resource_type(const godot::String &p_path) const override;
	godot::Variant _load(const godot::String &p_path, const godot::String &p_original_path, bool p_use_sub_threads, int32_t p_cache_mode) const override;
};

} // namespace petrichor
