#pragma once

#include "adapter/engine.h"

#include <godot_cpp/classes/script.hpp>
#include <godot_cpp/classes/script_language_extension.hpp>

// The language's registration with the engine. It completes no code and has no
// debugging yet: each of these answers as a language without that feature does.

namespace petrichor {

class PetLanguage : public godot::ScriptLanguageExtension {
	GDCLASS(PetLanguage, godot::ScriptLanguageExtension);

	static PetLanguage *singleton;

protected:
	static void _bind_methods() {}

public:
	static PetLanguage *get_singleton() { return singleton; }

	PetLanguage() { singleton = this; }
	~PetLanguage() { singleton = singleton == this ? nullptr : singleton; }

	godot::String _get_name() const override { return "Petrichor"; }
	void _init() override {}
	godot::String _get_type() const override { return "PetScript"; }
	godot::String _get_extension() const override { return "pet"; }
	void _finish() override {}

	godot::PackedStringArray _get_reserved_words() const override;
	bool _is_control_flow_keyword(const godot::String &p_keyword) const override;
	godot::PackedStringArray _get_comment_delimiters() const override { return godot::PackedStringArray({ "#" }); }
	godot::PackedStringArray _get_doc_comment_delimiters() const override { return godot::PackedStringArray({ "##" }); }
	godot::PackedStringArray _get_string_delimiters() const override { return godot::PackedStringArray({ "\" \"", "' '", "\"\"\" \"\"\"", "''' '''" }); }
	godot::Ref<godot::Script> _make_template(const godot::String &p_template, const godot::String &p_class_name, const godot::String &p_base_class_name) const override;
	godot::TypedArray<godot::Dictionary> _get_built_in_templates(const godot::StringName &p_object) const override;
	bool _is_using_templates() override { return true; }
	godot::Dictionary _validate(const godot::String &, const godot::String &, bool, bool, bool, bool) const override;
	godot::String _validate_path(const godot::String &) const override { return godot::String(); }
	bool _supports_builtin_mode() const override { return false; }
	bool _supports_documentation() const override { return false; }
	bool _can_inherit_from_file() const override { return true; }
	int32_t _find_function(const godot::String &p_function, const godot::String &p_code) const override;
	godot::String _make_function(const godot::String &p_class_name, const godot::String &p_function_name, const godot::PackedStringArray &p_function_args) const override;
	bool _can_make_function() const override { return true; }
	godot::Error _open_in_external_editor(const godot::Ref<godot::Script> &, int32_t, int32_t) override { return godot::ERR_UNAVAILABLE; }
	bool _overrides_external_editor() override { return false; }
	godot::Dictionary _complete_code(const godot::String &, const godot::String &, godot::Object *) const override;
	godot::Dictionary _lookup_code(const godot::String &, const godot::String &, const godot::String &, godot::Object *) const override;
	godot::String _auto_indent_code(const godot::String &p_code, int32_t, int32_t) const override { return p_code; }
	// The engine names the autoloads so: in a game with the one, first each
	// name and then its node (main/main.cpp:4550-4606; 6b1d992), and in the
	// editor with the others.
	void _add_global_constant(const godot::StringName &p_name, const godot::Variant &p_value) override { set_autoload(p_name, p_value); }
	void _add_named_global_constant(const godot::StringName &p_name, const godot::Variant &p_value) override { set_autoload(p_name, p_value); }
	void _remove_named_global_constant(const godot::StringName &p_name) override { set_autoload(p_name, godot::Variant()); }

	void _thread_enter() override {}
	void _thread_exit() override {}

	godot::String _debug_get_error() const override { return godot::String(); }
	int32_t _debug_get_stack_level_count() const override { return 0; }
	int32_t _debug_get_stack_level_line(int32_t) const override { return -1; }
	godot::String _debug_get_stack_level_function(int32_t) const override { return godot::String(); }
	godot::String _debug_get_stack_level_source(int32_t) const override { return godot::String(); }
	godot::Dictionary _debug_get_stack_level_locals(int32_t, int32_t, int32_t) override { return godot::Dictionary(); }
	godot::Dictionary _debug_get_stack_level_members(int32_t, int32_t, int32_t) override { return godot::Dictionary(); }
	void *_debug_get_stack_level_instance(int32_t) override { return nullptr; }
	godot::Dictionary _debug_get_globals(int32_t, int32_t) override { return godot::Dictionary(); }
	godot::String _debug_parse_stack_level_expression(int32_t, const godot::String &, int32_t, int32_t) override { return godot::String(); }
	godot::TypedArray<godot::Dictionary> _debug_get_current_stack_info() override { return {}; }

	void _reload_all_scripts() override {}
	void _reload_scripts(const godot::Array &, bool) override {}
	void _reload_tool_script(const godot::Ref<godot::Script> &, bool) override {}

	godot::PackedStringArray _get_recognized_extensions() const override { return godot::PackedStringArray({ "pet" }); }
	godot::TypedArray<godot::Dictionary> _get_public_functions() const override { return {}; }
	godot::Dictionary _get_public_constants() const override { return godot::Dictionary(); }
	godot::TypedArray<godot::Dictionary> _get_public_annotations() const override { return {}; }

	void _profiling_start() override {}
	void _profiling_stop() override {}
	void _profiling_set_save_native_calls(bool) override {}
	int32_t _profiling_get_accumulated_data(godot::ScriptLanguageExtensionProfilingInfo *, int32_t) override { return 0; }
	int32_t _profiling_get_frame_data(godot::ScriptLanguageExtensionProfilingInfo *, int32_t) override { return 0; }

	void _frame() override;

	bool _handles_global_class_type(const godot::String &p_type) const override { return p_type == "PetScript"; }
	godot::Dictionary _get_global_class_name(const godot::String &p_path) const override;
};

} // namespace petrichor
