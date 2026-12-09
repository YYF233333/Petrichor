#pragma once

#include "runtime/vm.h"

#include <godot_cpp/classes/script_extension.hpp>
#include <godot_cpp/classes/script_language.hpp>
#include <godot_cpp/templates/hash_map.hpp>
#include <godot_cpp/templates/hash_set.hpp>

#include <atomic>
#include <memory>
#include <mutex>

namespace petrichor {

struct PetInstance;
struct PetPlaceholder;

// The class header: `class_name` and `@icon`, read without compiling, for the
// editor's global class list.
struct PetHeader {
	godot::String class_name;
	godot::String icon; // As written, which may be relative to the script.
	bool is_abstract = false;
	bool is_tool = false;
};

// Whether the class or an inner class has static variables or _static_init().
bool has_statics(const ClassImage &p_image);

PetHeader parse_header(const godot::String &p_source);
// The path of the class's icon, relative to the script's directory unless
// it is absolute, as in GDScript (modules/gdscript/gdscript_parser.cpp:4476-4484).
godot::String header_icon_path(const PetHeader &p_header, const godot::String &p_path);

// A script of this language. Its compiled class (ClassImage) comes from the
// compiler in the editor, and from the bytecode cache or the exported package
// in the game (architecture §2.4).
class PetScript : public godot::ScriptExtension {
	GDCLASS(PetScript, godot::ScriptExtension);

	godot::String source;
	godot::String described; // The source the editor last compiled, which `image` describes then.
	std::shared_ptr<const ClassImage> image; // Null while the script has errors.
	// The last image, whose declarations stand in while the script has errors.
	std::shared_ptr<const ClassImage> last_good;
	// Images it had that links point to (linked_image()).
	std::vector<std::shared_ptr<const ClassImage>> linked_before;
	PetHeader header;
	mutable godot::Ref<PetScript> base_script;

	// An inner class's script (spec §4.1) has no resource path but this one:
	// its file's followed by "::" and its names.
	godot::String inner_path;
	// Those of the inner classes, which take their images with this one's.
	godot::HashMap<godot::StringName, godot::Ref<PetScript>> inner_scripts;

	mutable std::mutex mutex;
	mutable godot::HashSet<PetInstance *> instances;
	mutable godot::HashSet<PetPlaceholder *> placeholders;

	// A script loaded in the editor is pending until the first question about
	// it compiles it (compile_pending()).
	enum class CompileState : uint8_t {
		Compiled,
		Pending,
		Compiling,
	};
	mutable std::atomic<CompileState> compile_state{ CompileState::Compiled };
	mutable std::recursive_mutex compiling; // Around the compile and each image set.
	void compile_pending() const;
	// Set when compile_in_full() failed, until the script gets another image.
	bool full_failed = false;
	void compile_in_full();

	void update_inner_scripts(const std::shared_ptr<const ClassImage> &p_image);
	void update_placeholders();
	void retire(const std::vector<PetInstance *> &p_instances);

protected:
	static void _bind_methods();
	bool _get(const godot::StringName &p_name, godot::Variant &r_value) const;
	bool _set(const godot::StringName &p_name, const godot::Variant &p_value);

public:
	// The path the bytecode names the class by: the resource path, or an inner
	// class's own.
	godot::String get_script_path() const;
	// The script of an inner class by its name; null when there is none.
	godot::Ref<PetScript> get_inner_script(const godot::StringName &p_name) const;
	std::shared_ptr<const ClassImage> get_image() const;
	// The image, which the script keeps when it gets another, until it goes
	// itself, so that a link may point to it without holding it (architecture §2.2).
	std::shared_ptr<const ClassImage> linked_image() const;
	// The image, or while the script has errors the last one, which gives the
	// defaults and the signals: a scene saved then keeps what the script declared,
	// as GDScript keeps them (modules/gdscript/gdscript.cpp:546-548, 575-578; ed1daf0).
	std::shared_ptr<const ClassImage> declared() const;
	// The image, which in the editor first compiles in full, as code of the
	// class is about to run (architecture §2.4); null while it has errors, and
	// one of declarations only when the full compile fails.
	std::shared_ptr<const ClassImage> runnable_image() const;
	bool is_pending() const { return compile_state == CompileState::Pending; }

	// The source as loaded, with its compiled class; in the editor without one,
	// as the script compiles when it is first asked about.
	void set_loaded(const godot::String &p_source, const std::shared_ptr<const ClassImage> &p_image, const godot::Ref<PetScript> &p_base = {});
	// The class compiled from the current source; null while it has errors.
	void set_image(const std::shared_ptr<const ClassImage> &p_image, const godot::Ref<PetScript> &p_base = {});
	// With `p_report`, the errors of the scripts that extend it, compiled again
	// in the editor, are printed.
	bool apply_image(const std::shared_ptr<const ClassImage> &p_image, const godot::Ref<PetScript> &p_base = {}, bool p_report = true);
	PetScript();
	~PetScript();
	void instance_made(PetInstance *p_instance);
	void instance_freed(PetInstance *p_instance);
	void placeholder_freed(PetPlaceholder *p_placeholder);
	// The nodes in the editor with a script of this language ask again for the
	// errors marked on them.
	static void update_warnings();
	// Every script of this language that is still referenced.
	static std::vector<godot::Ref<PetScript>> loaded();
	// At exit, the values of its images, which may hold scripts
	// (ClassImage::clear_values()), and the images it kept for links.
	void clear_values();
	// The instance of this script on the object; null for a placeholder.
	PetInstance *find_instance(godot::Object *p_object) const;
	bool has_placeholder(godot::Object *p_object) const;
	// In debug builds, the class of each live instance, and where code of this
	// language made it: no site for one the engine or another language made
	// (spec §6.7).
	static std::vector<std::pair<godot::String, Site>> live_instances();

	// Members and functions visible to the engine and other languages (spec
	// §10.5): pub members, but no container that keeps boxes; pub functions
	// and engine overrides.
	static bool is_visible(const ClassImage &p_image, const bytecode::Member &p_member);
	static bool is_visible(const bytecode::Function &p_function) { return p_function.is_pub; }
	static int find_visible_function(const ClassImage &p_image, const godot::StringName &p_name);

	// GDScript constructs scripts of other languages through a bound `new`, and
	// checks it as the static `_init` (modules/gdscript/gdscript_analyzer.cpp:5958-5961).
	godot::Variant _new(const godot::Variant **p_args, GDExtensionInt p_argcount, GDExtensionCallError &r_error);

	bool _editor_can_reload_from_file() override;
	bool _can_instantiate() const override;
	godot::Ref<godot::Script> _get_base_script() const override;
	godot::StringName _get_global_name() const override;
	bool _inherits_script(const godot::Ref<godot::Script> &p_script) const override;
	godot::StringName _get_instance_base_type() const override;
	void *_instance_create(godot::Object *p_for_object) const override;
	void *_placeholder_instance_create(godot::Object *p_for_object) const override;
	bool _has_source_code() const override;
	godot::String _get_source_code() const override;
	void _set_source_code(const godot::String &p_code) override;
	godot::Error _reload(bool p_keep_state) override;
	godot::StringName _get_doc_class_name() const override;
	godot::TypedArray<godot::Dictionary> _get_documentation() const override;
	godot::String _get_class_icon_path() const override;
	bool _has_method(const godot::StringName &p_method) const override;
	bool _has_static_method(const godot::StringName &p_method) const override;
	godot::Variant _get_script_method_argument_count(const godot::StringName &p_method) const override;
	godot::Dictionary _get_method_info(const godot::StringName &p_method) const override;
	bool _is_tool() const override;
	bool _is_valid() const override;
	bool _is_abstract() const override;
	godot::ScriptLanguage *_get_language() const override;
	bool _has_script_signal(const godot::StringName &p_signal) const override;
	godot::TypedArray<godot::Dictionary> _get_script_signal_list() const override;
	bool _has_property_default_value(const godot::StringName &p_property) const override;
	godot::Variant _get_property_default_value(const godot::StringName &p_property) const override;
	void _update_exports() override;
	godot::TypedArray<godot::Dictionary> _get_script_method_list() const override;
	godot::TypedArray<godot::Dictionary> _get_script_property_list() const override;
	int32_t _get_member_line(const godot::StringName &p_member) const override;
	godot::Dictionary _get_constants() const override;
	godot::TypedArray<godot::StringName> _get_members() const override;
	bool _is_placeholder_fallback_enabled() const override;
	godot::Variant _get_rpc_config() const override;
	bool _instance_has(godot::Object *p_object) const override;
};

// Reflection dictionaries for the engine.
godot::Dictionary property_info(const ClassImage &p_image, const bytecode::Member &p_member);
godot::TypedArray<godot::Dictionary> visible_properties(const ClassImage &p_image);
godot::TypedArray<godot::Dictionary> visible_methods(const ClassImage &p_image);
// A member's constant initial value; None for one that has none.
godot::Variant initial_value(const ClassImage &p_image, size_t p_member);

} // namespace petrichor
