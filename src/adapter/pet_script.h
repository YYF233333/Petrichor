#pragma once

#ifdef TOOLS_ENABLED
#include "adapter/editor/script_header.h"
#endif
#include "adapter/classes.h"
#include "exec/exec.h"

#include <godot_cpp/classes/resource_format_loader.hpp>
#include <godot_cpp/classes/resource_format_saver.hpp>
#include <godot_cpp/classes/script_extension.hpp>
#include <godot_cpp/classes/script_language.hpp>
#include <godot_cpp/core/property_info.hpp>
#include <godot_cpp/templates/hash_map.hpp>
#include <godot_cpp/templates/hash_set.hpp>

#include <memory>
#include <string>
#include <vector>

// A class whose code is in a Core-K artifact: that of a .pet (build.h), or a
// .petk itself. The script that is loaded is the class of the file; each class
// inside of it has a script of its own on the same image (of_class). The
// engine reaches the host entries C.extends.m as methods m and the pairs
// C.extends.p.get and C.extends.p.set as properties p, those of the bases too.
// C.class.attach runs as each instance is made, and the storage families
// member.C.s are its members, kept with the instance: the engine sees none of
// them by its name (spec §6.3.1). The artifact's Σ is the run time's
// (Runtime::check_sigma).
//
// The editor opens a .pet from its source, even when it has errors.

namespace petrichor {

struct PetInstance;

// What the engine finds by a name (spec §6.3.1), as the program publishes it. All that it
// calls, reads, writes, asks for and lists comes from the tables of these two.

// C.extends.m(Ctx, C, ...).
struct Method {
	uint32_t entry = 0;
	godot::PropertyInfo result; // Without a type and NIL_IS_VARIANT where it gives nothing.
	std::vector<godot::PropertyInfo> params; // Without names: an entry has none of the source's.
};

// C.extends.p.get(Ctx, C) -> (T) and C.extends.p.set(Ctx, C, T) -> ().
struct Property {
	uint32_t get = 0;
	uint32_t set = 0;
	godot::PropertyInfo info;
};

class PetScript : public godot::ScriptExtension {
	GDCLASS(PetScript, godot::ScriptExtension);

	// The members that the engine finds by their names without an entry: those of a test's
	// fixture, which of_artifact fills in as it makes the script. No other script has any.
	godot::HashMap<godot::StringName, const Member *> fixture_members;
	// The engine's classes that fits() has found to fit.
	mutable godot::HashSet<godot::StringName> fitting;

	// Whether an object of the engine's class leaves the script the names that it publishes
	// (spec §6.3.1). It reports each that the class has a member of its own by.
	bool fits(const godot::StringName &p_class) const;

protected:
	static void _bind_methods();

public:
	std::shared_ptr<const exec::Image> image;
	const ScriptClass *cls = nullptr; // Of the image.
	godot::Ref<PetScript> parent; // That of the script's class that it extends.
	godot::StringName base; // The engine's class.
	godot::HashMap<godot::StringName, Method> methods; // With those of the bases.
	std::vector<uint32_t> notifications; // C.extends._notification of each class that has one, the base's first.
	// What the host runs on an object that the script is attached to (spec
	// §5.1.2): C.class.attach(Ctx, C).
	int32_t attach = -1;
	godot::HashMap<godot::StringName, Property> properties; // With those of the bases.

#ifdef TOOLS_ENABLED
	// The text of a .pet, and what it says of the class.
	bool has_source = false;
	godot::String source;
	ScriptHeader header;
	void set_source(const godot::String &p_source, const godot::String &p_path);
#endif

	// A new script, or null if the artifact does not load. The error names `p_origin`.
	// `p_fixture` is for PetExecTest::load_fixture alone.
	static godot::Ref<PetScript> of_artifact(const uint8_t *p_data, size_t p_size, const godot::String &p_origin, const std::vector<uint8_t> &p_lines = {}, bool p_fixture = false);

	// Fills in what the image has of the class, or says why it is no script.
	bool read(const ScriptClass &p_class, std::string &r_error);
	// Of a class whose code the image has: the script that there is, or a new
	// one. Null with an error pushed where it cannot be one.
	static godot::Ref<PetScript> of_class(const exec::Image &p_image, const ScriptClass &p_class);
	// Of a class by its name in the program that names it (Within). Null where that program
	// has no code of it: a class of another file, which has no program here yet, even while
	// a script of that name is loaded.
	static godot::Ref<PetScript> named(const std::string &p_class);
	static bool is_known(const std::string &p_class);
	const Method *method(const godot::StringName &p_name) const;
	const Property *property(const godot::StringName &p_name) const;
	// Null but for a test's fixture.
	const Member *member(const godot::StringName &p_name) const;

	// An object of the engine's class that the class extends, bound to it, before
	// anything has set its members (object.new), with one hold if it is
	// RefCounted. Null where the engine makes none.
	static const PetInstance *make(const exec::Image &p_image, const ScriptClass &p_class);
	// The path of the source of an image's script, or "" where it has none.
	static godot::String source_path(const exec::Image *p_image);
	~PetScript();
	// An object of the base class with this script, as GDScript's new().
	godot::Variant _new(const godot::Variant **p_args, GDExtensionInt p_count, GDExtensionCallError &r_error);

	bool _editor_can_reload_from_file() override { return false; }
	bool _can_instantiate() const override;
	godot::Ref<godot::Script> _get_base_script() const override { return parent; }
	godot::StringName _get_global_name() const override;
	bool _inherits_script(const godot::Ref<godot::Script> &p_script) const override;
	godot::StringName _get_instance_base_type() const override { return base; }
	void *_instance_create(godot::Object *p_for_object) const override;
	void *_placeholder_instance_create(godot::Object *p_for_object) const override;
	bool _instance_has(godot::Object *p_object) const override;
	bool _has_source_code() const override;
	godot::String _get_source_code() const override;
	void _set_source_code(const godot::String &p_code) override;
	godot::Error _reload(bool p_keep_state) override { return godot::OK; }
	godot::StringName _get_doc_class_name() const override { return godot::StringName(); }
	godot::TypedArray<godot::Dictionary> _get_documentation() const override { return {}; }
	godot::String _get_class_icon_path() const override;
	bool _has_method(const godot::StringName &p_method) const override { return method(p_method) != nullptr; }
	bool _has_static_method(const godot::StringName &p_method) const override { return false; }
	godot::Variant _get_script_method_argument_count(const godot::StringName &p_method) const override;
	godot::Dictionary _get_method_info(const godot::StringName &p_method) const override;
	bool _is_tool() const override;
	bool _is_valid() const override;
	bool _is_abstract() const override;
	godot::ScriptLanguage *_get_language() const override;
	bool _has_script_signal(const godot::StringName &p_signal) const override { return false; }
	godot::TypedArray<godot::Dictionary> _get_script_signal_list() const override { return {}; }
	bool _has_property_default_value(const godot::StringName &p_property) const override { return false; }
	godot::Variant _get_property_default_value(const godot::StringName &p_property) const override { return godot::Variant(); }
	void _update_exports() override {}
	godot::TypedArray<godot::Dictionary> _get_script_method_list() const override;
	godot::TypedArray<godot::Dictionary> _get_script_property_list() const override;
	int32_t _get_member_line(const godot::StringName &p_member) const override { return -1; }
	godot::Dictionary _get_constants() const override { return godot::Dictionary(); }
	godot::TypedArray<godot::StringName> _get_members() const override { return {}; }
	// The editor's placeholders then keep every value that a scene or resource stores for the
	// script, whether the script has such a property or not. Nobody tells them which it has
	// yet, so it is always so.
	bool _is_placeholder_fallback_enabled() const override { return true; }
	godot::Variant _get_rpc_config() const override { return godot::Variant(); }
};

// The binding of a PetScript to an object: the instance's members, until the
// binding ends (spec §4.2.2 第 2 点). A reference of the script's class
// carries the binding's handle (spec §8.2.2): the index of its entry in the
// table of bindings, then the entry's generation, which moves on when the
// binding ends, so that no handle of an ended binding finds a later one.
// The handle 0 finds none, now or later. A reference has it that is read from an
// engine's container after its object is gone: the container kept the object
// alone, so that the binding it had is no longer known (spec §6.1.2 第 2 点).
struct PetInstance {
	godot::Object *owner;
	uint64_t id;
	godot::Ref<PetScript> script;
	std::unique_ptr<exec::Slot[]> members;
	uint64_t binding = 0;

	// The object's binding to a PetScript while it holds, or null.
	static PetInstance *of(uint64_t p_object);
	// The binding of a handle while it holds, or null.
	static PetInstance *bound(uint64_t p_binding);
	// A handle for the instance's new binding, or 0 where the table is full.
	static uint64_t bind(PetInstance *p_instance);
	// Ends the binding: its handle finds nothing from then on.
	static void unbind(uint64_t p_binding);
};

// Binds member.C.s to the cells of the object's binding to a script of the
// image, of the class C or one that extends it. An object without one reads
// Empty and keeps nothing.
bool bind_member(const exec::Image &p_image, uint32_t p_storage, exec::StorageFns &r_fns, std::string &r_error);

class PetLoader : public godot::ResourceFormatLoader {
	GDCLASS(PetLoader, godot::ResourceFormatLoader);

protected:
	static void _bind_methods() {}

public:
	godot::PackedStringArray _get_recognized_extensions() const override;
	bool _handles_type(const godot::StringName &p_type) const override;
	godot::String _get_resource_type(const godot::String &p_path) const override;
	godot::Variant _load(const godot::String &p_path, const godot::String &p_original_path, bool p_use_sub_threads, int32_t p_cache_mode) const override;
};

#ifdef TOOLS_ENABLED
// Writes the text of a .pet, for the script editor.
class PetSaver : public godot::ResourceFormatSaver {
	GDCLASS(PetSaver, godot::ResourceFormatSaver);

protected:
	static void _bind_methods() {}

public:
	godot::Error _save(const godot::Ref<godot::Resource> &p_resource, const godot::String &p_path, uint32_t p_flags) override;
	bool _recognize(const godot::Ref<godot::Resource> &p_resource) const override;
	godot::PackedStringArray _get_recognized_extensions(const godot::Ref<godot::Resource> &p_resource) const override;
};
#endif

} // namespace petrichor
