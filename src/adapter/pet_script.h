#pragma once

#ifdef TOOLS_ENABLED
#include "adapter/editor/script_header.h"
#endif
#include "adapter/exports.h"
#include "exec/domain.h"
#include "exec/exec.h"

#include <godot_cpp/classes/resource_format_loader.hpp>
#include <godot_cpp/classes/resource_format_saver.hpp>
#include <godot_cpp/classes/script_extension.hpp>
#include <godot_cpp/classes/script_language.hpp>
#include <godot_cpp/core/property_info.hpp>
#include <godot_cpp/templates/hash_map.hpp>
#include <godot_cpp/templates/hash_set.hpp>

#include <cstdint>
#include <functional>
#include <memory>
#include <mutex>
#include <optional>
#include <string>
#include <utility>
#include <vector>

// A class whose code is in a Core-K artifact: that of a .pet (build.h), which can take from those of
// other scripts of the project, or a .petk by itself. The script that is loaded is the class of the
// file; each class inside of it has a script of its own (of_class). The engine reaches the host entries
// C.extends.m as methods m and the pairs C.extends.p.get and C.extends.p.set as properties p. Those of a
// base are entries of the base's program, which the script enters there. C.class.new makes an object
// where the host calls `new`, and C.class.attach runs on one that the host puts the script on.
// C.class.ready runs as the node is ready, and the storage families member.C.s are the members of an
// instance, kept with it: the engine sees none of them by its name (spec §6.3.1).
//
// The editor opens a .pet from its source, even when it has errors.

namespace petrichor {

struct PetInstance;
struct PreloadedValue;
namespace library {
class Copying;
}

// Each entry or task can abandon objects before object.deliver.
// Its cleanup must leave any outer construction alone.
struct Constructions {
	size_t before;
	library::Copying *copying;
	Constructions();
	static void begin(uint64_t p_object);
	void finish(bool p_failed) const;
};

// What the engine finds by a name (spec §6.3.1), as the program publishes it.

// C.extends.m(Ctx, C, ...), as the class that publishes it declares it: an override that does not
// publish it anew takes from the host what that one does (spec §6.3.1).
struct Method {
	exec::EntryRef entry;
	godot::PropertyInfo result; // Without a type and NIL_IS_VARIANT where it gives nothing.
	std::vector<godot::PropertyInfo> params; // Without names: an entry has none of the source's.
	// How many of them a call has to give. The function itself works out what is left out. The lists
	// for the engine have null as the default of each other one, as the program does not say yet
	// which are constants, whose values belong there (spec §6.3.2 第 2 点).
	size_t least = 0;
	bool variadic = false;
	std::optional<std::pair<int64_t, int64_t>> range; // Of an override whose int the engine would cut off outside of it.
};

struct ReflectedSignal {
	std::vector<godot::PropertyInfo> params;
	const exec::Place *place = nullptr;
};

class PetScript : public godot::ScriptExtension {
	GDCLASS(PetScript, godot::ScriptExtension);

	// The members that the engine finds by their names without an entry: those of a test's
	// fixture, which of_artifact fills in as it makes the script. No other script has any.
	godot::HashMap<godot::StringName, const exec::Member *> fixture_members;
	std::vector<std::shared_ptr<const PreloadedValue>> preloads;
	// The engine's classes that fits() has found to fit.
	mutable godot::HashSet<godot::StringName> fitting;

	// Whether an object of the engine's class leaves the script the names that it publishes
	// (spec §6.3.1). It reports each that the class has a member of its own by.
	bool fits(const godot::StringName &p_class) const;

	// Whether `new` takes any arguments. False where there is no program that says so.
	bool takes_arguments() const;

	// Fills in what the program has of the class, or says why it is no script.
	bool read(const exec::Class &p_class, std::string &r_error);
	// The script of the class of the program's file. Null with why where there is none.
	static godot::Ref<PetScript> of_file(const std::shared_ptr<const exec::Image> &p_image, std::string &r_why);
	// What of_class gives, or why it cannot.
	static godot::Ref<PetScript> find(const exec::Class &p_class, std::string &r_why);

protected:
	static void _bind_methods();

public:
	std::shared_ptr<const exec::Image> image; // Null where there is no program. It keeps the programs of the bases too.
	const exec::Class *cls = nullptr; // Of the image.
	// C.class.new(Ctx, ...) -> (C), by which the program makes an object too: it sets the class up, and
	// only then is there an object, which gets its first values and runs `_init` with the arguments
	// (spec §5.1.2 第 2 点). Nowhere for an abstract class, and in a program that a test writes by hand
	// without one.
	exec::EntryRef maker;
	godot::Ref<PetScript> parent; // That of the script's class that it extends.
	godot::StringName base; // The engine's class.
	godot::HashMap<godot::StringName, Method> methods; // With those of the bases.
	std::vector<exec::EntryRef> notifications; // C.extends._notification of each class that has one, the base's first.
	godot::HashMap<godot::StringName, Property> properties; // With those of the bases.
	std::map<const exec::Member *, std::shared_ptr<Export>> exports;
	godot::HashMap<godot::StringName, ReflectedSignal> signals;
	godot::Dictionary rpc_config;
	std::vector<godot::PropertyInfo> shown; // What the engine lists of them, in its order, the base's first.

#ifdef TOOLS_ENABLED
	// The text of a .pet, and what it says of the class.
	bool has_source = false;
	godot::String source;
	ScriptHeader header;
	void set_source(const godot::String &p_source, const godot::String &p_path);
#endif

	// A new script of an artifact by itself, which takes nothing from other scripts and whose classes
	// are no others' (exec::load). Null if it does not load, with an error that names `p_origin`.
	// `p_fixture` is for PetExecTest::load_fixture alone.
	static godot::Ref<PetScript> of_artifact(const uint8_t *p_data, size_t p_size, const godot::String &p_origin, const std::vector<uint8_t> &p_lines = {}, bool p_fixture = false);
	// A new script of the project (Runtime::project). Null with why where it does not run.
	static godot::Ref<PetScript> of_path(const godot::String &p_path, std::string &r_why);
	// The files of a script of the project, for exec::Domain. False with why the script has no program.
	// It loads no resource.
	static bool read_unit(const std::string &p_path, exec::UnitFile &r_file, std::string &r_why);

	// The script of the class: that which scenes and other scripts have too, or a new one. It can load
	// the resource of the class's file. Null with an error pushed where there is none.
	static godot::Ref<PetScript> of_class(const exec::Class &p_class);
	// Lets go of the project's scripts as the game ends, while the engine is still there. Until then
	// each stays that has been loaded.
	static void finish();
	const Method *method(const godot::StringName &p_name) const;
	const Property *property(const godot::StringName &p_name) const;
	// Null but for a test's fixture.
	const exec::Member *member(const godot::StringName &p_name) const;

	// An object of the engine's class that the class extends, bound to it, before
	// anything has set its members (object.new), with one hold if it is
	// RefCounted. Another one goes with the run that asks for it if that ends with an error,
	// unless object.deliver has handed it over. Null where the engine makes none.
	static std::shared_ptr<const PetInstance> make(const exec::Class &p_class);
	~PetScript();
	// An object of the base class with this script, as GDScript's new(). It takes the arguments
	// of `_init`.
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
	// What the script declares. has_method of an object does not come here: it asks the instance, and
	// that of the script itself asks _has_static_method (core/object/object.cpp:738-758; 6b1d992).
	// GDScript checks a call of `new` by what this and _get_method_info answer to `_init`, and takes it
	// to have no parameters where they know none (modules/gdscript/gdscript_analyzer.cpp:6020-6094).
	// So they tell of one that has some. It is not in `methods`: nothing can call or read `_init` by
	// its name, and no list has it (spec §6.3.1).
	bool _has_method(const godot::StringName &p_method) const override;
	bool _has_static_method(const godot::StringName &p_method) const override { return false; }
	godot::Variant _get_script_method_argument_count(const godot::StringName &p_method) const override;
	godot::Dictionary _get_method_info(const godot::StringName &p_method) const override;
	bool _is_tool() const override;
	bool _is_valid() const override;
	bool _is_abstract() const override;
	godot::ScriptLanguage *_get_language() const override;
	bool _has_script_signal(const godot::StringName &p_signal) const override { return signals.has(p_signal); }
	godot::TypedArray<godot::Dictionary> _get_script_signal_list() const override;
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
	godot::Variant _get_rpc_config() const override { return rpc_config; }
};

struct ScriptConnection;

// The binding of a PetScript to an object: the instance's members, until the
// binding ends (spec §4.2.2 第 2 点). A reference of the script's class
// carries the binding's handle (spec §8.2.2). Each attachment gets a fresh one.
// The handle 0 finds none, now or later. A reference has it that is read from an
// engine's container after its object is gone: the container kept the object
// alone, so that the binding it had is no longer known (spec §6.1.2 第 2 点).
struct PetInstance {
	godot::Object *owner;
	uint64_t id;
	GDExtensionScriptInstancePtr engine_instance = nullptr;
	godot::Ref<PetScript> script;
	std::unique_ptr<exec::Slot[]> members;
	Batches batches;
	uint32_t initialized = 0; // End of the last member whose field defaults have begun.
	std::mutex signal_mutex;
	std::vector<std::shared_ptr<ScriptConnection>> connections;
	std::vector<std::weak_ptr<ScriptConnection>> incoming;
	uint64_t binding = 0;
	// Whether each member that must have a value has been seen to have one, which is asked of a
	// node that the host made as it first comes into the tree (spec §5.1.2 第 2 点).
	enum Entering : uint8_t {
		UNSEEN,
		REFUSED, // As it came in now: `_enter_tree` of this time does not run either.
		SEEN,
	} entering = UNSEEN;
	bool readied = false; // C.class.ready has begun, which it does once (spec §5.1.1 第 2 点).

	// The members that must have a value and have none.
	std::vector<const exec::Member *> lacking() const;

	void each_held(const std::function<void(const exec::TypeRecord &p_type, const exec::Slot *p_at)> &p_visit);
	// Queues what `p_goes` picks of that for drain_members. False where it picks nothing.
	bool let_go(const std::function<bool(const exec::TypeRecord &p_type, const exec::Slot *p_at)> &p_goes);

	// The association ends at unbind. A lookup already in progress keeps the
	// instance storage through the access, without holding the host object.
	static std::shared_ptr<PetInstance> of(uint64_t p_object);
	static std::shared_ptr<PetInstance> bound(uint64_t p_binding);
	static bool bind(const std::shared_ptr<PetInstance> &p_instance);
	static bool live(uint64_t p_binding);
	static bool live(const exec::BindingRef &p_receiver);
	static void unbind(uint64_t p_binding);
	static bool drain_members();
	~PetInstance();
};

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
