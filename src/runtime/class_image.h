#pragma once

#include "bytecode/module.h"
#include "runtime/values.h"

#include <godot_cpp/godot.hpp>
#include <godot_cpp/templates/hash_map.hpp>
#include <godot_cpp/variant/string.hpp>
#include <godot_cpp/variant/string_name.hpp>
#include <godot_cpp/variant/variant.hpp>

#include <atomic>
#include <deque>
#include <functional>
#include <memory>
#include <mutex>
#include <optional>
#include <thread>
#include <vector>

namespace petrichor {

struct SiteNames;

// The static variables of a class (spec §4.8): made with its image, and
// handed on to the next image of the class by a hot reload that changes only
// function bodies, so that they keep their values.
struct Statics {
	enum class State : uint8_t {
		Uninitialized,
		Initializing,
		Initialized,
		Failed, // Its initialization ended in a program error.
	};
	std::atomic<State> state{ State::Uninitialized };
	std::thread::id thread; // That initializes it.
	// While it initializes, the static variables before this one that have
	// initializers have run them.
	uint32_t next = 0;
	SlotLayout layout;
	std::unique_ptr<uint64_t[]> data;

	explicit Statics(const SlotLayout &p_layout);
	~Statics();
	Statics(const Statics &) = delete;
	Statics &operator=(const Statics &) = delete;
	uint8_t *at(uint32_t p_offset) { return reinterpret_cast<uint8_t *>(data.get()) + p_offset; }
};

// A loaded module: immutable, shared by the script, its instances and every
// running frame, so that a hot reload can replace it while old frames finish
// with the old code (spec §12.4). Loading resolves the module's tables into
// the engine's functions.
class ClassImage : public std::enable_shared_from_this<ClassImage> {
public:
	bytecode::Module module;
	std::shared_ptr<const ClassImage> base;
	// A function of the base has the same index in every class that extends it
	// (load() checks it), so a call within a class finds an override by index;
	// an inherited function runs the code of the class that declares it.
	struct FunctionOrigin {
		std::shared_ptr<const ClassImage> image; // Null for a function declared here.
		int index = -1;
	};
	std::vector<FunctionOrigin> function_origins;
	// The images of its classes from the first of this language down to this
	// one, which `base` keeps: whether an object is of a class is whether its
	// image has the class's script at the class's depth (architecture §2.2).
	std::vector<const ClassImage *> lineage;
	static void resolve_function(std::shared_ptr<const ClassImage> &r_image, int &r_index);
	bool has_signature(const godot::StringName &p_name, uint32_t p_signature) const;
	godot::String path;
	// The script that holds the image, which the adapter sets: the object of
	// the lambdas and function values that need no instance.
	mutable godot::ObjectID script;
	godot::StringName source; // The path as the debugger names breakpoints.
	godot::StringName global_name;
	godot::StringName base_class;

	std::vector<TypeImage> types; // By the module's type index.
	std::vector<godot::StringName> function_names;
#ifdef DEBUG_ENABLED
	// Its path and function names, which the records of what its code made
	// and freed name: made at the first record and kept until exit (vm.cpp).
	mutable std::atomic<const SiteNames *> site_names{ nullptr };
#endif
	godot::HashMap<godot::StringName, int> function_lookup;
	std::vector<SlotLayout> frames; // By function index.
	int user_init = -1; // The nearest _init(), run after the member initializers (spec §6.1).
	// The methods of Object that the engine reaches through the instance
	// rather than by calling them (core/object/object.cpp:1928-1971; ed1daf0);
	// -1 when absent.
	enum class Virtual {
		Notification,
		ToString,
		Get,
		Set,
		GetPropertyList,
		ValidateProperty,
		PropertyCanRevert,
		PropertyGetRevert,
		Count,
	};
	int virtuals[size_t(Virtual::Count)] = { -1, -1, -1, -1, -1, -1, -1, -1 };
	int virtual_function(Virtual p_virtual) const { return virtuals[size_t(p_virtual)]; }
	// "_ready", which runs the @onready initializers first (spec §6.3); kept
	// here because godot-cpp values cannot be globals.
	godot::StringName ready_method = "_ready";
	godot::StringName call_method = "call"; // Of Callable, for CALL_VALUE.
	std::vector<godot::StringName> member_names;
	SlotLayout members_layout; // An instance's storage.
	godot::HashMap<godot::StringName, int> member_lookup;
	// Set when the image loads; a hot reload hands it on (adopt_statics()).
	mutable std::shared_ptr<Statics> statics;
	std::vector<godot::StringName> static_names;
	godot::HashMap<godot::StringName, int> static_lookup;

	// Every constant, by constant index; those the engine computes are written
	// once (set_constant()).
	mutable std::vector<godot::Variant> values;
	// By constant index: one of a built-in type in that type's own layout, as
	// CONST_VALUE copies it; null for others.
	std::vector<uint8_t *> native_values;
	// What LOAD_RESOURCE loaded, by the constant of its path, which the class
	// keeps: so the script of a class of another language, loaded where it is
	// evaluated, is the same each time (spec §11.1).
	mutable std::mutex loading;
	mutable godot::HashMap<uint32_t, godot::Variant> loaded;
	mutable std::once_flag finished;
	std::vector<godot::StringName> engine_methods;
	std::vector<godot::StringName> engine_static_classes; // Empty for a method called on an object.
	// By engine call index: the MethodBind of a method called through it, with
	// the defaults of its last parameters in their own layouts; null for one
	// called by name.
	struct NativeCall {
		GDExtensionMethodBindPtr bind = nullptr;
		std::vector<const void *> defaults;
		bool direct = false; // No parameter takes a Variant, so each argument is read where it is.
		// free() and queue_free(), whose places debug builds keep (spec §3.3).
		bool frees = false;
		bool queues_free = false;
	};
	std::vector<NativeCall> native_calls;
	std::deque<NativeValue> natives; // What native_values and NativeCall::defaults point to.
	std::vector<godot::StringName> properties;
	std::vector<GDExtensionPtrUtilityFunction> utilities;
	std::vector<GDExtensionPtrOperatorEvaluator> evaluators;
	std::vector<GDExtensionPtrGetter> getters;
	std::vector<GDExtensionPtrSetter> setters;
	std::vector<GDExtensionPtrConstructor> constructors;
	using KeyRole = bytecode::KeyRole;
	using Replaced = bytecode::Replaced;
	struct BuiltinCall {
		GDExtensionPtrBuiltInMethod method = nullptr;
		const bytecode::ContainerMethod *container = nullptr;
		bool calls_callable = false; // Callable.call().
		bool runs_callable = false; // Callable.call() and callv(), which reach its object.
		// Of map(), sort_custom() and the like, the argument they call (spec §3.8); -1 for another method.
		int8_t callback = -1;
		// Of a vararg method, which the engine's pointer call runs on copies of
		// the arguments in vectors it allocates (core/variant/variant_call.cpp:561-578):
		// the name to call it by through a Variant, as GDScript does
		// (modules/gdscript/gdscript_byte_codegen.cpp:1191-1192).
		std::optional<godot::StringName> vararg;
		bool plain = false; // bytecode::is_plain(), without a callback
		bool quiet = false; // Not bytecode::runs_code().
	};
	std::vector<BuiltinCall> builtin_calls; // By built-in method index.
	std::vector<godot::StringName> classes; // Engine classes, by class index.
	std::vector<godot::String> class_scripts; // Classes of this language: their scripts.
	std::vector<godot::String> class_interfaces; // Interfaces: "script::Name".
	// By method call index: the method's name, and the signature the call was
	// compiled against; by function index, each function's own. Equal numbers
	// are equal signatures in every image.
	std::vector<godot::StringName> method_names;
	std::vector<uint32_t> call_signatures;
	std::vector<uint32_t> function_signatures;
	// A function's index with each of its interface signatures (bytecode/module.h).
	std::vector<std::pair<int, uint32_t>> interface_signatures;

	// The images of the inner classes, in declaration order (spec §4.1), each
	// at its path: this one's followed by "::" and its name. An inner class's
	// image lives as long as its file's, which those who hold it hold (self()),
	// so that a class of the file it extends need not be held.
	std::vector<std::shared_ptr<const ClassImage>> inner_classes;
	const ClassImage *file_image = nullptr; // Of an inner class: its file's.
	// What holds the image: for an inner class, its file's image.
	std::shared_ptr<const ClassImage> self() const;
	// Set in the editor once a save changed more than function bodies, on
	// the images of the file before it (retire()): the function values they
	// made are program errors when called (spec §12.6). Shared, so that a
	// value that only names the class holds the flag and not the image.
	const std::shared_ptr<std::atomic<bool>> retired = std::make_shared<std::atomic<bool>>(false);
	void retire() const;

	// Names of other classes linked once (architecture §2.2). A member, a
	// static variable of another class or a method is linked to its index
	// where it was last found by name, with the generation then: a guess that
	// each use checks.
	std::unique_ptr<std::atomic<uint64_t>[]> member_links; // By property index.
	std::unique_ptr<std::atomic<uint64_t>[]> method_links; // By method call index.
	// A class of this language: its script, held until this image goes, and
	// the script's image in the generation of the link. The script keeps an
	// image that a link points to when it gets another, until it goes itself,
	// so the pointer stays valid while the link exists. An engine singleton or
	// an autoload: its object, without an image.
	struct ClassLink {
		uint32_t generation;
		const ClassImage *image;
		godot::Variant object;
	};
	std::unique_ptr<std::atomic<const ClassLink *>[]> class_links; // By class index.
	std::unique_ptr<std::atomic<const ClassLink *>[]> autoload_links; // By the constant of the name.
	// The class's link in this generation; null when the script or its image
	// is missing. Unless `p_load`, a script that is not loaded yet is missing:
	// a class named only as a type is not loaded (spec §2.1).
	const ClassLink *link_class(uint32_t p_class, bool p_load = true) const;
	// The engine singleton of the class at `p_class`, and the node registered
	// as the autoload named by the constant (spec §7.3); null when there is none.
	const ClassLink *link_singleton(uint32_t p_class) const;
	const ClassLink *link_autoload(uint32_t p_constant) const;
	// Set under the lock of its script once a link points to it.
	mutable bool linked = false;

	// Whether a live object is of the class at `p_index`: its engine class,
	// and its script or the interface it implements.
	bool fits_class(GDExtensionObjectPtr p_object, uint32_t p_index) const;
	bool fits_class(const godot::Object *p_object, uint32_t p_index) const { return fits_class(p_object->_owner, p_index); }

	// Of a member that tracks whether it has been assigned, in an instance's
	// storage (bytecode/module.h).
	uint64_t &assigned(uint8_t *p_members, size_t p_member) const {
		const bytecode::Member &member = module.members[p_member];
		return *reinterpret_cast<uint64_t *>(p_members + member.offset + types[member.type].size);
	}
	// Of an @late static variable.
	uint64_t &static_assigned(size_t p_variable) const {
		const bytecode::Member &variable = module.statics[p_variable];
		return *reinterpret_cast<uint64_t *>(statics->at(variable.offset) + types[variable.type].size);
	}

	// The base of an inner class that is not of its file.
	using BaseLoader = std::function<std::shared_ptr<const ClassImage>(const godot::String &p_path)>;

	// Returns null and sets r_error when the module refers to something this
	// runtime or this engine cannot provide. The images of its inner classes
	// are loaded with it.
	static std::shared_ptr<const ClassImage> load(bytecode::Module &&p_module, const godot::String &p_path, godot::String &r_error, const std::shared_ptr<const ClassImage> &p_base = {}, const BaseLoader &p_bases = {});
	// This class or an inner class of it by its path; null when there is none.
	std::shared_ptr<const ClassImage> find_class(const godot::String &p_path) const;
	// Computes the constants that wait, of this class and its inner classes,
	// once the file's scripts hold the images and the loading registry has
	// them.
	void finish_constants() const;
	// Whether it or an inner class has such constants.
	bool waits() const;
	// The value of a constant the engine computes, from a slot of its type:
	// read-only at every level (spec §4.5).
	void set_constant(uint32_t p_index, const uint8_t *p_value) const;

	int find_function(const godot::StringName &p_name) const;
	int find_member(const godot::StringName &p_name) const;
	int find_static(const godot::StringName &p_name) const;
	// This image and its inner classes take the static variables of
	// `p_previous`, an image of the same class with the same declarations;
	// with `p_same_text`, only those whose initializers and _static_init() are
	// the same, as the editor keeps them (spec §12.6).
	void adopt_statics(const ClassImage &p_previous, bool p_same_text = false) const;
	// This image and its inner classes take the values of the class constants
	// of `p_previous`, an image of the same class with the same declarations:
	// a run has one version of each class (spec §4.5, §12.4).
	void adopt_constants(const ClassImage &p_previous) const;
	// Its static variables and constants, and its inner classes', back to
	// their defaults, and what it loaded or links let go: what may hold the
	// script, and what it preloads or loads.
	void clear_values() const;

	// Whether the two differ only in function bodies, so that instances of
	// `p_other` can switch to this image (spec §12.4).
	bool same_declarations(const ClassImage &p_other) const;

private:
	static std::shared_ptr<ClassImage> load_class(bytecode::Module &&p_module, const godot::String &p_path, godot::String &r_error, const std::shared_ptr<const ClassImage> &p_base);

	mutable std::mutex link_mutex;
	mutable std::vector<std::unique_ptr<const ClassLink>> class_link_records; // Every link made, the current and the old.
	const ClassLink *keep_link(std::atomic<const ClassLink *> &r_link, uint32_t p_generation, const ClassImage *p_image, const godot::Variant &p_object) const;
};

// The generation of scripts' images (architecture §2.2): one more each time a
// loaded script gets a new image, the engine unloads an extension or an
// autoload is registered, after which links are looked up again.
uint32_t link_generation();
void next_link_generation();

// The node the engine registers for an autoload's global name (spec §7.3):
// first null, then the node, before it enters the tree (main/main.cpp:4509,
// 4557; ed1daf0). Null takes it back.
void register_autoload(const godot::StringName &p_name, const godot::Variant &p_node);
// At exit, the registry goes.
void clear_autoloads();

// A link of a member or a method, as ClassImage keeps it.
inline uint32_t linked_index(const std::atomic<uint64_t> &p_link) {
	return uint32_t(p_link.load(std::memory_order_relaxed));
}
// The index found by name, kept unless the link was made in this generation
// already, so that receivers that differ in turn, such as the implementors of
// an interface, do not replace it at every use.
inline void relink(std::atomic<uint64_t> &r_link, uint32_t p_index) {
	const uint32_t generation = link_generation();
	if (uint32_t(r_link.load(std::memory_order_relaxed) >> 32) != generation) {
		r_link.store(uint64_t(generation) << 32 | p_index, std::memory_order_relaxed);
	}
}

// Whether two names are the same name: the engine compares them by pointer
// (core/string/string_name.h:56, 109-112; ed1daf0), which spares a call into it.
inline bool same_name(const godot::StringName &p_a, const godot::StringName &p_b) {
	return *reinterpret_cast<void *const *>(p_a._native_ptr()) == *reinterpret_cast<void *const *>(p_b._native_ptr());
}

// The image, or for one that does not hold its file's image, as a base of
// the same file, a function's origin there or an inner class's element of
// `inner_classes`, what holds it (ClassImage::self()): what outlives a call
// holds this.
inline std::shared_ptr<const ClassImage> held(std::shared_ptr<const ClassImage> p_image) {
	return p_image && (p_image->file_image || !p_image.use_count()) ? p_image->self() : p_image;
}

// The value of the reflected function for `p_index` (bytecode/module.h),
// made now; NIL for -1.
godot::Variant reflected_value(const ClassImage &p_image, int32_t p_index);

// The value of a pub constant the class declares or inherits (spec §4.5), as
// the engine and GDScript read it by name (§10.5, §11.3); false if there is none.
bool pub_constant(const ClassImage &p_image, const godot::StringName &p_name, godot::Variant &r_value);

} // namespace petrichor
