#pragma once

#include "runtime/vm.h"

#include <godot_cpp/variant/callable_custom.hpp>

#include <functional>

namespace petrichor {

// The script instance of this language on an object: its image and members.
struct ScriptedObject {
	std::shared_ptr<const ClassImage> image;
	InstanceContext context;
};

// The adapter finds the script instance on an object, by the engine's pointer
// to it, since only it knows how instances are stored; false when the object
// has none of this language.
using InstanceResolver = bool (*)(GDExtensionObjectPtr p_object, ScriptedObject &r_instance);
// Likewise only the members, borrowed from the instance without a copy:
// valid while the object keeps its script; null when it has none.
using StorageResolver = InstanceStorage *(*)(GDExtensionObjectPtr p_object);
// Sets the script of this language on a new object, made as engine class
// `p_class`, as GDScript's new() sets its own
// (modules/gdscript/gdscript.cpp:154-194, 229-241; ed1daf0): the instance,
// which takes `p_image`, the script's, runs the member initializers and
// _init() without arguments, on the object from Godot 4.5; with
// `p_without_init` it leaves _init() to the caller, which passes the arguments
// of new(...) (spec §6.1). False when the object gets no instance of this language, after the
// engine said why; `r_initialized` is false after a program error in the
// initializers or that _init(), which was reported (§6.1, §8.1). `r_instance`,
// when given, gets the instance.
using ScriptAttacher = bool (*)(godot::Object *p_object, const godot::StringName &p_class, const godot::Variant &p_script, const std::shared_ptr<const ClassImage> &p_image, bool p_without_init, ScriptedObject *r_instance, bool &r_initialized);
// Whether the object has a placeholder of this language, which the editor
// gives an object whose class does not run there (spec §12.6): why, naming
// its script, and whether `p_member` is an @export member of the class.
using PlaceholderResolver = bool (*)(GDExtensionObjectPtr p_object, const godot::StringName &p_member, godot::String &r_why, bool &r_exported);
void set_instance_resolver(InstanceResolver p_resolver, StorageResolver p_storage, ScriptAttacher p_attacher, PlaceholderResolver p_placeholder);
bool scripted_object(GDExtensionObjectPtr p_object, ScriptedObject &r_instance);
InstanceStorage *instance_storage(GDExtensionObjectPtr p_object);
bool placeholder_of(GDExtensionObjectPtr p_object, const godot::StringName &p_member, godot::String &r_why, bool &r_exported);
bool attach_script(godot::Object *p_object, const godot::StringName &p_class, const godot::Variant &p_script, const std::shared_ptr<const ClassImage> &p_image, bool p_without_init, ScriptedObject *r_instance, bool &r_initialized);
// Lets go of a new object that new() does not hand out, as GDScript's new()
// does (modules/gdscript/gdscript.cpp:179-185, 197-203, 241-246; ed1daf0):
// without its script instance, and freed unless it is RefCounted, which the
// caller's reference keeps until it drops it.
void discard(const godot::Variant &p_object);

// An object of the class of `p_image`, whose script is `p_script`, made as
// new(...) makes it: the member initializers, then _init() with the arguments
// (spec §6.1). Null when they do not fit or the initializers or _init() end in
// a program error, which is then the error of a pending call of a function
// value (§8.1).
godot::Variant construct(const std::shared_ptr<const ClassImage> &p_image, const godot::Variant &p_script, const godot::Variant **p_args, int p_argcount, GDExtensionCallError &r_error);
// Likewise with `p_init` calling _init() on the instance; null when it fails.
// `r_uninitialized` is set when a program error ended the initializers.
godot::Variant construct(const std::shared_ptr<const ClassImage> &p_image, const godot::Variant &p_script, const std::function<bool(const ScriptedObject &)> &p_init, bool &r_uninitialized);

// Likewise the current image of a script of this language, which a static
// method is called on (spec §4.8); null when it has none. With `p_linked` the
// script keeps the image when it gets another, until it goes itself, so that a
// link may point to it (architecture §2.2).
using ScriptResolver = std::shared_ptr<const ClassImage> (*)(const godot::Variant &p_script, bool p_linked);
void set_script_resolver(ScriptResolver p_resolver);
// The image of the script at the path, and the image of a script to link.
std::shared_ptr<const ClassImage> script_image(const godot::String &p_path);
std::shared_ptr<const ClassImage> linked_image(const godot::Variant &p_script);
// A file whose script is loading on this thread, which script_image() finds
// before the loader hands the script to the engine: its static
// initialization runs then (spec §4.8). Nested loads end in reverse order.
void begin_loading(const std::shared_ptr<const ClassImage> &p_image);
void end_loading();
bool loading_any();
// A class of such a file by its path; null for any other.
std::shared_ptr<const ClassImage> loading_image(const godot::String &p_path);

// Whether the object's script of this language implements the interface,
// named "script::Name" (spec §3.9).
bool implements_interface(godot::Object *p_object, const godot::String &p_interface);

// A call of a function value from this language (spec §8.1), which the engine
// passes on, also through bind(): the first call of a lambda or a method value
// that the engine makes for it is its callee, whose program error aborts the
// caller too. Per thread; the caller keeps the one it may be inside of.
struct ValueCall {
	bool pending = false; // Made, and no callee has run yet.
	bool entered = false;
	bool failed = false;
	bool task = false; // The caller takes an async callee's Task (spec §3.11).
};
ValueCall &value_call();

// A method value (spec §3.11): a Callable that calls a function of the script
// instance on an object directly, whether or not reflection shows the function
// (spec §10.5). It finds the function by name on each call, so that it calls
// the new code after a hot reload (spec §12.4).
class MethodCallable : public godot::CallableCustom {
	godot::ObjectID owner;
	godot::StringName method;

	static bool compare_equal(const godot::CallableCustom *p_a, const godot::CallableCustom *p_b);
	static bool compare_less(const godot::CallableCustom *p_a, const godot::CallableCustom *p_b);

public:
	MethodCallable(godot::Object *p_owner, const godot::StringName &p_method);

	uint32_t hash() const override;
	godot::String get_as_text() const override;
	CompareEqualFunc get_compare_equal_func() const override { return compare_equal; }
	CompareLessFunc get_compare_less_func() const override { return compare_less; }
	bool is_valid() const override;
	godot::ObjectID get_object() const override { return owner; }
	int get_argument_count(bool &r_is_valid) const override;
	void call(const godot::Variant **p_arguments, int p_argcount, godot::Variant &r_return_value, GDExtensionCallError &r_call_error) const override;

	const godot::StringName &get_method() const { return method; }
	// The script instance on the object and the function's index in its image;
	// false when the object or the function is gone.
	bool resolve(ScriptedObject &r_instance, int &r_function) const;
};

// A static method of an engine class, by name (core/core_bind.cpp:1722-1737).
void call_static(const godot::StringName &p_class, const godot::StringName &p_method, const godot::Variant **p_args, uint32_t p_count, godot::Variant &r_result, GDExtensionCallError &r_error);

// The script of the image's class, held, as GDScript's lambdas and static
// function values hold theirs as their object
// (modules/gdscript/gdscript_lambda_callable.h:45, gdscript_lambda_callable.cpp:75-77,
// gdscript.cpp:993; ed1daf0). UndoRedo of 4.7 runs a Callable only when its
// object is alive (core/object/undo_redo.cpp:357-360). NIL once it is gone.
godot::Variant held_script(const ClassImage &p_image);

// The class of a function value of this language made before a save in the
// editor changed more than the class's function bodies, whose call is a
// program error (spec §12.6): its path; empty for another Callable.
godot::String made_before_save(const godot::Callable &p_function);

// A static function as a value (spec §3.11): of a class of this language,
// found by name on its current image at each call (§12.4), or of an engine
// class. Without an object it is valid, which connect() and emit() ask
// (core/object/object.cpp:1255, 1528-1530; ed1daf0). `new` of a class of this
// language constructs it with its current image.
class StaticCallable : public godot::CallableCustom {
	godot::String owner; // The script's path, or the engine class.
	godot::StringName method;
	bool of_engine;
	bool constructs;
	godot::Variant script; // held_script(), for one of this language.
	std::shared_ptr<const std::atomic<bool>> retired; // Of the class's image as the value was made.

	static bool compare_equal(const godot::CallableCustom *p_a, const godot::CallableCustom *p_b);
	static bool compare_less(const godot::CallableCustom *p_a, const godot::CallableCustom *p_b);

public:
	StaticCallable(const godot::String &p_owner, const godot::StringName &p_method, bool p_of_engine);

	uint32_t hash() const override;
	godot::String get_as_text() const override;
	CompareEqualFunc get_compare_equal_func() const override { return compare_equal; }
	CompareLessFunc get_compare_less_func() const override { return compare_less; }
	bool is_valid() const override;
	godot::ObjectID get_object() const override;
	int get_argument_count(bool &r_is_valid) const override;
	void call(const godot::Variant **p_arguments, int p_argcount, godot::Variant &r_return_value, GDExtensionCallError &r_call_error) const override;

	const godot::String &get_owner() const { return owner; }
	// The static function of this language it calls, on the class's current
	// image, and its index there; false for one of the engine, or for new.
	bool resolve(std::shared_ptr<const ClassImage> &r_image, int &r_function) const;
	// For new, the class's current image, with its script loaded into
	// `r_script` as new_object() loads it, so that it is held while it
	// constructs; null for another function, or without an image.
	std::shared_ptr<const ClassImage> constructed(godot::Variant &r_script) const;
};

// A method of a struct as a value (spec §3.11): a Callable that runs the
// method, found as the value is made, with a copy of the struct, as a lambda
// runs with its captures. Equal only to itself.
class StructMethodCallable : public godot::CallableCustom {
	std::shared_ptr<const ClassImage> image;
	int function;
	ValueBuffer self;
	godot::Variant script; // held_script()

	static bool compare_equal(const godot::CallableCustom *p_a, const godot::CallableCustom *p_b) { return p_a == p_b; }
	static bool compare_less(const godot::CallableCustom *p_a, const godot::CallableCustom *p_b) { return std::less<const godot::CallableCustom *>()(p_a, p_b); }

public:
	// `p_self` is the struct in the layout of the method's first parameter.
	StructMethodCallable(const std::shared_ptr<const ClassImage> &p_image, int p_function, const uint8_t *p_self);

	uint32_t hash() const override;
	godot::String get_as_text() const override;
	CompareEqualFunc get_compare_equal_func() const override { return compare_equal; }
	CompareLessFunc get_compare_less_func() const override { return compare_less; }
	bool is_valid() const override;
	godot::ObjectID get_object() const override;
	int get_argument_count(bool &r_is_valid) const override;
	void call(const godot::Variant **p_arguments, int p_argcount, godot::Variant &r_return_value, GDExtensionCallError &r_call_error) const override;

	const std::shared_ptr<const ClassImage> &get_image() const { return image; }
	int get_function() const { return function; }
	const uint8_t *get_self() const { return self.data; }
};

// A lambda (spec §3.11): a Callable that runs the lambda's function in the
// image that made it, also after a hot reload (§12.4), with copies of what it
// captured, and on the instance it was made on when it uses self, which it
// keeps when RefCounted, as GDScript does
// (modules/gdscript/gdscript_lambda_callable.cpp:285-291). Equal only to
// itself, as GDScript's (:37-45).
class LambdaCallable : public godot::CallableCustom {
	std::shared_ptr<const ClassImage> image;
	int function;
	InstanceContext context; // Without storage when it does not use self.
	godot::ObjectID owner; // The instance, or without self the script.
	godot::Variant kept; // Holds a RefCounted owner, or the script (held_script()).
	// The captures, each in its parameter's layout, one after another; in the
	// object itself when they fit, so that making a lambda allocates no more.
	alignas(8) uint8_t inline_captures[64];
	std::unique_ptr<uint64_t[]> large_captures;
	uint8_t *captures;

	static bool compare_equal(const godot::CallableCustom *p_a, const godot::CallableCustom *p_b) { return p_a == p_b; }
	static bool compare_less(const godot::CallableCustom *p_a, const godot::CallableCustom *p_b) { return std::less<const godot::CallableCustom *>()(p_a, p_b); }

public:
	// The captures are the (type, offset) pairs of MAKE_LAMBDA in `p_frame`.
	LambdaCallable(const std::shared_ptr<const ClassImage> &p_image, int p_function, const InstanceContext &p_context, const uint8_t *p_frame, const uint32_t *p_captures);
	~LambdaCallable() override;
	LambdaCallable(const LambdaCallable &) = delete;
	LambdaCallable &operator=(const LambdaCallable &) = delete;

	uint32_t hash() const override;
	godot::String get_as_text() const override;
	CompareEqualFunc get_compare_equal_func() const override { return compare_equal; }
	CompareLessFunc get_compare_less_func() const override { return compare_less; }
	bool is_valid() const override;
	godot::ObjectID get_object() const override { return owner; }
	int get_argument_count(bool &r_is_valid) const override;
	void call(const godot::Variant **p_arguments, int p_argcount, godot::Variant &r_return_value, GDExtensionCallError &r_call_error) const override;

	const std::shared_ptr<const ClassImage> &get_image() const { return image; }
	int get_function() const { return function; }
	const InstanceContext &get_context() const { return context; }
	const uint8_t *get_captures() const { return captures; }
};

static_assert(alignof(StructMethodCallable) <= 8);
static_assert(alignof(LambdaCallable) <= 8);

} // namespace petrichor
