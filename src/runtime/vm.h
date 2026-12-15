#pragma once

#include "runtime/class_image.h"

#include <gdextension_interface.h>
#include <godot_cpp/classes/object.hpp>
#include <godot_cpp/variant/variant.hpp>

#include <atomic>
#include <memory>
#include <vector>

namespace petrichor {

struct TaskState;

// Where this language made or freed an object (spec §3.3, §6.7): the
// statement of this language running on the thread. Kept in debug builds,
// which keep the names until exit, also when the class image goes.
struct Site {
	const SiteNames *names = nullptr; // None when no code of this language ran.
	uint32_t function = 0;
	int line = 0;
};

// Active tasks in the order they started, under the lock of the active tasks
// (vm.cpp).
struct TaskList {
	TaskState *first = nullptr;
	TaskState *last = nullptr;
};

// The members of an instance of this language. The instance and every call
// running on it share them, so that they outlive an instance that the engine
// deletes while one of its methods runs: the deletion marks them freed, and
// whoever lets go of them last destroys them. Code that then uses self or a
// member stops with a program error (spec §3.3).
class InstanceStorage : public std::enable_shared_from_this<InstanceStorage> {
	ClassHandle image;

public:
	const ClassImage &layout() const { return *image; }
	uint8_t *const members;
	const uint64_t owner_id;
	std::atomic<bool> freed{ false };
	std::atomic<bool> coroutines_cancelled{ false };
	// Those of its tasks that have not ended, whose frames keep it until they do.
	TaskList tasks;
	// The engine's script instance, for the debugger.
	GDExtensionScriptInstancePtr script_instance = nullptr;
#ifdef DEBUG_ENABLED
	Site made;
#endif

	InstanceStorage(const ClassHandle &p_image, uint64_t p_owner_id);
	~InstanceStorage();
	InstanceStorage(const InstanceStorage &) = delete;
	InstanceStorage &operator=(const InstanceStorage &) = delete;
};

// What a running function needs from the instance it runs on; holding it keeps
// the members.
struct InstanceContext {
	std::shared_ptr<InstanceStorage> storage; // None for a static function.
	godot::Object *owner = nullptr;
	ClassHandle self_image;
};

enum class CallBoundary : uint8_t {
	ScriptChain,
	EngineEntry,
};

// A call of a function value that this language makes through the engine, as
// after bind() (spec §8.1). The callee of this language knows it by `result`,
// which the engine passes on unchanged.
struct CallBridge {
	bool task;
	bool failed = false;
	godot::Variant result{};
	// The Variants the caller gave the engine, each of the type and from the
	// slot that `pairs` names in `frame`, as a call instruction names them. The
	// engine passes them on unchanged too: a callee of this language takes the
	// value from the slot, with its every layer of Option (spec §3.4).
	const godot::Variant *const *arguments = nullptr;
	const uint32_t *pairs = nullptr;
	uint32_t count = 0;
	const std::vector<TypeImage> *types = nullptr;
	const uint8_t *frame = nullptr;
	// The slot of the caller's result, of `result_type`, which such a callee
	// assigns its result to, setting `delivered`, rather than `result`.
	const TypeImage *result_type = nullptr;
	uint8_t *destination = nullptr;
	bool delivered = false;

	// The argument that `p_value` points to, as the caller holds it.
	bool argument(const godot::Variant *p_value, const TypeImage *&r_type, const uint8_t *&r_slot) const {
		for (uint32_t i = 0; i < count; i++) {
			if (arguments[i] == p_value) {
				r_type = &(*types)[pairs[2 * i]];
				r_slot = frame + pairs[2 * i + 1];
				return true;
			}
		}
		return false;
	}
};

struct StackFrame {
	const ClassImage *image = nullptr;
	const ClassImage *self_image = nullptr;
	const bytecode::Function *function = nullptr;
	uint8_t *frame = nullptr;
	const InstanceStorage *storage = nullptr; // Of the context it was called in.
	int line = 0;
	CallBridge *bridge = nullptr;
};

namespace vm {

#ifdef DEBUG_ENABLED
// Called, when set, with each function of this language as it is entered,
// before its frame is pushed: the stress mode of hot reload.
extern void (*entering)(const ClassImage &p_class, uint32_t p_function);
#endif

CallBridge *take_call_bridge(const godot::Variant &p_result);
godot::Variant invoke_engine(ClassHandle p_image, int p_function, InstanceContext p_context, const godot::Variant **p_args, int64_t p_argc, GDExtensionCallError &r_error, bool *r_failed = nullptr, const uint8_t *p_captures = nullptr, CallBridge *p_bridge = nullptr, const uint8_t *p_bound_self = nullptr);

// The member initializers of the class and its bases, base first, on the
// instance as `p_context` has it, with its image: with `p_ready`, the check of
// the members that must be assigned and the @onready initializers (spec §6.4).
// False after a program error in one, which was reported.
bool run_initializers(const ClassImage &p_class, const InstanceContext &p_context, bool p_ready);

// Initializes the static variables of a class that has loaded (spec §4.8):
// its base's first, unless done, then its own and its inner classes'. False
// when any initialization ended in a program error, which was reported.
bool initialize_statics(const ClassHandle &p_image);

// A use of the class that the editor initializes its static variables for
// when it is the first (spec §12.6): through its name, a static variable's read
// or write or a static function's call, or the making of an instance but a
// placeholder. The class's file initializes as its load does in the game,
// where this does nothing. While the file initializes, a class of it waits its
// turn.
void use_class(const ClassImage &p_image);

// A pub static variable that the class declares or inherits (spec §4.8), as
// the engine and GDScript read and write it by name (§10.5), once its class
// is initialized; false when there is none. In the editor, where scripts do
// not run, its accessors do not either.
bool get_static(const ClassHandle &p_image, const godot::StringName &p_name, godot::Variant &r_value);
bool set_static(const ClassHandle &p_image, const godot::StringName &p_name, const godot::Variant &p_value);

// A member or static variable of the class, its value at `p_slot`, read or
// written by name (spec §10.5): through its accessors when `p_accessors`. A
// value that fails the entry check is a program error (§7.5, §10.1),
// reported at the variable, which keeps its value.
godot::Variant read_variable(const ClassHandle &p_image, const bytecode::Member &p_variable, uint8_t *p_slot, const InstanceContext &p_context, bool p_accessors);
void write_variable(const ClassHandle &p_image, const bytecode::Member &p_variable, uint8_t *p_slot, const InstanceContext &p_context, bool p_accessors, const godot::Variant &p_value);

// The call stack of the current thread, innermost last.
const std::vector<StackFrame> &stack();

// In debug builds, keeps the statement of this language running on this
// thread as where the object was freed, or queued for deletion (spec §3.3).
void record_free(uint64_t p_object, bool p_queued = false);
// " It was freed at ...", or empty when no such place is kept.
godot::String freed_site(uint64_t p_object);
// In debug builds, warns of what this language made that is still alive
// (spec §6.7, §12.5): the engine objects its new() made, and the instances
// of this language in `p_instances`, by class and place, or by class alone
// for those it did not make. Then lets go of the
// records while the engine can still free their names.
void report_leaks(std::vector<std::pair<godot::String, Site>> p_instances);

// Reports a program error at a line of the module's source (spec §8.1): the
// debugger breaks, and the engine logs it with the call stack. The editor logs
// each error of a place once, until its file's script reloads (§12.6).
void report_error(const ClassImage &p_image, const char *p_function, int p_line, const godot::String &p_message);
void forget_errors(const godot::StringName &p_file);

// Whether the node's parent is what the class's @parent(T) requires, as the
// node gets one (spec §6.4); false after reporting the program error.
bool check_parent(const ClassImage &p_image, godot::Object *p_node);

} // namespace vm

} // namespace petrichor
