#include "runtime/vm.h"

#include "bytecode/opcodes.h"
#include "runtime/debugger.h"
#include "runtime/load_cycles.h"
#include "runtime/method_callable.h"
#include "runtime/object_watch.h"
#include "runtime/task.h"
#include "runtime/text.h"

#include <godot_cpp/classes/class_db_singleton.hpp>
#include <godot_cpp/classes/engine.hpp>
#include <godot_cpp/classes/node.hpp>
#include <godot_cpp/classes/ref_counted.hpp>
#include <godot_cpp/classes/scene_tree.hpp>
#include <godot_cpp/classes/scene_tree_timer.hpp>
#include <godot_cpp/core/class_db.hpp>
#include <godot_cpp/core/error_macros.hpp>
#include <godot_cpp/core/object.hpp>
#include <godot_cpp/godot.hpp>
#include <godot_cpp/variant/callable_custom.hpp>
#include <godot_cpp/variant/utility_functions.hpp>

#include <algorithm>
#include <array>
#include <cmath>
#include <condition_variable>
#include <cstring>
#include <map>
#include <memory>
#include <mutex>
#include <new>
#include <optional>
#include <set>
#include <thread>
#include <typeinfo>

using namespace godot;

namespace petrichor {

using bytecode::NO_SLOT;
using bytecode::Op;
using bytecode::ValueType;

#ifdef DEBUG_ENABLED
struct SiteNames {
	String path;
	std::vector<StringName> functions;
};
#endif

// What a task runs: a function of this language, or for a task of a signal
// (spec §9.5) no function, with no image and no data, only the wait.
struct CoroutineFrame : std::enable_shared_from_this<CoroutineFrame> {
	ClassHandle image;
	InstanceContext context;
	// Kept by the frame, which a callback on another thread may hold after the
	// task ended; finish() lets go of the frame.
	TaskRef task;
	uint32_t function;
	uint8_t *data;
	size_t pc = 0;
	int line = 0;
	uint32_t destination = NO_SLOT;
	// Also read by the callbacks of what the frame awaits, on the thread they run on.
	std::atomic<uint64_t> generation{ 0 };
	// The awaited object was freed: tasks::frame() fails the wait once the
	// frame's deletions are done, unless the waiter's own object went too (spec §9.7).
	std::atomic<bool> awaited_freed{ false };
	std::atomic<uint64_t> lost_object{ 0 };
	// suspend() set what disconnect() lets go of.
	bool waits = false;
	// To `waiting`, one-shot as GDScript's (modules/gdscript/gdscript_vm.cpp:2643),
	// so it is gone once the signal came.
	bool connected = false;
	Signal waiting;
	Callable callback;
	Signal script_changed;
	Callable changed_callback;
	object_watch::Subscription watch;
	Variant held_state;
	TaskRef waited_task;
	uint64_t waiter = 0; // What waited_task calls once it ends.
	TaskRef signalled; // A task awaited through its CoroutineTask's completed (FastPaths::lazy_tasks).
	TaskRef child;
	// The slots that held self when the frame was suspended.
	std::vector<std::pair<uint32_t, ValueType>> let_go_of_self;

	// Takes the frame of a function that ran on the frame stack until it first
	// suspended, moved by its bytes, which leaves nothing in the old one to
	// destroy. The engine moves every Variant by its bytes in an Array's
	// storage (core/variant/array.cpp:47,
	// core/templates/cowdata.h:288-289, 323-324, 490-493; ed1daf0), so the
	// types a Variant holds, and the packed arrays and Variants of the slots,
	// move so; an Object slot holds an ObjectID and a pointer, and a Task slot a
	// pointer, which point to nothing in the frame.
	CoroutineFrame(const ClassHandle &p_image, uint32_t p_function, const InstanceContext &p_context, const TaskRef &p_task, const uint8_t *p_frame, int p_line) :
			image(p_image), context(p_context), task(p_task), function(p_function), data(static_cast<uint8_t *>(::operator new(p_image->frames[p_function].size))), line(p_line) {
		std::memcpy(data, p_frame, image->frames[function].size);
	}
	CoroutineFrame(const InstanceContext &p_context, const TaskRef &p_task) :
			context(p_context), task(p_task), function(0), data(nullptr) {}
	~CoroutineFrame() {
		disconnect();
		if (data) {
			image->frames[function].destroy(data);
		}
		::operator delete(data);
	}
	void disconnect();
	bool receive(const Variant &p_value, const OptionShape &p_shape = OptionShape());
	bool await_task(const TaskRef &p_task);
	void report_error(const String &p_message);
	void resume();
	// How the task ends once its function stopped running, `p_ok` unless it
	// had a program error: with the result in `r_value`, when there is one at
	// `p_result`, or Running when it suspended, letting go of self (spec §9.4).
	TaskState::State stopped(bool p_ok, const uint8_t *p_result, Variant &r_value);
	void complete_wait(uint64_t p_generation, const Variant &p_value);
	bool suspend(const Signal &p_signal, uint32_t p_dst, uint64_t p_watch, bool p_script = false);
	// The awaited object with the ObjectID was freed.
	void lose(uint64_t p_object);
};

// What a task does that waits for other tasks, its members, instead of
// running a function: t.settled() (spec §9.2), Task.any() and Task.all()
// (§9.5). It cancels the members it owns once it ends, and lets go of the
// others.
struct TaskJoin : std::enable_shared_from_this<TaskJoin> {
	enum class Kind {
		Settled,
		Any,
		All,
	};
	Kind kind = Kind::Settled;
	TaskRef task; // Its own, which keeps it until it ends.
	InstanceContext context;
	ClassHandle image;
	const TypeImage *result_type = nullptr; // The T of its Task[T]: Settled[T], int or void.
	// Where it was made, where awaiting a cancelled member is reported.
	std::string function;
	int line = 0;
	std::vector<TaskRef> members;
	std::vector<bool> owned;
	std::vector<bool> seen;
	size_t finished = 0;
	std::vector<uint64_t> waiters; // Each member's on_end().
	std::atomic<uint64_t> generation{ 0 };
	// A member cancelled as its object was freed in this frame: tasks::frame()
	// decides once the frame's deletions are done (§9.7).
	std::atomic<bool> awaited_freed{ false };
	size_t freed_member = 0;

	static TaskRef make(Kind p_kind, const std::vector<TaskRef> &p_members, const std::vector<bool> &p_owned, const TypeImage &p_result, const InstanceContext &p_context, const ClassHandle &p_image, const bytecode::Function &p_function, int p_line);
	void start();
	void member_ended(size_t p_member);
	Variant finished_value(const TaskState &p_member) const;
	Variant cancelled(const TaskState &p_member) const;
	void report_error(const String &p_message) const;
	std::vector<TaskRef> stop();
};

namespace {
// The lock of the active tasks: all of them, for clear(), each owner's, for
// cancel_owner(), and those whose awaited object was freed, for frame().
std::mutex tasks_mutex;
std::atomic<uint64_t> task_frame{ 0 };
std::atomic<uint64_t> last_serial{ 0 };
TaskList all_tasks;
std::vector<TaskRef> undecided;

// In the order the tasks started: a coroutine's is listed as it first
// suspends, after those it started meanwhile.
void insert_task(TaskList &r_list, TaskLinks TaskState::*p_links, TaskState *p_task) {
	TaskState *previous = r_list.last;
	while (previous && previous->serial > p_task->serial) {
		previous = (previous->*p_links).previous;
	}
	TaskState *next = previous ? (previous->*p_links).next : r_list.first;
	p_task->*p_links = { previous, next };
	(previous ? (previous->*p_links).next : r_list.first) = p_task;
	(next ? (next->*p_links).previous : r_list.last) = p_task;
}

void remove_task(TaskList &r_list, TaskLinks TaskState::*p_links, TaskState *p_task) {
	const TaskLinks links = p_task->*p_links;
	(links.previous ? (links.previous->*p_links).next : r_list.first) = links.next;
	(links.next ? (links.next->*p_links).previous : r_list.last) = links.previous;
	p_task->*p_links = TaskLinks();
}

// A task of the context's instance, which list_task() lists among its own.
TaskRef new_task(const InstanceContext &p_context, const std::string &p_result_key) {
	const TaskRef task = TaskRef::make();
	// The storage's, as a coroutine's owner may be freed before its task is made.
	task->owner_id = p_context.storage ? p_context.storage->owner_id : (p_context.owner ? instance_id(p_context.owner) : 0);
	task->owner_storage = p_context.storage.get();
	task->result_signature = p_result_key;
	return task;
}

// A task of a coroutine that ended before it suspended, for a caller that
// takes its Task (spec §9.1). Only its owner's freeing cancels it then (§9.3).
TaskRef ended_task(const InstanceContext &p_context, const std::string &p_result_key, TaskState::State p_state, const Variant &p_result = Variant(), const OptionShape &p_shape = OptionShape()) {
	const TaskRef task = new_task(p_context, p_result_key);
	task->result = p_result;
	task->result_shape = p_shape;
	task->state = p_state;
	if (p_state == TaskState::State::Cancelled) {
		task->owner_freed = true;
		task->owner_freed_frame = task_frame.load();
	}
	return task;
}

// Lists a new task once its frame or join is set, a coroutine's with the
// serial it took as it started. True when its owner went first; the task is
// then marked as cancelled with it (spec §9.7).
bool list_task(const TaskRef &p_task) {
	if (!p_task->serial) {
		p_task->serial = ++last_serial;
	}
	{
		std::lock_guard<std::mutex> lock(tasks_mutex);
		insert_task(all_tasks, &TaskState::among_all, p_task.get());
		if (p_task->owner_storage) {
			insert_task(p_task->owner_storage->tasks, &TaskState::among_owners, p_task.get());
		}
	}
	if (!fast_paths.lazy_tasks) {
		p_task->object();
	}
	if (!p_task->owner_storage || !p_task->owner_storage->coroutines_cancelled) {
		return false;
	}
	p_task->owner_freed = true;
	p_task->owner_freed_frame = task_frame.load();
	return true;
}

// While its frame or join still keeps the owner's storage.
void unlist_task(TaskState *p_task) {
	std::lock_guard<std::mutex> lock(tasks_mutex);
	remove_task(all_tasks, &TaskState::among_all, p_task);
	if (p_task->owner_storage) {
		remove_task(p_task->owner_storage->tasks, &TaskState::among_owners, p_task);
	}
}

std::vector<TaskRef> listed_tasks(const TaskList &p_list, TaskLinks TaskState::*p_links) {
	std::lock_guard<std::mutex> lock(tasks_mutex);
	std::vector<TaskRef> tasks;
	for (TaskState *task = p_list.first; task; task = (task->*p_links).next) {
		tasks.emplace_back(task);
	}
	return tasks;
}

// The task's awaited object was freed: tasks::frame() decides on it once the
// frame's deletions are done (spec §9.7).
void decide_later(const TaskRef &p_task) {
	std::lock_guard<std::mutex> lock(tasks_mutex);
	undecided.push_back(p_task);
}

class ResumeCallable : public CallableCustom {
	std::function<void(const Variant &)> callback;
	static bool equal(const CallableCustom *a, const CallableCustom *b) { return a == b; }
	static bool less(const CallableCustom *a, const CallableCustom *b) { return std::less<const CallableCustom *>()(a, b); }

public:
	explicit ResumeCallable(std::function<void(const Variant &)> p_callback) : callback(std::move(p_callback)) {}
	uint32_t hash() const override { return uint32_t(reinterpret_cast<uintptr_t>(this)); }
	String get_as_text() const override { return "Petrichor await"; }
	CompareEqualFunc get_compare_equal_func() const override { return equal; }
	CompareLessFunc get_compare_less_func() const override { return less; }
	ObjectID get_object() const override { return ObjectID(); }
	bool is_valid() const override { return true; }
	int get_argument_count(bool &r_valid) const override {
		r_valid = true;
		return 0;
	}
	void call(const Variant **p_args, int p_count, Variant &r_result, GDExtensionCallError &r_error) const override {
		r_error.error = GDEXTENSION_CALL_OK;
		Variant value;
		if (p_count == 1) {
			value = *p_args[0];
		} else if (p_count > 1) {
			Array args;
			for (int i = 0; i < p_count; ++i) {
				args.push_back(*p_args[i]);
			}
			value = args;
		}
		callback(value);
	}
};

// A task that finishes with what the signal passes (spec §9.5), as an await
// of it would receive it, and is cancelled once the signal's object is freed
// (§9.2); tasks::frame() decides that, as for other awaits (§9.7). Null when
// the signal cannot be connected to.
TaskRef signal_task(const InstanceContext &p_context, const Signal &p_signal, const std::string &p_result_key) {
	const TaskRef task = new_task(p_context, p_result_key);
	task->continuation = std::make_shared<CoroutineFrame>(p_context, task);
	if (list_task(task)) {
		task->finish(TaskState::State::Cancelled);
		return task;
	}
	std::lock_guard<std::recursive_mutex> lock(task->mutex);
	if (!task->continuation->suspend(p_signal, NO_SLOT, uint64_t(p_signal.get_object_id()))) {
		task->finish(TaskState::State::Failed);
		return TaskRef();
	}
	return task;
}

// What a static function, which has no instance, reads as its instance's state.
const std::atomic<bool> NO_INSTANCE_FREED{ false };

// GDScript's default limit (debug/settings/gdscript/max_call_stack,
// modules/gdscript/gdscript.cpp:2870); deeper recursion is a program error
// (spec §8.1) instead of a crash.
constexpr size_t MAX_CALL_DEPTH = 1024;

// The frames of this language on this thread, innermost last, for error lines
// and the debugger. It never grows past its first reservation, so that a
// function's record stays put while it runs.
thread_local std::vector<StackFrame> call_stack;
// The depth of call_stack at which the function that super.f() calls runs.
thread_local size_t super_depth = 0;

#ifdef DEBUG_ENABLED
struct Freed {
	uint64_t object = 0;
	Site site;
	bool queued = false;
};
struct Made {
	uint64_t object = 0;
	Site site;
};
// What a thread records for program errors and for the listing at exit. Its
// latest frees are in a ring that allocates nothing to record one: an older
// free shows no place, as AddressSanitizer forgets frees that left its
// quarantine. What its new() made is pruned of what was freed whenever it
// doubles.
struct ThreadRecords {
	static constexpr size_t FREES = 4096;
	std::array<Freed, FREES> frees;
	size_t freed = 0;
	std::vector<Made> made;
	size_t prune_at = 1024;
	std::atomic<bool> owned{ true }; // By a thread; one that ended leaves them to the next.
	std::atomic<bool> held{ false };
};
// A hold on a thread's records. A reader waits for it; the thread itself,
// recording, skips the record rather than wait. Its release is a plain store,
// where a mutex's costs a second atomic operation.
class Holding {
	ThreadRecords *records;

public:
	Holding(ThreadRecords &p_records, bool p_wait) :
			records(&p_records) {
		while (records->held.exchange(true, std::memory_order_acquire)) {
			if (!p_wait) {
				records = nullptr;
				return;
			}
			std::this_thread::yield();
		}
	}
	~Holding() {
		if (records) {
			records->held.store(false, std::memory_order_release);
		}
	}
	Holding(const Holding &) = delete;
	Holding &operator=(const Holding &) = delete;
	explicit operator bool() const { return records; }
};
// Every thread's records, which outlive the thread, so that what happened on
// threads that ended stays known, and the names of the sites. They are never
// deleted, as a thread may end after the library's statics; the listing at
// exit lets go of the names.
std::mutex all_records_lock;
std::vector<ThreadRecords *> all_records;
std::vector<SiteNames *> all_site_names;

// The statement of this language running on this thread.
Site here() {
	const StackFrame &frame = call_stack.back();
	const ClassImage &image = *frame.image;
	const SiteNames *names = image.site_names.load(std::memory_order_acquire);
	if (!names) {
		std::lock_guard<std::mutex> guard(all_records_lock);
		names = image.site_names.load(std::memory_order_relaxed);
		if (!names) {
			names = all_site_names.emplace_back(new SiteNames{ String(image.source), image.function_names });
			image.site_names.store(names, std::memory_order_release);
		}
	}
	return { names, uint32_t(frame.function - image.module.functions.data()), frame.line };
}

struct OwnRecords {
	ThreadRecords *records = nullptr;
	~OwnRecords() {
		if (records) {
			records->owned.store(false, std::memory_order_release);
		}
	}
};
thread_local OwnRecords thread_records;

ThreadRecords &own_records() {
	if (thread_records.records) {
		return *thread_records.records;
	}
	std::lock_guard<std::mutex> guard(all_records_lock);
	for (ThreadRecords *records : all_records) {
		bool owned = false;
		if (records->owned.compare_exchange_strong(owned, true, std::memory_order_acquire)) {
			return *(thread_records.records = records);
		}
	}
	return *(thread_records.records = all_records.emplace_back(new ThreadRecords()));
}

// Keeps where this language's new() made an engine object (spec §6.7).
void record_made(uint64_t p_object) {
	const Site site = here();
	ThreadRecords &records = own_records();
	const Holding holding(records, false);
	if (!holding) {
		return;
	}
	std::vector<Made> &made = records.made;
	if (made.size() >= records.prune_at) {
		made.erase(std::remove_if(made.begin(), made.end(), [](const Made &p_made) { return !gdextension_interface::object_get_instance_from_id(p_made.object); }), made.end());
		records.prune_at = std::max<size_t>(1024, 2 * made.size());
	}
	made.push_back({ p_object, site });
}
#endif

// The memory of the frames of this language on this thread, taken and given
// back last in first out, from blocks that do not move.
class FrameStack {
	static constexpr size_t BLOCK_SIZE = 64 * 1024;
	struct Block {
		std::unique_ptr<uint8_t[]> data;
		size_t size = 0;
		size_t used = 0;
	};
	std::vector<Block> blocks;
	size_t current = 0;

	static size_t aligned(uint32_t p_size) { return (size_t(p_size) + 15) & ~size_t(15); }

public:
	uint8_t *push(uint32_t p_size) {
		const size_t size = aligned(p_size);
		while (current < blocks.size() && blocks[current].size - blocks[current].used < size) {
			current++;
		}
		if (current == blocks.size()) {
			const size_t block_size = std::max(BLOCK_SIZE, size);
			blocks.push_back(Block{ std::make_unique<uint8_t[]>(block_size), block_size, 0 });
		}
		Block &block = blocks[current];
		uint8_t *data = block.data.get() + block.used;
		block.used += size;
		return data;
	}

	void pop(uint32_t p_size) {
		blocks[current].used -= aligned(p_size);
		while (current > 0 && blocks[current].used == 0) {
			current--;
		}
	}
};

thread_local FrameStack frame_stack;

// A frame of a function, constructed and destroyed by its layout.
class Frame {
	FrameStack &stack;
	const SlotLayout &layout;

public:
	uint8_t *const data;
	bool moved = false; // To a coroutine's frame on the heap, which destroys its values.

	Frame(FrameStack &p_stack, const SlotLayout &p_layout) :
			stack(p_stack), layout(p_layout), data(stack.push(p_layout.size)) {
		layout.construct(data);
	}
	~Frame() {
		if (!moved && !layout.destroyed.empty()) {
			layout.destroy(data);
		}
		stack.pop(layout.size);
	}
	Frame(const Frame &) = delete;
	Frame &operator=(const Frame &) = delete;
};

// An async function that runs on the frame stack, as a synchronous one does,
// until it first suspends: its task is made then, and holds its lock while the
// function runs on.
struct Start {
	uint32_t function;
	Frame &frame;
	const std::string &result_key; // As the caller sees it, which an override may give as another type (spec §4.6).
	uint64_t serial = ++last_serial; // Orders its task among the others as it started.
	TaskRef task;
	std::unique_lock<std::recursive_mutex> lock;
};

// The member that member_slot() finds on a placeholder.
constexpr uint32_t PLACEHOLDER_EXPORT = UINT32_MAX;

// Where an engine function reads a right operand that a unary operator does not have.
alignas(16) const uint8_t NOTHING[64] = {};

// The arguments of a call to the engine, from the instruction's (type, offset)
// pairs: each in its slot's own layout, or as a Variant where the function
// takes a Variant, for extra vararg arguments, or for every argument of a call
// by name, an object as a view of its slot. Kept on the C++ stack up to a few
// arguments.
class Arguments {
	static constexpr uint32_t INLINE = 8;
	struct Heap {
		std::vector<const void *> pointers;
		std::vector<Variant> variants;
		std::vector<ObjectView> views;
	};
	const void *inline_pointers[INLINE];
	alignas(Variant) uint8_t inline_variants[INLINE * sizeof(Variant)];
	uint32_t variant_count = 0;
	alignas(ObjectView) uint8_t inline_views[INLINE * sizeof(ObjectView)];
	uint32_t view_count = 0;
	Heap *heap = nullptr;

public:
	const void **pointers;

	// With `p_defaults`, those of the last parameters follow the arguments.
	Arguments(const std::vector<TypeImage> &p_types, uint8_t *p_frame, const uint32_t *p_pairs, uint32_t p_count, const std::vector<ValueType> *p_params, const std::vector<const void *> *p_defaults = nullptr) {
		const uint32_t total = p_defaults ? uint32_t(p_params->size()) : p_count;
		if (total > INLINE) {
			heap = new Heap();
			heap->pointers.resize(total);
			heap->variants.reserve(p_count); // Pointers into them stay valid.
			heap->views.reserve(p_count);
		}
		pointers = heap ? heap->pointers.data() : inline_pointers;
		for (uint32_t i = p_count; i < total; i++) {
			pointers[i] = (*p_defaults)[i - (total - p_defaults->size())];
		}
		for (uint32_t i = 0; i < p_count; i++) {
			const TypeImage &type = p_types[p_pairs[2 * i]];
			uint8_t *slot = p_frame + p_pairs[2 * i + 1];
			if (p_params && i < p_params->size() && (*p_params)[i] != ValueType::Variant) {
				pointers[i] = engine_argument((*p_params)[i], slot);
			} else if (type.storage == ValueType::Variant) {
				pointers[i] = slot;
			} else if (type.storage == ValueType::Object) {
				// A view needs no destruction.
				ObjectView *view = heap ? &heap->views.emplace_back(slot) : new (inline_views + view_count++ * sizeof(ObjectView)) ObjectView(slot);
				pointers[i] = &view->get();
			} else if (heap) {
				heap->variants.push_back(to_variant(type, slot));
				pointers[i] = &heap->variants.back();
			} else {
				pointers[i] = new (inline_variants + variant_count++ * sizeof(Variant)) Variant(to_variant(type, slot));
			}
		}
	}
	~Arguments() {
		for (uint32_t i = 0; i < variant_count; i++) {
			destroy_value(ValueType::Variant, inline_variants + i * sizeof(Variant));
		}
		delete heap;
	}
	Arguments(const Arguments &) = delete;
	Arguments &operator=(const Arguments &) = delete;

	const Variant **as_variants() { return reinterpret_cast<const Variant **>(pointers); }
};

void report_error(const ClassImage &p_image, const bytecode::Function &p_function, int p_line, const String &p_message) {
	vm::report_error(p_image, p_function.name.c_str(), p_line, p_message);
}

// An argument of a call from the engine that fails its entry check (spec §8.1, §10.1).
void report_argument(const ClassImage &p_image, const bytecode::Function &p_function, size_t p_param, const String &p_error) {
	report_error(p_image, p_function, int(p_function.line), vformat("Argument \"%s\" of %s(): %s.", to_godot(p_function.params[p_param].name), to_godot(p_function.name), p_error));
}

// A rest parameter of type `p_type` (spec §4.6): the `p_count` arguments,
// each as `p_argument(i)` gives it for an untyped Array, else as
// `p_assign(i, type, slot, error)` assigns it to a parameter of the element
// type (§8.1). False with what entry_check() gives on a mismatch in `r_error`.
template <typename Argument, typename Assign>
bool fill_rest(const TypeImage &p_type, uint8_t *p_slot, size_t p_count, Argument p_argument, Assign p_assign, String &r_error) {
	Array rest;
	if (!typed_array(p_type.check.element, p_type.check.class_name, p_type.check.script, rest, r_error)) {
		return false;
	}
	for (size_t i = 0; i < p_count; i++) {
		if (!p_type.item) {
			rest.push_back(p_argument(i));
			continue;
		}
		const TypeImage &item = *p_type.item;
		ValueBuffer element(item);
		if (!p_assign(i, item, element.data, r_error)) {
			if (!r_error.is_empty()) {
				r_error = vformat("%s at index %d", r_error, int64_t(i));
			}
			return false;
		}
		rest.push_back(item.box ? make_box(item, element.data, false) : to_variant(item, element.data));
	}
	*reinterpret_cast<Array *>(p_slot) = rest;
	return true;
}

template <typename T>
int64_t packed_size(ValueType p_type, const uint8_t *p_slot) {
	return static_cast<const T *>(packed_array(p_type, p_slot))->size();
}

// Of an Array, a packed array, a String, whose elements are its characters, or
// a value of a fixed size.
int64_t array_size(ValueType p_type, const uint8_t *p_slot) {
	switch (p_type) {
		case ValueType::Array:
			return reinterpret_cast<const Array *>(p_slot)->size();
		case ValueType::String:
			return reinterpret_cast<const String *>(p_slot)->length();
		case ValueType::PackedByteArray:
			return packed_size<PackedByteArray>(p_type, p_slot);
		case ValueType::PackedInt32Array:
			return packed_size<PackedInt32Array>(p_type, p_slot);
		case ValueType::PackedInt64Array:
			return packed_size<PackedInt64Array>(p_type, p_slot);
		case ValueType::PackedFloat32Array:
			return packed_size<PackedFloat32Array>(p_type, p_slot);
		case ValueType::PackedFloat64Array:
			return packed_size<PackedFloat64Array>(p_type, p_slot);
		case ValueType::PackedStringArray:
			return packed_size<PackedStringArray>(p_type, p_slot);
		case ValueType::PackedVector2Array:
			return packed_size<PackedVector2Array>(p_type, p_slot);
		case ValueType::PackedVector3Array:
			return packed_size<PackedVector3Array>(p_type, p_slot);
		case ValueType::PackedColorArray:
			return packed_size<PackedColorArray>(p_type, p_slot);
		case ValueType::PackedVector4Array:
			return packed_size<PackedVector4Array>(p_type, p_slot);
		default:
			return fixed_size(p_type);
	}
}

// A negative index counts from the end, as in GDScript, except in a value of a
// fixed size, which the engine refuses (core/variant/variant_setget.cpp:487; ed1daf0).
int64_t index_at(ValueType p_type, const uint8_t *p_slot, int64_t p_index) {
	return p_index < 0 && !fixed_size(p_type) ? p_index + array_size(p_type, p_slot) : p_index;
}

// The engine only reports an error when a read-only container is changed, or
// changes a copy (core/variant/array.cpp:104-108, 518); here it is a program
// error (spec §3.8).
bool is_read_only(ValueType p_type, const uint8_t *p_slot) {
	if (p_type == ValueType::Array) {
		return reinterpret_cast<const Array *>(p_slot)->is_read_only();
	}
	return p_type == ValueType::Dictionary && reinterpret_cast<const Dictionary *>(p_slot)->is_read_only();
}

String read_only_error(ValueType p_type) {
	return vformat("The %s is read-only, as Dictionary keys and the containers of constants are; change a duplicate() of it instead.", bytecode::value_type_name(p_type));
}

// A key or an element as GET_INDEX and SET_INDEX take it: a Variant in a
// container without types or as a box, otherwise in its slot's layout.
// A hot path that returns a Variant by value returns it where it is made,
// with if and return rather than a conditional expression, and a named one
// by its only return, so that no move follows. godot-cpp moves a Variant out
// of line by swapping its bytes in wide pieces, which stall on store
// forwarding when the Variant was just written field by field
// (thirdparty/godot-cpp/src/variant/variant.cpp:90-92, 551-554; 8070599).
Variant kept(const TypeImage *p_type, const uint8_t *p_slot) {
	if (!p_type || p_type->box) {
		return variant_at(p_slot);
	}
	return to_variant(*p_type, p_slot);
}

// The value of the key in the Dictionary, by one lookup that tells a missing
// key from a null value, as GDScript's keyed getter makes it
// (core/variant/variant_setget.cpp:1006-1014; ed1daf0): of a Variant of the
// Dictionary that takes no reference and is never destroyed.
Variant keyed_value(const uint8_t *p_dictionary, const Variant &p_key, bool &r_found) {
	alignas(Variant) uint8_t view[sizeof(Variant)] = {};
	*reinterpret_cast<int32_t *>(view) = Variant::DICTIONARY;
	std::memcpy(view + 8, p_dictionary, sizeof(Dictionary));
	return reinterpret_cast<const Variant *>(view)->get_keyed(p_key, r_found);
}

// A key as a diagnostic shows it, a box as its value.
String key_text(const Variant &p_key) {
	return type_of(p_key) == Variant::CALLABLE ? String(p_key) : UtilityFunctions::var_to_str(p_key);
}

// Whether calling the Callable would reach an object that was freed, or none,
// which is a program error of the caller (spec §3.3, §3.11): the engine checks
// that of a Callable that is not custom only in debug builds, and of a custom
// one tells no caller that sees only the result
// (core/variant/callable.cpp:44-70, ed1daf0).
bool target_freed(const Callable &p_callable) {
	return p_callable.is_custom() ? !p_callable.is_valid() : !p_callable.get_object();
}

// What is read out of a container is checked against its type where the
// engine does not keep it: a container below the first level (spec §3.8), an
// enum of this language, which the engine holds as int (§3.7), and an
// interface, which it holds as the class its objects have (§3.9).
bool checked_when_read(const TypeImage &p_type) {
	if (p_type.kind == bytecode::TypeKind::Option) {
		return checked_when_read(*p_type.element);
	}
	return p_type.enum_checked || p_type.kind == bytecode::TypeKind::Array || p_type.kind == bytecode::TypeKind::Dictionary || !p_type.check.interface.is_empty();
}

// "Expected Array[int], found Array.", as CHECK_OBJECT says it.
String read_error(const TypeImage &p_type, const Variant &p_value) {
	const String mismatch = entry_mismatch(p_type, p_value);
	return mismatch.substr(0, 1).to_upper() + mismatch.substr(1) + ".";
}

enum class ElementRead {
	Done,
	Past, // The index is past the end.
	Misfit, // An element of the Array does not fit the type.
};

// The element at a non-negative index of an Array or a packed array, into its
// slot as GET_INDEX reads it (spec §3.8).
// With `p_copy`, the element is read from a copy: what dst held, released as
// it is written, may run code that changes the Array.
ElementRead read_element(const TypeImage &p_base, const TypeImage &p_element, const uint8_t *p_container, int64_t p_index, uint8_t *p_dst, bool p_copy) {
	if (p_base.storage != ValueType::Array) {
		if (p_index >= array_size(p_base.storage, p_container)) {
			return ElementRead::Past;
		}
		get_packed_element(p_base.storage, p_container, p_index, p_dst);
		return ElementRead::Done;
	}
	// Null past the end, without an error (core/extension/gdextension_interface.cpp:1289-1295).
	const Variant *value = static_cast<const Variant *>(gdextension_interface::array_operator_index_const(p_container, p_index));
	if (!value) {
		return ElementRead::Past;
	}
	// As from_variant() reads a scalar, without its calls.
	if (p_element.kind == bytecode::TypeKind::Value && is_scalar(p_element.storage)) {
		return scalar_from_variant(p_element.storage, *value, p_dst) ? ElementRead::Done : ElementRead::Misfit;
	}
	std::optional<Variant> copy;
	if (!from_variant(p_element, p_copy ? copy.emplace(*value) : *value, p_dst, checked_when_read(p_element))) {
		return ElementRead::Misfit;
	}
	// A packed array read from a read-only Array is a copy (spec §3.8).
	if (p_element.may_hold_packed && holds_packed(p_element, p_dst) && reinterpret_cast<const Array *>(p_container)->is_read_only()) {
		unshare(p_element, p_dst);
	}
	return ElementRead::Done;
}

// The program error of an element that does not fit, read again.
String misfit_error(const TypeImage &p_element, const uint8_t *p_array, int64_t p_index) {
	return read_error(p_element, (*reinterpret_cast<const Array *>(p_array))[p_index]);
}

// The instructions below make values of their own here, out of run(), whose
// frame every call of this language nests, up to MAX_CALL_DEPTH of them on
// the thread's stack. Each is false after it sets helper_error() to the error of
// its program error.
#ifdef _MSC_VER
#define PETRICHOR_NOINLINE __declspec(noinline)
#define PETRICHOR_INLINE __forceinline
#else
#define PETRICHOR_NOINLINE __attribute__((noinline))
#define PETRICHOR_INLINE inline __attribute__((always_inline))
#endif

// Made on first use and never destroyed: no godot-cpp value may be made before
// the engine loads the library, or destroyed after it unloads it.
PETRICHOR_NOINLINE String &helper_error() {
	thread_local String *error = nullptr;
	if (!error) {
		error = new String();
	}
	return *error;
}

// The arguments of a call through an untyped view that do not fit the types
// the container has, or the elements of an untyped container that fills one of
// the type `p_filled` (spec §3.8). get_or_add() takes its default only for a
// missing key (core/variant/dictionary.cpp:188-200; ed1daf0).
PETRICHOR_NOINLINE bool arguments_fit(const bytecode::BuiltinMethodCall &p_method, const bytecode::ContainerMethod &p_container, const void *const *p_args, const uint8_t *p_base, const TypeImage *p_filled) {
	String &r_error = helper_error();
	const Variant container = to_variant(p_method.base, p_base);
	const auto argument = [&](uint32_t p_index) {
		return p_method.params[p_index] == ValueType::Variant ? *static_cast<const Variant *>(p_args[p_index]) : to_variant(p_method.params[p_index], static_cast<const uint8_t *>(p_args[p_index]));
	};
	for (uint32_t i = 0; i < 2 && i < p_method.params.size(); i++) {
		const ElementRole role = p_container.args[i];
		const bool unused = i == 1 && (p_method.method == "get" || (p_method.method == "get_or_add" && Dictionary(container).has(argument(0))));
		if (role == ElementRole::None || (role == ElementRole::Entries && !p_container.fills) || unused) {
			continue;
		}
		r_error = untyped_misfit(container, role, argument(i), p_filled);
		if (!r_error.is_empty()) {
			return false;
		}
	}
	return true;
}

// An element, or a key and with `p_value` its value, written or looked up
// through an untyped view (spec §3.8). A container without types takes any.
PETRICHOR_NOINLINE bool entry_fits(const TypeImage &p_base, const uint8_t *p_container, const uint8_t *p_key, const uint8_t *p_value) {
	const auto fits = [](const Variant &p_typed, ElementRole p_role, const Variant &p_entry) {
		return (helper_error() = untyped_misfit(p_typed, p_role, p_entry)).is_empty();
	};
	if (p_base.storage == ValueType::Array) {
		const Array &array = *reinterpret_cast<const Array *>(p_container);
		return !array.is_typed() || fits(array, ElementRole::Element, kept(p_base.item, p_value));
	}
	const Dictionary &dictionary = *reinterpret_cast<const Dictionary *>(p_container);
	return (!dictionary.is_typed_key() || fits(dictionary, ElementRole::Key, kept(p_base.key, p_key))) &&
			(!p_value || !dictionary.is_typed_value() || fits(dictionary, ElementRole::Value, kept(p_base.item, p_value)));
}

// The calls of the function that map(), sort_custom() and the like take, as
// the engine's Callable.call() makes them, until one cannot be made, which is
// a program error (spec §3.8). One whose object was freed is not made: the
// engine would call a method on null in a release build. A Callable of this
// library is called without the engine's dispatch
// (core/variant/callable.cpp:44-70; ed1daf0).
struct Callback {
	const Callable &function;
	const StringName &call_method;
	Variant held;
	const CallableCustom *custom;
	GDExtensionCallError error = { GDEXTENSION_CALL_OK, 0, 0 };
	int count = 0; // The arguments of the last call.

	Callback(const Callable &p_function, const StringName &p_call_method) :
			function(p_function), call_method(p_call_method), held(p_function), custom(p_function.get_custom()) {}

	bool call(const Variant **p_args, int p_argc, Variant &r_result) {
		count = p_argc;
		if (custom ? !custom->is_valid() : target_freed(function)) {
			error.error = GDEXTENSION_CALL_ERROR_INSTANCE_IS_NULL;
		} else if (custom) {
			custom->call(p_args, p_argc, r_result, error);
		} else {
			held.callp(call_method, p_args, p_argc, r_result, error);
		}
		return error.error == GDEXTENSION_CALL_OK;
	}
};

// A Callback as the function of the engine's sort_custom(), bsearch_custom(),
// find_custom() and rfind_custom(), which print the error of a call and go on
// (core/variant/array.cpp:392-475, core/variant/callable.cpp:598-606;
// ed1daf0): from the call that cannot be made it gives false without a call,
// so that the engine ends quietly. The engine keeps it no longer than the
// method runs, while the Callback lives.
class CallbackCallable : public CallableCustom {
	Callback &callback;

	static bool equal(const CallableCustom *p_a, const CallableCustom *p_b) { return p_a == p_b; }
	static bool less(const CallableCustom *p_a, const CallableCustom *p_b) { return p_a < p_b; }

public:
	explicit CallbackCallable(Callback &p_callback) :
			callback(p_callback) {}

	uint32_t hash() const override { return uint32_t(uintptr_t(this) >> 4); }
	String get_as_text() const override { return callback.held.stringify(); }
	CompareEqualFunc get_compare_equal_func() const override { return equal; }
	CompareLessFunc get_compare_less_func() const override { return less; }
	bool is_valid() const override { return true; }
	ObjectID get_object() const override { return ObjectID(); }
	void call(const Variant **p_args, int p_argc, Variant &r_result, GDExtensionCallError &r_error) const override {
		r_error.error = GDEXTENSION_CALL_OK;
		if (callback.error.error != GDEXTENSION_CALL_OK || !callback.call(p_args, p_argc, r_result)) {
			r_result = false;
		}
	}
};

// map(), filter(), reduce(), any() or all() of an Array, into `r_result`:
// to the end the array has at each step, the function given a copy of the
// element, which filter() keeps (spec §3.8). Nothing when a call cannot be
// made.
PETRICHOR_NOINLINE void run_over(bytecode::Replaced p_method, const Array &p_array, const void *const *p_args, Callback &r_callback, void *r_result) {
	using Replaced = bytecode::Replaced;
	Array made;
	if (p_method == Replaced::Filter && p_array.is_typed()) {
		made.set_typed(uint32_t(p_array.get_typed_builtin()), p_array.get_typed_class_name(), p_array.get_typed_script());
	}
	const bool reduces = p_method == Replaced::Reduce;
	Variant accumulated = reduces ? *static_cast<const Variant *>(p_args[1]) : Variant();
	int64_t i = 0;
	// Without a start, from the first element (core/variant/array.cpp:655-658).
	if (reduces && type_of(accumulated) == Variant::NIL && !p_array.is_empty()) {
		accumulated = p_array[0];
		i = 1;
	}
	const int argc = reduces ? 2 : 1;
	bool decided = false; // An element passed any()'s function, or failed all()'s.
	for (; !decided && i < p_array.size(); i++) {
		const Variant element = p_array[i];
		const Variant *args[] = { &accumulated, &element };
		Variant got;
		if (!r_callback.call(args + 2 - argc, argc, got)) {
			return;
		}
		if (p_method == Replaced::Map) {
			made.push_back(got);
		} else if (p_method == Replaced::Filter) {
			if (got.booleanize()) {
				made.push_back(element);
			}
		} else if (reduces) {
			accumulated = got;
		} else {
			decided = got.booleanize() == (p_method == Replaced::Any);
		}
	}
	if (reduces) {
		*static_cast<Variant *>(r_result) = accumulated;
	} else if (p_method == Replaced::Map || p_method == Replaced::Filter) {
		*static_cast<Array *>(r_result) = made;
	} else {
		*static_cast<uint64_t *>(r_result) = decided == (p_method == Replaced::Any) ? 1 : 0;
	}
}

// The value of a Variant in a slot of its type (spec §5.4).
PETRICHOR_NOINLINE bool read_variant(const TypeImage &p_type, const uint8_t *p_variant, uint8_t *p_slot) {
	const Variant &value = variant_at(p_variant);
	if (from_variant(p_type, value, p_slot, true)) {
		return true;
	}
	helper_error() = read_error(p_type, value);
	return false;
}

// `T(v)` as GDScript converts (core/variant/variant_construct.cpp:264-289;
// ed1daf0, spec §3.13).
PETRICHOR_NOINLINE bool construct_from(const TypeImage &p_type, const uint8_t *p_variant, uint8_t *p_slot) {
	const Variant &value = variant_at(p_variant);
	const GDExtensionConstVariantPtr arg = value._native_ptr();
	Variant made;
	GDExtensionCallError error;
	gdextension_interface::variant_construct(GDExtensionVariantType(variant_type(p_type.storage)), made._native_ptr(), &arg, 1, &error);
	if (error.error == GDEXTENSION_CALL_OK && from_variant(p_type, made, p_slot, true)) {
		return true;
	}
	helper_error() = vformat("%s() cannot convert %s.", type_description(p_type), describe_value(value));
	return false;
}

// An object of the class: the engine class, with the script when the class is
// one of this language, as PetScript.new() makes it; the script's instance
// runs the initializers and, unless `p_without_init`, _init() (spec §6.1).
// `r_initialized` is false after a program error in them, which was reported:
// the object is not handed out then.
PETRICHOR_NOINLINE bool new_object(const ClassImage &p_image, uint32_t p_class, bool p_without_init, uint8_t *p_slot, bool &r_initialized) {
	r_initialized = true;
	const Variant object = ClassDBSingleton::get_singleton()->instantiate(p_image.classes[p_class]);
	if (object.get_type() != Variant::OBJECT || !object.booleanize()) {
		helper_error() = vformat("Cannot construct %s.", p_image.classes[p_class]);
		return false;
	}
	if (!p_image.class_scripts[p_class].is_empty()) {
		// Made just now, it is alive.
		Object *made = internal::get_object_instance_binding(object_pointer(object));
		Variant script;
		const ClassHandle link = p_image.link_class(p_class, true, &script);
		if (!attach_script(made, p_image.classes[p_class], link ? script : class_script(p_image.class_scripts[p_class]), link, p_without_init, nullptr, r_initialized)) {
			if (!Object::cast_to<RefCounted>(made)) {
				memdelete(made);
			}
			helper_error() = link || refused_load().is_empty() ? vformat("Cannot construct %s: it has errors.", link ? class_label(*link) : class_path_label(p_image.class_scripts[p_class])) : refused_load();
			return false;
		}
		if (!r_initialized) {
			discard(object);
			return false;
		}
	}
	set_object(p_slot, object);
#ifdef DEBUG_ENABLED
	if (p_image.class_scripts[p_class].is_empty()) {
		record_made(*reinterpret_cast<const uint64_t *>(p_slot)); // Its ObjectID.
	}
#endif
	return true;
}

const char *const TOO_DEEP = "The value nests more than 100 levels deep, or holds itself.";

// Whether a walk went deeper than walks go since this was last asked (spec
// §3.6). The count, mostly 0, spares reading the thread's flag.
bool too_deep() {
	return unasked_walks.load(std::memory_order_relaxed) != 0 && walked_too_deep();
}

// `==` by the engine's operator table (spec §5.2), or with `p_pattern` the
// match of a pattern, of its type first, String and StringName alike (§5.6).
PETRICHOR_NOINLINE bool compare_variants(const uint8_t *p_a, const uint8_t *p_b, bool p_pattern, uint64_t &r_equal) {
	const Variant &a = variant_at(p_a);
	const Variant &b = variant_at(p_b);
	const auto stringy = [](Variant::Type p_type) { return p_type == Variant::STRING || p_type == Variant::STRING_NAME; };
	r_equal = 0;
	if (p_pattern && type_of(a) != type_of(b) && !(stringy(type_of(a)) && stringy(type_of(b)))) {
		return true;
	}
	Variant result;
	bool valid = false;
	Variant::evaluate(Variant::OP_EQUAL, a, b, result, valid);
	if (too_deep()) {
		helper_error() = TOO_DEEP;
		return false;
	}
	if (!valid) {
		helper_error() = vformat("Cannot compare %s with %s.", describe_value(a), describe_value(b));
		return false;
	}
	r_equal = result.booleanize() ? 1 : 0;
	return true;
}

// What an object must be to fit the class table's entry `p_index`.
ValueCheck class_check(const ClassImage &p_image, uint32_t p_index) {
	ValueCheck check;
	check.class_name = p_image.classes[p_index];
	check.script = p_image.class_scripts[p_index];
	check.interface = p_image.class_interfaces[p_index];
	check.nullable = false;
	return check;
}

/* Static variables (spec §4.8) */

// The classes whose static initialization runs on this thread, innermost last.
thread_local std::vector<const ClassImage *> initializing;
// The files whose classes initialize on this thread, one after another, by
// the static variables of their top classes, which the images of a file share.
thread_local std::vector<const Statics *> initializing_files;
// Guards the states of static variables, which another thread waits on while
// one thread initializes them.
std::mutex statics_mutex;
std::condition_variable statics_changed;

// What the class's initialization is doing: the initializer of a static
// variable, or _static_init().
String initializing_part(const ClassImage &p_image) {
	const std::vector<bytecode::Member> &variables = p_image.module.statics;
	for (size_t i = p_image.statics->next; i < variables.size(); i++) {
		if (!variables[i].has_initial) {
			return class_label(p_image) + "." + to_godot(variables[i].name);
		}
	}
	return class_label(p_image) + "._static_init()";
}

void set_state(Statics &r_statics, Statics::State p_state) {
	{
		std::lock_guard<std::mutex> lock(statics_mutex);
		r_statics.state.store(p_state, std::memory_order_release);
	}
	statics_changed.notify_all();
}

bool initialize_class(const ClassHandle &p_image);

// The class at the top of the class's file, whose static initialization takes
// the file's inner classes after its own (spec §4.8).
ClassHandle file_class(const ClassImage &p_image) {
	return { p_image.file->shared_from_this(), 0 };
}

// A base of another file initializes with the rest of its file, as its file
// did on loading in the game before the class's file loaded (spec §4.8,
// §12.6); false when the base's initialization ended in a program error.
bool initialize_base(const ClassHandle &p_base, const ClassImage &p_class) {
	if (p_base->file != p_class.file) {
		const ClassHandle top = file_class(*p_base);
		if (top->statics->state.load(std::memory_order_acquire) == Statics::State::Uninitialized) {
			vm::initialize_statics(top);
		}
	}
	return initialize_class(p_base);
}

// The class's own static initialization, after its base's; false when it, or
// its base's, ended in a program error.
bool initialize_class(const ClassHandle &p_image) {
	Statics &statics = *p_image->statics;
	{
		std::unique_lock<std::mutex> lock(statics_mutex);
		// Another thread finishes what it started; on this one, whoever asks
		// learns where it stands from the variable it reads.
		statics_changed.wait(lock, [&] { return statics.state.load(std::memory_order_acquire) != Statics::State::Initializing || statics.thread == std::this_thread::get_id(); });
		if (statics.state.load(std::memory_order_acquire) != Statics::State::Uninitialized) {
			return statics.state.load(std::memory_order_acquire) != Statics::State::Failed;
		}
		statics.state.store(Statics::State::Initializing, std::memory_order_release);
		statics.thread = std::this_thread::get_id();
		statics.next = 0;
	}
	initializing.push_back(p_image.get());
	const ClassHandle base = p_image->base_class_image();
	bool ok = !base || initialize_base(base, *p_image);
	if (ok && p_image->module.static_init_function >= 0) {
		GDExtensionCallError error;
		bool failed = false;
		vm::invoke_engine(p_image, p_image->module.static_init_function, InstanceContext(), nullptr, 0, error, &failed);
		ok = !failed;
	}
	initializing.pop_back();
	set_state(statics, ok ? Statics::State::Initialized : Statics::State::Failed);
	return ok;
}

// Whether the static variable may be used now, which first initializes its
// class if that has not begun; otherwise why not.
bool static_ready(const ClassImage &p_owner, uint32_t p_variable, String &r_error) {
	Statics &statics = *p_owner.statics;
	const String name = class_label(p_owner) + "." + to_godot(p_owner.module.statics[p_variable].name);
	while (true) {
		switch (statics.state.load(std::memory_order_acquire)) {
			case Statics::State::Initialized:
				return true;
			case Statics::State::Failed:
				r_error = vformat("%s cannot be used: the static initialization of %s failed.", name, class_label(p_owner));
				return false;
			case Statics::State::Uninitialized:
				vm::use_class(p_owner);
				if (statics.state.load(std::memory_order_acquire) == Statics::State::Uninitialized) {
					// Its file initializes, and would reach it later.
					initialize_class(p_owner.self_handle());
				}
				continue;
			case Statics::State::Initializing: {
				if (statics.thread != std::this_thread::get_id()) {
					initialize_class(p_owner.self_handle());
					continue;
				}
				const auto at = std::find(initializing.begin(), initializing.end(), &p_owner);
				if (at == initializing.end() || at + 1 == initializing.end()) {
					// Its own initialization, also in a function it calls.
					if (p_owner.module.statics[p_variable].has_initial || p_variable < statics.next) {
						return true;
					}
					r_error = vformat("%s is used before its initializer runs: static variables are initialized in declaration order.", name);
					return false;
				}
				String chain;
				for (auto it = at; it != initializing.end(); ++it) {
					chain += initializing_part(**it) + String::utf8(" → ");
				}
				r_error = vformat("Static initialization cycle: %s%s.", chain, name);
				return false;
			}
		}
	}
}

// What an await received, into its destination `p_dst` in a frame of the
// function, if it has one, checked as the slot's type (spec §9.6), and made
// from a type of the shape `p_shape` if it is a task's result: false when it
// does not fit, with why in `r_mismatch`, empty after a program error that was
// reported.
bool receive_value(const ClassImage &p_image, const bytecode::Function &p_function, uint8_t *p_frame, uint32_t p_dst, const Variant &p_value, String &r_mismatch, const OptionShape &p_shape = OptionShape()) {
	if (p_dst == NO_SLOT) {
		return true;
	}
	for (const auto &slot : p_function.slots) {
		if (slot.offset == p_dst) {
			return entry_check_as(p_image.types[slot.type], p_value, p_shape, p_frame + p_dst, r_mismatch);
		}
	}
	return false;
}

// The value of a place outside the frame that user code may replace while an
// instruction uses it (opcodes.h): the instruction works on this copy, which
// shares a container's elements and keeps them alive.
class Held {
	const ValueType type;
	alignas(16) uint8_t data[LARGEST_VALUE];

public:
	Held(ValueType p_type, const uint8_t *p_value) :
			type(p_type) {
		copy_new(type, data, p_value);
	}
	~Held() { destroy_value(type, data); }
	Held(const Held &) = delete;
	Held &operator=(const Held &) = delete;
	uint8_t *get() { return data; }
};

class Execution;
} //namespace

namespace vm {
struct SlotArgs {
	Execution &caller;
	const uint32_t *instruction;
	uint8_t *frame;
	const TypeImage &result;
	const bytecode::Function &function;
	int line;
	bool signature_matches;

	bool copies(const TypeImage &p_from, const TypeImage &p_to) const {
		return p_from.layout == p_to.layout && (signature_matches || (p_to.box && p_to.box == p_from.box) || (p_to.kind == bytecode::TypeKind::Value && p_to.check.nullable));
	}
};

struct VariantArgs {
	const Variant **values;
	int64_t count;
	Variant &result;
	GDExtensionCallError &error;
	bool task;
	CallBridge *bridge;
};

struct CallRequest {
	const ClassImage &lookup;
	int function;
	const InstanceContext &context;
	CallBoundary boundary;
	const uint8_t *captures;
	const uint8_t *bound_self;
	SlotArgs *slots;
	VariantArgs *variants;

	template <bool Slots>
	bool bind(const ClassImage &p_image, int p_index, uint8_t *p_frame, size_t p_argc) const;
};

template <bool Slots>
bool invoke_with_args(CallRequest &p_request);

PETRICHOR_INLINE bool invoke(CallRequest &p_request) {
	return p_request.slots ? invoke_with_args<true>(p_request) : invoke_with_args<false>(p_request);
}
} //namespace vm

namespace {
class Execution {
	template <bool Slots>
	friend bool vm::invoke_with_args(vm::CallRequest &p_request);
	friend struct vm::CallRequest;
	const ClassImage &image;
	const InstanceContext &context;
	// Whether the engine's debugger is on, which does not change while the
	// engine runs (core/debugger/engine_debugger.h:106); asked once per call
	// from the engine, since asking is a call into the engine.
	const bool debugging;
	std::vector<StackFrame> &stack;
	FrameStack &frames;
	struct StaticTarget {
		ClassHandle image;
		uint32_t generation = 0;
		uint32_t call = NO_SLOT;
		int function = -1;
	};
	std::optional<StaticTarget> static_target;
	// self as a Variant, made when an instruction first needs it.
	alignas(Variant) uint8_t self_storage[sizeof(Variant)] = {};
	bool has_self = false;
	bool returned_at_once = false;
	// An instruction's place of another object's member that names an @export
	// member of a placeholder in the editor, which has no slot (spec §12.6):
	// outside_frame() found it, without an error, and the instruction runs
	// again on it once borrowed (on_placeholder()). Only paths that failed to
	// find a slot look at these.
	uint32_t placeholder_place = NO_SLOT;
	struct Borrowed {
		ValueBuffer value;
		uint32_t place;
		Borrowed(const TypeImage &p_type, uint32_t p_place) :
				value(p_type), place(p_place) {}
	};
	Borrowed *lent = nullptr;

	Variant &self() {
		if (!has_self) {
			new (self_storage) Variant(context.owner);
			has_self = true;
		}
		return variant_at(self_storage);
	}

	PETRICHOR_NOINLINE bool fail(const bytecode::Function &p_fn, int p_line, const String &p_message) {
		report_error(image, p_fn, p_line, p_message);
		return false;
	}

	PETRICHOR_NOINLINE bool fail_cstr(const bytecode::Function &p_fn, int p_line, const char *p_message) {
		report_error(image, p_fn, p_line, String(p_message));
		return false;
	}

	// With where this language freed the object, in debug builds (spec §3.3).
	PETRICHOR_NOINLINE bool fail_freed(const bytecode::Function &p_fn, int p_line, const char *p_message, uint64_t p_object) {
		return fail(p_fn, p_line, p_message + vm::freed_site(p_object));
	}

	PETRICHOR_NOINLINE bool fail_self_freed(const bytecode::Function &p_fn, int p_line) {
		return fail_freed(p_fn, p_line, "self was freed, or lost its script, while this method ran.", context.storage->owner_id);
	}

	// A function value whose object was freed or, when `p_freed` is false,
	// that cannot be called; in the editor its object may have become a
	// placeholder since it was made, as a save makes one (spec §12.6). The
	// engine reports a custom Callable that is not valid as it does a null
	// object (core/variant/callable.cpp:44-52; 6b1d992), also one that names
	// no object, as Callable.create() of a method its value lacks or a bind()
	// of a box of another type, so freed is told only of one that names an
	// object that is gone.
	PETRICHOR_NOINLINE bool fail_value_gone(const Callable &p_function, bool p_freed, const bytecode::Function &p_fn, int p_line) {
		String why;
		bool exported = false;
		if (placeholder_of(gdextension_interface::object_get_instance_from_id(uint64_t(p_function.get_object_id())), StringName(), why, exported)) {
			return fail(p_fn, p_line, vformat("The function value cannot be called: %s.", why));
		}
		if (const String made = made_before_save(p_function); !made.is_empty()) {
			return fail(p_fn, p_line, vformat("The function value cannot be called: %s changed more than function bodies since it was made.", made));
		}
		const uint64_t object = uint64_t(p_function.get_object_id());
		const bool freed = p_freed && object != 0 && !gdextension_interface::object_get_instance_from_id(object);
		return freed ? fail_freed(p_fn, p_line, "The function value's object was freed.", object) : fail_cstr(p_fn, p_line, "The function value cannot be called.");
	}

	// A function value that `p_method`() could not call with `p_count`
	// arguments, by the engine's error (spec §3.8, §3.11).
	PETRICHOR_NOINLINE bool fail_uncalled(const Callable &p_function, const GDExtensionCallError &p_error, const char *p_method, int p_count, const bytecode::Function &p_fn, int p_line) {
		if (p_error.error == GDEXTENSION_CALL_ERROR_TOO_MANY_ARGUMENTS || p_error.error == GDEXTENSION_CALL_ERROR_TOO_FEW_ARGUMENTS) {
			return fail(p_fn, p_line, vformat("%s() passes %d argument(s), but the function takes %d.", p_method, p_count, p_error.expected));
		}
		return fail_value_gone(p_function, p_error.error == GDEXTENSION_CALL_ERROR_INSTANCE_IS_NULL, p_fn, p_line);
	}

	PETRICHOR_NOINLINE bool fail_helper(const bytecode::Function &p_fn, int p_line) {
		report_error(image, p_fn, p_line, helper_error());
		return false;
	}

	PETRICHOR_NOINLINE bool fail_too_deep(const bytecode::Function &p_fn, int p_line) {
		return fail_cstr(p_fn, p_line, TOO_DEEP);
	}

	// Reports an instruction's walk that went deeper than walks go (spec §3.6).
	// The helpers of instructions that may walk ask, not the dispatch loop: a
	// check there slowed loops that never walk.
	bool within_depth(const bytecode::Function &p_fn, int p_line) {
		return !too_deep() || fail_too_deep(p_fn, p_line);
	}

	PETRICHOR_NOINLINE bool fail_stack_overflow() {
		const StackFrame &caller = stack.back();
		report_error(*caller.image, *caller.function, caller.line, vformat("Stack overflow: more than %d calls deep. Check for infinite recursion.", int64_t(MAX_CALL_DEPTH)));
		return false;
	}

	PETRICHOR_NOINLINE bool fail_float_to_int(const bytecode::Function &p_fn, int p_line, double p_value) {
		return fail(p_fn, p_line, vformat("Cannot convert %s to int: out of range.", p_value));
	}

	PETRICHOR_NOINLINE bool fail_shift(const bytecode::Function &p_fn, int p_line, int64_t p_a, int64_t p_b, bool p_left) {
		if (p_a < 0 || p_b < 0) {
			return fail(p_fn, p_line, vformat("Cannot compute %d %s %d: a shift takes operands that are not negative.", p_a, p_left ? "<<" : ">>", p_b));
		}
		return fail(p_fn, p_line, vformat("Cannot compute %d %s %d: a shift by 64 or more bits is undefined.", p_a, p_left ? "<<" : ">>", p_b));
	}

	PETRICHOR_NOINLINE bool fail_pow_int(const bytecode::Function &p_fn, int p_line, int64_t p_exp) {
		return fail(p_fn, p_line, vformat("Cannot compute 0 ** %d: division by zero.", p_exp));
	}

	PETRICHOR_NOINLINE bool fail_check_enum(const bytecode::Function &p_fn, int p_line, uint32_t p_type, int64_t p_value) {
		return fail(p_fn, p_line, vformat("%d is none of the values of %s.", p_value, type_description(image.types[p_type])));
	}

	PETRICHOR_NOINLINE bool fail_unassigned(const bytecode::Function &p_fn, int p_line, const ClassImage &p_owner, uint32_t p_member) {
		// Spec §6.3; §6.2: no one assigned a member that must be.
		return fail(p_fn, p_line, vformat(p_owner.module.members[p_member].is_onready ? "\"%s\" is read before the node is ready." : "\"%s\" has not been assigned.", p_owner.member_names[p_member]));
	}

	// The class's own members that must be assigned, as the node becomes ready
	// (spec §6.4), with the ways to assign one that the compiler checks (§6.2).
	PETRICHOR_NOINLINE bool check_provided(const bytecode::Function &p_fn, uint8_t *p_members) {
		for (uint32_t m = image.module.inherited_members; m < image.module.members.size(); m++) {
			const bytecode::Member &member = image.module.members[m];
			if (member.must_assign && !image.assigned(p_members, m)) {
				const String name = image.member_names[m];
				const char *scene = member.is_export ? "set it in the scene, " : "";
				return fail(p_fn, int(member.line), vformat("\"%s\" has not been assigned before ready. Assign it on every path of _init(), %sor pass it to new(%s = ...) or instantiate(%s = ...), so that the compiler checks it.", name, scene, name, name));
			}
		}
		return true;
	}

	PETRICHOR_NOINLINE bool fail_range(const bytecode::Function &p_fn, int p_line, bytecode::IntRange p_range, int64_t p_value) {
		return fail(p_fn, p_line, vformat("%d is out of range for the engine's %s.", p_value, bytecode::int_range_name(p_range)));
	}

	PETRICHOR_NOINLINE bool fail_assert(const bytecode::Function &p_fn, int p_line, const uint8_t *p_frame, uint32_t p_slot) {
		// As GDScript words it (modules/gdscript/gdscript_vm.cpp:3876-3902; ed1daf0).
		if (p_slot == NO_SLOT || reinterpret_cast<const String *>(p_frame + p_slot)->is_empty()) {
			return fail_cstr(p_fn, p_line, "Assertion failed.");
		}
		return fail(p_fn, p_line, "Assertion failed: " + *reinterpret_cast<const String *>(p_frame + p_slot));
	}

	PETRICHOR_NOINLINE bool fail_unwrap(const bytecode::Function &p_fn, int p_line, const uint8_t *p_frame, uint32_t p_slot) {
		return p_slot == NO_SLOT ? fail_cstr(p_fn, p_line, "unwrap() found None.") : fail(p_fn, p_line, *reinterpret_cast<const String *>(p_frame + p_slot));
	}

	// unwrap() or expect(message) of Err(e), which it shows, as Rust's does.
	PETRICHOR_NOINLINE bool fail_unwrap_err(const bytecode::Function &p_fn, int p_line, const uint8_t *p_frame, const TypeImage &p_type, const uint8_t *p_value, uint32_t p_message) {
		const String found = value_text(p_type, p_value, Reader::Diagnostic);
		return fail(p_fn, p_line, p_message == NO_SLOT ? vformat("unwrap() found %s.", found) : vformat("%s: %s", *reinterpret_cast<const String *>(p_frame + p_message), found));
	}

	PETRICHOR_NOINLINE void step_debugger(int p_line) {
		debugger::line(image.source, p_line);
	}

	// The object an instruction works on: self, or a live object in a slot (spec §3.3).
	Variant *resolve_object(uint8_t *p_frame, uint32_t p_offset, const std::atomic<bool> &p_freed, ObjectView &r_view, const bytecode::Function &p_fn, int p_line) {
		if (p_offset == NO_SLOT) {
			if (p_freed.load(std::memory_order_relaxed)) {
				fail_self_freed(p_fn, p_line);
				return nullptr;
			}
			if (object_pointer(self())) {
				return &self();
			}
			// A RefCounted in PREDELETE, whose count is 0 and so its Variant's
			// object null (core/variant/variant.cpp:1094-1113; ed1daf0), still
			// calls its own methods and properties (spec §6.6), through a view
			// of itself, as op_call_native() takes its pointer.
			alignas(8) uint8_t slot[16] = {};
			std::memcpy(slot, &context.storage->owner_id, 8);
			std::memcpy(slot + 8, &context.owner->_owner, sizeof(context.owner->_owner));
			new (&r_view) ObjectView(slot);
			return &r_view.get();
		}
		if (!is_live_object(p_frame + p_offset)) {
			if (is_none_object(p_frame + p_offset)) {
				fail_cstr(p_fn, p_line, "The value is None.");
			} else {
				fail_freed(p_fn, p_line, "The object was freed.", *reinterpret_cast<const uint64_t *>(p_frame + p_offset));
			}
			return nullptr;
		}
		new (&r_view) ObjectView(p_frame + p_offset);
		return &r_view.get();
	}

	// Where a place operand outside the frame is (opcodes.h), after the checks
	// of LOAD_MEMBER_*, LOAD_STATIC or GET_MEMBER_OF; null after a program
	// error. The verifier keeps @late static variables out, whose read
	// LOAD_STATIC checks.
	PETRICHOR_NOINLINE uint8_t *outside_frame(uint32_t p_place, uint8_t *p_frame, const bytecode::Function &p_fn, int p_line) {
		const uint32_t offset = bytecode::place_offset(p_place);
		if (bytecode::place_space(p_place) == bytecode::Space::Self) {
			if (context.storage->freed.load(std::memory_order_relaxed)) {
				fail_self_freed(p_fn, p_line);
				return nullptr;
			}
			return context.storage->members + offset;
		}
		if (bytecode::place_space(p_place) == bytecode::Space::Other) {
			const bytecode::OtherMember &other = p_fn.other_members[offset];
			InstanceStorage *storage = nullptr;
			uint32_t member = 0;
			uint8_t *slot = member_slot(other.property, other.object, p_frame, true, p_fn, p_line, storage, member, true);
			if (!slot && member == PLACEHOLDER_EXPORT) {
				return lent_slot(p_place, other.field);
			}
			return slot ? slot + other.field : nullptr;
		}
		Statics &statics = *image.statics;
		if (statics.state.load(std::memory_order_acquire) != Statics::State::Initialized) {
			const std::vector<bytecode::Member> &variables = image.module.statics;
			uint32_t variable = 0;
			while (variable + 1 < variables.size() && !(offset >= variables[variable].offset && offset < variables[variable].offset + image.types[variables[variable].type].size)) {
				variable++;
			}
			String error;
			if (!static_ready(image, variable, error)) {
				fail(p_fn, p_line, error);
				return nullptr;
			}
		}
		return statics.at(offset);
	}

	// A static variable of this class, or of the class at `p_class` by the
	// name and type of the property `p_variable`, linked by name in its
	// current image (spec §4.8), which a read of an
	// @late one finds assigned (§6.3); null with the reason after a program
	// error.
	uint8_t *static_variable(uint32_t p_class, uint32_t p_variable, bool p_writes, ClassHandle &r_owner, String &r_error) {
		const ClassImage *owner = &image;
		uint32_t index = p_variable;
		if (p_class != NO_SLOT) {
			r_owner = image.link_class(p_class);
			if (!r_owner) {
				r_error = refused_load().is_empty() ? vformat("%s cannot be loaded.", class_path_label(image.class_scripts[p_class])) : refused_load();
				return nullptr;
			}
			owner = r_owner.get();
			const StringName &name = image.properties[p_variable];
			const uint32_t type_id = image.types[image.module.properties[p_variable].type].type_id;
			const auto fits = [&](uint32_t p_index) { return p_index < owner->static_names.size() && same_name(owner->static_names[p_index], name) && owner->types[owner->module.statics[p_index].type].type_id == type_id; };
			std::atomic<uint64_t> &linked = image.member_links[p_variable];
			index = linked_index(linked);
			if (!fits(index)) {
				const int found = owner->find_static(name);
				if (found < 0 || !fits(uint32_t(found))) {
					r_error = vformat("A static variable of %s is not the one this script was compiled against. Build the project again.", class_label(*owner));
					return nullptr;
				}
				index = uint32_t(found);
				relink(linked, index);
			}
		}
		Statics &statics = *owner->statics;
		if (statics.state.load(std::memory_order_acquire) != Statics::State::Initialized && !static_ready(*owner, index, r_error)) {
			return nullptr;
		}
		const bytecode::Member &variable = owner->module.statics[index];
		if (variable.is_late && !p_writes && !owner->static_assigned(index)) {
			r_error = vformat("\"%s\" has not been assigned.", class_label(*owner) + "." + to_godot(variable.name));
			return nullptr;
		}
		if (variable.is_late && p_writes) {
			owner->static_assigned(index) = 1;
		}
		return statics.at(variable.offset);
	}

	PETRICHOR_INLINE bool invoke_slots(const ClassImage &p_lookup, int p_function, const InstanceContext &p_context, const uint32_t *p_call, uint8_t *p_frame, const bytecode::Slot &p_result, const bytecode::Function &p_caller, int p_line, const uint8_t *p_captures = nullptr, CallBoundary p_boundary = CallBoundary::ScriptChain, bool p_typed = true, const uint8_t *p_bound_self = nullptr) {
		vm::SlotArgs args{ *this, p_call, p_frame, image.types[p_result.type], p_caller, p_line, p_typed };
		vm::CallRequest request{ p_lookup, p_function, p_context, p_boundary, p_captures, p_bound_self, &args, nullptr };
		return vm::invoke(request);
	}

	PETRICHOR_NOINLINE bool op_load_static(const uint32_t *p_op, uint8_t *p_frame, const bytecode::Function &p_fn, int p_line) {
		ClassHandle owner;
		String error;
		const uint8_t *variable = static_variable(p_op[3], p_op[4], false, owner, error);
		if (!variable) {
			return fail(p_fn, p_line, error);
		}
		copy_value(image.types[p_op[1]], p_frame + p_op[2], variable);
		return true;
	}

	PETRICHOR_NOINLINE bool op_store_static(const uint32_t *p_op, uint8_t *p_frame, const bytecode::Function &p_fn, int p_line) {
		ClassHandle owner;
		String error;
		uint8_t *variable = static_variable(p_op[2], p_op[3], true, owner, error);
		if (!variable) {
			return fail(p_fn, p_line, error);
		}
		copy_value(image.types[p_op[1]], variable, p_frame + p_op[4]);
		return true;
	}

	PETRICHOR_NOINLINE void op_init_static(const uint32_t *p_op, uint8_t *p_frame) {
		Statics &statics = *image.statics;
		const bytecode::Member &variable = image.module.statics[p_op[2]];
		copy_value(image.types[p_op[1]], statics.at(variable.offset), p_frame + p_op[3]);
		if (!variable.has_initial) {
			statics.next = p_op[2] + 1;
		}
	}

	// A static variable that the class inherits, used through its name, loads
	// it as its own does (spec §4.8), with the check of a load that would
	// close a cycle (§7.6), and in the editor runs its static initialization
	// on its first use (§12.6).
	PETRICHOR_NOINLINE bool op_use_class(const uint32_t *p_op, const bytecode::Function &p_fn, int p_line) {
		const ClassHandle used = image.link_class(p_op[1]);
		if (!used) {
			return fail(p_fn, p_line, refused_load().is_empty() ? vformat("%s cannot be loaded.", class_path_label(image.class_scripts[p_op[1]])) : refused_load());
		}
		vm::use_class(*used);
		return true;
	}

	// Of the type the compiler found, unless the file changed since.
	PETRICHOR_NOINLINE bool op_load_resource(const uint32_t *p_op, uint8_t *p_frame, const bytecode::Function &p_fn, int p_line) {
		const String &path = *reinterpret_cast<const String *>(image.native_values[p_op[3]]);
		Variant resource;
		{
			std::lock_guard<std::mutex> lock(image.loading);
			if (const Variant *kept = image.loaded.getptr(p_op[3])) {
				resource = *kept;
			}
		}
		// Loaded outside the lock, as it may run code that loads more.
		String refused;
		if (resource.get_type() == Variant::NIL) {
			resource = load_resource(path);
			refused = refused_load();
			std::lock_guard<std::mutex> lock(image.loading);
			image.loaded[p_op[3]] = resource;
		}
		// A global name of a class of another language loads as a preload does
		// (spec §11.1), so the message names the file alone.
		return from_variant(image.types[p_op[1]], resource, p_frame + p_op[2], true) || fail(p_fn, p_line, refused.is_empty() ? vformat("Loading %s: %s.", path, entry_mismatch(image.types[p_op[1]], resource)) : refused);
	}

	PETRICHOR_NOINLINE static void op_add_string(const uint32_t *p_op, uint8_t *p_frame) {
		*reinterpret_cast<String *>(p_frame + p_op[1]) = *reinterpret_cast<const String *>(p_frame + p_op[2]) + *reinterpret_cast<const String *>(p_frame + p_op[3]);
	}

	PETRICHOR_NOINLINE bool op_format(const uint32_t *p_op, uint8_t *p_frame, const bytecode::Function &p_fn, int p_line) {
		// The engine's general evaluation, which reports the error that
		// its direct one drops (core/variant/variant_op.h:720-837; ed1daf0).
		Variant result;
		bool valid = false;
		Variant::evaluate(Variant::OP_MODULE, *reinterpret_cast<const String *>(p_frame + p_op[2]), variant_at(p_frame + p_op[3]), result, valid);
		if (!valid) {
			return fail(p_fn, p_line, vformat("String formatting error: %s.", result));
		}
		*reinterpret_cast<String *>(p_frame + p_op[1]) = result;
		return within_depth(p_fn, p_line);
	}

	PETRICHOR_NOINLINE bool op_get_property(const uint32_t *p_op, uint8_t *p_frame, const std::atomic<bool> &p_freed, const bytecode::Function &p_fn, int p_line) {
		const uint32_t index = p_op[1];
		ObjectView view(nullptr);
		Variant *object = resolve_object(p_frame, p_op[3], p_freed, view, p_fn, p_line);
		if (!object) {
			return false;
		}
		bool valid = false;
		const Variant value = object->get_named(image.properties[index], valid);
		if (!valid) {
			return fail(p_fn, p_line, vformat("Cannot read the property %s.", image.properties[index]));
		}
		if (!from_variant(image.types[image.module.properties[index].type], value, p_frame + p_op[2], false)) {
			return fail(p_fn, p_line, vformat("The property %s holds an unexpected %s.", image.properties[index], Variant::get_type_name(value.get_type())));
		}
		return within_depth(p_fn, p_line);
	}

	PETRICHOR_NOINLINE bool op_has_member(const uint32_t *p_op, uint8_t *p_frame, const std::atomic<bool> &p_freed, const bytecode::Function &p_fn, int p_line) {
		ObjectView view(nullptr);
		Variant *object = resolve_object(p_frame, p_op[2], p_freed, view, p_fn, p_line);
		if (!object) {
			return false;
		}
		// As the engine's `in` (core/variant/variant_op.h:1217-1250; ed1daf0).
		bool valid = false;
		object->get_named(StringName(*reinterpret_cast<const String *>(p_frame + p_op[3])), valid);
		*reinterpret_cast<uint64_t *>(p_frame + p_op[1]) = valid ? 1 : 0;
		return true;
	}

	PETRICHOR_NOINLINE bool op_set_property(const uint32_t *p_op, uint8_t *p_frame, const std::atomic<bool> &p_freed, const bytecode::Function &p_fn, int p_line) {
		const uint32_t index = p_op[1];
		ObjectView view(nullptr);
		Variant *object = resolve_object(p_frame, p_op[2], p_freed, view, p_fn, p_line);
		if (!object) {
			return false;
		}
		bool valid = false;
		object->set_named(image.properties[index], to_variant(image.types[image.module.properties[index].type], p_frame + p_op[3]), valid);
		if (!valid) {
			return fail(p_fn, p_line, vformat("Cannot write the property %s.", image.properties[index]));
		}
		return within_depth(p_fn, p_line);
	}

	// The slot of the member that the property `p_property` names, of the
	// object in the slot `p_object`, linked by name (spec §10.5) in the image
	// its members are laid out by, and assigned when `p_reads` (§6.2, §6.3);
	// null after a program error. GET_MEMBER_OF, SET_MEMBER_OF and a place of
	// another object's member find it so.
	// The members are borrowed, without a reference: the instance holds them
	// until the object is freed or loses its script, which only code does,
	// another thread's being a race the user answers for (spec §12.3). So a
	// place, which no instruction that runs code uses, needs no more, and
	// copy_member() holds them while what it writes over may run code.
	// A receiver without an instance of this language, which in the editor
	// may be a placeholder (spec §12.6).
	PETRICHOR_NOINLINE bool fail_receiver(GDExtensionObjectPtr p_object, const String &p_used, const bytecode::Function &p_fn, int p_line) {
		String why;
		bool exported = false;
		if (placeholder_of(p_object, StringName(), why, exported)) {
			return fail(p_fn, p_line, vformat("%s cannot be used: %s.", p_used, why));
		}
		return fail_cstr(p_fn, p_line, "The receiver is not a Petrichor instance.");
	}

	// With `p_exports`, an @export member of a placeholder sets `r_member` to
	// PLACEHOLDER_EXPORT, without an error, and gives no slot: placeholder_member()
	// reads or writes it.
	PETRICHOR_NOINLINE uint8_t *member_slot(uint32_t p_property, uint32_t p_object, uint8_t *p_frame, bool p_reads, const bytecode::Function &p_fn, int p_line, InstanceStorage *&r_storage, uint32_t &r_member, bool p_exports = false) {
		ObjectView view(nullptr);
		Variant *receiver = resolve_object(p_frame, p_object, NO_INSTANCE_FREED, view, p_fn, p_line); // A slot, not self.
		if (!receiver) {
			return nullptr;
		}
		r_storage = instance_storage(object_pointer(*receiver));
		if (!r_storage) {
			String script;
			bool exported = false;
			if (p_exports && placeholder_of(object_pointer(*receiver), image.properties[p_property], script, exported) && exported) {
				r_member = PLACEHOLDER_EXPORT;
				return nullptr;
			}
			fail_receiver(object_pointer(*receiver), "\"" + String(image.properties[p_property]) + "\"", p_fn, p_line);
			return nullptr;
		}
		const ClassImage &owner = r_storage->layout();
		const StringName &name = image.properties[p_property];
		const uint32_t type_id = image.types[image.module.properties[p_property].type].type_id;
		const auto fits = [&](uint32_t p_member) { return owner.types[owner.module.members[p_member].type].type_id == type_id; };
		std::atomic<uint64_t> &link = image.member_links[p_property];
		r_member = linked_index(link);
		if (r_member >= owner.member_names.size() || !same_name(owner.member_names[r_member], name) || !fits(r_member)) {
			// Within a run every script is compiled against the others (spec §12.4).
			const int found = owner.find_member(name);
			if (found < 0 || !fits(uint32_t(found))) {
				fail(p_fn, p_line, vformat("\"%s\" is not the member this script was compiled against. Build the project again.", name));
				return nullptr;
			}
			r_member = uint32_t(found);
			relink(link, r_member);
		}
		const bytecode::Member &member = owner.module.members[r_member];
		if (p_reads && member.tracks_assignment() && !owner.assigned(r_storage->members, r_member)) {
			fail_unassigned(p_fn, p_line, owner, r_member);
			return nullptr;
		}
		return r_storage->members + member.offset;
	}

	// Copies a member of another object, or into it. A value that holds an
	// object may be the last reference to what it overwrites, whose
	// destructor may free the receiver, so the members are held: the caller
	// keeps what this returns while it uses them.
	[[nodiscard]] static std::shared_ptr<InstanceStorage> copy_member(const TypeImage &p_type, InstanceStorage *p_storage, uint8_t *p_dst, const uint8_t *p_src) {
		if (is_scalar(p_type.storage)) {
			std::memcpy(p_dst, p_src, 8);
			return nullptr;
		}
		std::shared_ptr<InstanceStorage> kept = p_type.holds_references ? p_storage->shared_from_this() : nullptr;
		copy_value(p_type, p_dst, p_src);
		return kept;
	}

	// What the inspector holds for an @export member of a placeholder, read
	// through the engine and checked as declared, or written there (spec §12.6).
	PETRICHOR_NOINLINE bool placeholder_member(uint32_t p_property, uint32_t p_object, uint8_t *p_frame, uint8_t *p_value, bool p_reads, const bytecode::Function &p_fn, int p_line) {
		ObjectView view(nullptr);
		Variant *receiver = resolve_object(p_frame, p_object, NO_INSTANCE_FREED, view, p_fn, p_line);
		if (!receiver) {
			return false;
		}
		Object *object = *receiver;
		const StringName &name = image.properties[p_property];
		const TypeImage &type = image.types[image.module.properties[p_property].type];
		if (!p_reads) {
			object->set(name, to_variant(type, p_value));
			return true;
		}
		String mismatch;
		if (entry_check(type, object->get(name), p_value, mismatch)) {
			return true;
		}
		return !mismatch.is_empty() && fail(p_fn, p_line, vformat("\"%s\" of the placeholder in the editor: %s.", name, mismatch));
	}

	// Where a place of another object's member that names a placeholder's
	// @export member is: in the member borrowed for the instruction running
	// again (on_placeholder()); otherwise nowhere yet, and the place is noted.
	PETRICHOR_NOINLINE uint8_t *lent_slot(uint32_t p_place, uint32_t p_field) {
		if (lent && lent->place == p_place) {
			return lent->value.data + p_field;
		}
		placeholder_place = p_place;
		return nullptr;
	}

	// After an instruction found no place for `p_place`: when the place named
	// a placeholder's @export member, runs the instruction again (`p_again`)
	// on the member borrowed, read as GET_MEMBER_OF reads it and, when the
	// instruction changes it, written back as SET_MEMBER_OF writes it (spec
	// §12.6). Otherwise finding the place reported its error.
	template <typename Again>
	PETRICHOR_NOINLINE bool on_placeholder(uint32_t p_place, uint8_t *p_frame, bool p_changes, const bytecode::Function &p_fn, int p_line, const Again &p_again) {
		if (std::exchange(placeholder_place, NO_SLOT) != p_place) {
			return false;
		}
		const bytecode::OtherMember &other = p_fn.other_members[bytecode::place_offset(p_place)];
		Borrowed mine(image.types[image.module.properties[other.property].type], p_place);
		if (!placeholder_member(other.property, other.object, p_frame, mine.value.data, true, p_fn, p_line)) {
			return false;
		}
		Borrowed *outer = std::exchange(lent, &mine);
		const bool ran = p_again();
		lent = outer;
		return ran && (!p_changes || placeholder_member(other.property, other.object, p_frame, mine.value.data, false, p_fn, p_line));
	}

	// GET_FIELD or SET_FIELD whose place found no slot.
	PETRICHOR_NOINLINE bool op_field_on_placeholder(const uint32_t *p_op, uint8_t *p_frame, const bytecode::Function &p_fn, int p_line) {
		const bool sets = Op(p_op[0]) == Op::SET_FIELD;
		const uint32_t place = sets ? p_op[2] : p_op[3];
		return on_placeholder(place, p_frame, sets, p_fn, p_line, [&] {
			uint8_t *base = outside_frame(place, p_frame, p_fn, p_line);
			if (base && sets) {
				image.setters[p_op[1]](base, p_frame + p_op[3]);
			} else if (base) {
				image.getters[p_op[1]](base, p_frame + p_op[2]);
			}
			return base != nullptr;
		});
	}

	PETRICHOR_NOINLINE bool op_get_member_of(const uint32_t *p_op, uint8_t *p_frame, const bytecode::Function &p_fn, int p_line) {
		InstanceStorage *storage = nullptr;
		uint32_t member = 0;
		const uint8_t *slot = member_slot(p_op[1], p_op[3], p_frame, true, p_fn, p_line, storage, member, true);
		if (!slot) {
			return member == PLACEHOLDER_EXPORT && placeholder_member(p_op[1], p_op[3], p_frame, p_frame + p_op[2], true, p_fn, p_line);
		}
		const std::shared_ptr<InstanceStorage> kept = copy_member(image.types[image.module.properties[p_op[1]].type], storage, p_frame + p_op[2], slot);
		return true;
	}

	PETRICHOR_NOINLINE bool op_set_member_of(const uint32_t *p_op, uint8_t *p_frame, const bytecode::Function &p_fn, int p_line) {
		InstanceStorage *storage = nullptr;
		uint32_t member = 0;
		uint8_t *slot = member_slot(p_op[1], p_op[2], p_frame, false, p_fn, p_line, storage, member, true);
		if (!slot) {
			return member == PLACEHOLDER_EXPORT && placeholder_member(p_op[1], p_op[2], p_frame, p_frame + p_op[3], false, p_fn, p_line);
		}
		const std::shared_ptr<InstanceStorage> kept = copy_member(image.types[image.module.properties[p_op[1]].type], storage, slot, p_frame + p_op[3]);
		const ClassImage &owner = storage->layout();
		if (owner.module.members[member].tracks_assignment()) {
			owner.assigned(storage->members, member) = 1;
		}
		return true;
	}

	PETRICHOR_NOINLINE bool op_get_script(const uint32_t *p_op, uint8_t *p_frame, const bytecode::Function &p_fn, int p_line) {
		Variant script;
		if (!image.link_class(p_op[1], true, &script)) {
			script = class_script(image.class_scripts[p_op[1]]);
		}
		if (script.get_type() != Variant::OBJECT || !script.booleanize()) {
			return fail(p_fn, p_line, refused_load().is_empty() ? vformat("Cannot load the script of %s.", class_path_label(image.class_scripts[p_op[1]])) : refused_load());
		}
		set_object(p_frame + p_op[2], script);
		return true;
	}

	PETRICHOR_NOINLINE bool op_get_owner(const uint32_t *p_op, uint8_t *p_frame, const std::atomic<bool> &p_freed, const bytecode::Function &p_fn, int p_line) {
		// Checked at every read, since code and the engine change the owner (spec §7.3).
		if (p_freed.load(std::memory_order_relaxed)) {
			return fail_self_freed(p_fn, p_line);
		}
		const Node *node = Object::cast_to<Node>(context.owner);
		Node *found = node ? node->get_owner() : nullptr;
		const uint32_t index = p_op[1];
		if (!found || !image.fits_class(found, index)) {
			return fail(p_fn, p_line, vformat("owner: %s (@owner).", entry_mismatch(ValueType::Object, Variant(found), class_check(image, index))));
		}
		set_object(p_frame + p_op[2], Variant(found));
		return true;
	}

	// Whether self can be a value. A RefCounted has a count of 0 in
	// NOTIFICATION_PREDELETE, so that a Variant of it is null
	// (core/object/ref_counted.cpp:36-45, core/variant/variant.cpp:1102-1108; ed1daf0).
	bool self_as_value(const std::atomic<bool> &p_freed, const bytecode::Function &p_fn, int p_line) {
		if (p_freed.load(std::memory_order_relaxed)) {
			return fail_self_freed(p_fn, p_line);
		}
		return object_pointer(self()) || fail_cstr(p_fn, p_line, "self cannot be used as a value while the object is being deleted: nothing may keep it.");
	}

	PETRICHOR_NOINLINE bool op_get_self(const uint32_t *p_op, uint8_t *p_frame, const std::atomic<bool> &p_freed, const bytecode::Function &p_fn, int p_line) {
		if (!self_as_value(p_freed, p_fn, p_line)) {
			return false;
		}
		set_object(p_frame + p_op[1], self());
		return true;
	}

	PETRICHOR_NOINLINE bool op_get_singleton(const uint32_t *p_op, uint8_t *p_frame, const bytecode::Function &p_fn, int p_line) {
		const Variant link = image.global_object(p_op[1], false);
		if (type_of(link) != Variant::OBJECT) {
			return fail(p_fn, p_line, vformat("The engine has no singleton %s.", image.classes[p_op[1]]));
		}
		copy_value(ValueType::Object, p_frame + p_op[2], data_of(link));
		return true;
	}

	PETRICHOR_NOINLINE bool op_get_autoload(const uint32_t *p_op, uint8_t *p_frame, const bytecode::Function &p_fn, int p_line) {
		// The node registered for the name, also once it is renamed or replaced (spec §7.3).
		const Variant link = image.global_object(p_op[1], true);
		if (type_of(link) != Variant::OBJECT) {
			return fail(p_fn, p_line, vformat("The autoload %s is not in the scene tree.", image.values[p_op[1]]));
		}
		copy_value(ValueType::Object, p_frame + p_op[2], data_of(link));
		return true;
	}

	PETRICHOR_NOINLINE bool op_method_value(const uint32_t *p_op, uint8_t *p_frame, const std::atomic<bool> &p_freed, const bytecode::Function &p_fn, int p_line) {
		ObjectView view(nullptr);
		Variant *object = resolve_object(p_frame, p_op[3], p_freed, view, p_fn, p_line);
		if (!object) {
			return false;
		}
		const StringName name = image.values[p_op[1]];
		Object *owner = static_cast<Object *>(*object);
		*reinterpret_cast<Callable *>(p_frame + p_op[2]) = Op(p_op[0]) == Op::METHOD_VALUE ? Callable(memnew(MethodCallable(owner, name))) : Callable(owner, name);
		return true;
	}

	PETRICHOR_NOINLINE bool op_struct_method_value(const uint32_t *p_op, uint8_t *p_frame, const bytecode::Function &p_fn, int p_line) {
		const uint32_t target = p_op[1];
		const ClassHandle owner = image.link_class(uint32_t(image.module.method_calls[target].static_class));
		const int index = owner ? linked_function(*owner, target) : -1;
		// Its struct is copied in the layout this script was compiled against.
		if (index < 0) {
			return fail(p_fn, p_line, vformat("%s() is not the method this script was compiled against. Build the project again.", image.method_names[target]));
		}
		*reinterpret_cast<Callable *>(p_frame + p_op[2]) = Callable(memnew(StructMethodCallable(owner, index, p_frame + p_op[3])));
		return true;
	}

	PETRICHOR_NOINLINE void op_static_value(const uint32_t *p_op, uint8_t *p_frame) {
		const String &script = image.class_scripts[p_op[1]];
		const bool of_engine = script.is_empty();
		*reinterpret_cast<Callable *>(p_frame + p_op[2]) = Callable(memnew(StaticCallable(of_engine ? String(image.classes[p_op[1]]) : script, image.values[p_op[3]], of_engine)));
	}

	PETRICHOR_NOINLINE bool op_make_lambda(const uint32_t *p_op, uint8_t *p_frame, const std::atomic<bool> &p_freed, const bytecode::Function &p_fn, int p_line) {
		const uint32_t lambda = p_op[1];
		const bool on_self = !image.module.functions[lambda].is_static;
		if (on_self && !self_as_value(p_freed, p_fn, p_line)) {
			return false;
		}
		*reinterpret_cast<Callable *>(p_frame + p_op[2]) = Callable(memnew(LambdaCallable(image.self_handle(), lambda, on_self ? context : InstanceContext(), p_frame, p_op + 5)));
		return true;
	}

	PETRICHOR_NOINLINE bool op_get_signal(const uint32_t *p_op, uint8_t *p_frame, const std::atomic<bool> &p_freed, const bytecode::Function &p_fn, int p_line) {
		ObjectView view(nullptr);
		Variant *object = resolve_object(p_frame, p_op[3], p_freed, view, p_fn, p_line);
		if (!object) {
			return false;
		}
		// The engine's Signal(object, name), which takes the object's pointer
		// (core/variant/variant_construct.h:375-377), not the wrapper godot-cpp
		// finds under a lock of the object's.
		static const GDExtensionPtrConstructor construct = gdextension_interface::variant_get_ptr_constructor(GDEXTENSION_VARIANT_TYPE_SIGNAL, 2);
		const GDExtensionObjectPtr pointer = object_pointer(*object);
		const void *args[] = { &pointer, image.native_values[p_op[1]] };
		uint8_t *dst = p_frame + p_op[2];
		destroy_value(ValueType::Signal, dst);
		construct(dst, args);
		return true;
	}

	// Whether the object slot holds a live object of the class at `p_class`.
	bool live_of_class(const uint8_t *p_slot, uint32_t p_class) const {
		return is_live_object(p_slot) && image.fits_class(object_pointer(ObjectView(p_slot).get()), p_class);
	}

	PETRICHOR_NOINLINE bool op_check_object(const uint32_t *p_op, uint8_t *p_frame, const bytecode::Function &p_fn, int p_line, bool p_live) {
		const uint8_t *slot = p_frame + p_op[2];
		const bool live = is_live_object(slot);
		if (is_none_object(slot) || (live ? !image.fits_class(object_pointer(ObjectView(slot).get()), p_op[1]) : p_live)) {
			const String mismatch = entry_mismatch(ValueType::Object, ObjectView(slot).get(), class_check(image, p_op[1]));
			return fail(p_fn, p_line, mismatch.substr(0, 1).to_upper() + mismatch.substr(1) + ".");
		}
		return true;
	}

	PETRICHOR_NOINLINE void op_cast_object(const uint32_t *p_op, uint8_t *p_frame) {
		// A freed object is None for every type (spec §5.3).
		const uint8_t *src = p_frame + p_op[3];
		if (live_of_class(src, p_op[1])) {
			copy_value(ValueType::Object, p_frame + p_op[2], src);
		} else {
			destroy_value(ValueType::Object, p_frame + p_op[2]);
		}
	}

	PETRICHOR_NOINLINE void op_is_instance(const uint32_t *p_op, uint8_t *p_frame) {
		// A freed object is no class's instance (spec §3.3).
		*reinterpret_cast<uint64_t *>(p_frame + p_op[2]) = live_of_class(p_frame + p_op[3], p_op[1]) ? 1 : 0;
	}

	PETRICHOR_NOINLINE void op_is_script(const uint32_t *p_op, uint8_t *p_frame) {
		const uint8_t *src = p_frame + p_op[2];
		const Object *object = is_live_object(src) ? ObjectView(src).get().get_validated_object() : nullptr;
		*reinterpret_cast<uint64_t *>(p_frame + p_op[1]) = object && extends_script(object->get_script(), ObjectView(p_frame + p_op[3]).get()) ? 1 : 0;
	}

	PETRICHOR_NOINLINE bool op_new_container(const uint32_t *p_op, uint8_t *p_frame, const bytecode::Function &p_fn, int p_line) {
		const TypeImage &type = image.types[p_op[1]];
		String error;
		const bool made = type.storage == ValueType::Dictionary ? typed_dictionary(type.check, *reinterpret_cast<Dictionary *>(p_frame + p_op[2]), error) : typed_array(type.check.element, type.check.class_name, type.check.script, *reinterpret_cast<Array *>(p_frame + p_op[2]), error);
		return made || fail(p_fn, p_line, error);
	}

	// A container's literal, as GDScript makes one once its elements are
	// evaluated (modules/gdscript/gdscript_vm.cpp:1792-1831, 1845-1895;
	// ed1daf0): typed, sized once, each element set and checked, then put in
	// dst, which may be one of them.
	PETRICHOR_NOINLINE bool op_make_container(const uint32_t *p_op, uint8_t *p_frame, const bytecode::Function &p_fn, int p_line) {
		const TypeImage &type = image.types[p_op[1]];
		const uint32_t argc = p_op[4];
		const auto value = [&](uint32_t p_arg) { return to_variant(image.types[p_op[5 + 2 * p_arg]], p_frame + p_op[6 + 2 * p_arg]); };
		alignas(Dictionary) uint8_t made[sizeof(Dictionary)] = {}; // Dead, as an Array is too.
		String error;
		if (type.storage == ValueType::Dictionary) {
			Dictionary &dictionary = *reinterpret_cast<Dictionary *>(made);
			if (!typed_dictionary(type.check, dictionary, error)) {
				destroy_value(ValueType::Dictionary, made);
				return fail(p_fn, p_line, error);
			}
			const bool copies = keys_hold_containers(dictionary);
			for (uint32_t i = 0; i < argc; i += 2) {
				Variant key = value(i);
				// A new key goes in as a key (spec §3.8).
				if (copies && !dictionary.has(key)) {
					key = frozen_copy(key);
				}
				dictionary.set(key, value(i + 1));
			}
		} else {
			Array &array = *reinterpret_cast<Array *>(made);
			if (!typed_array(type.check.element, type.check.class_name, type.check.script, array, error)) {
				destroy_value(ValueType::Array, made);
				return fail(p_fn, p_line, error);
			}
			if (argc) {
				array.resize(argc);
			}
			// The typed Array's elements are Variants of the scalar's type, as
			// SET_INDEX writes them (core/variant/array.cpp:306-318).
			const bool scalars = type.kind == bytecode::TypeKind::Array && is_scalar(type.item->storage) && fast_paths.scalar_arrays;
			for (uint32_t i = 0; i < argc; i++) {
				if (scalars && image.types[p_op[5 + 2 * i]].storage == type.item->storage) {
					std::memcpy(static_cast<uint8_t *>(gdextension_interface::array_operator_index(made, i)) + 8, p_frame + p_op[6 + 2 * i], 8);
				} else {
					array.set(i, value(i));
				}
			}
		}
		if (!within_depth(p_fn, p_line)) {
			destroy_value(type.storage, made);
			return false;
		}
		alignas(Dictionary) uint8_t old[sizeof(Dictionary)];
		std::memcpy(old, p_frame + p_op[2], sizeof(old));
		std::memcpy(p_frame + p_op[2], made, sizeof(made));
		destroy_value(type.storage, old);
		return true;
	}

	// As the engine takes the state back (core/variant/variant_setget.cpp:1389-1394, 1623-1628; ed1daf0).
	PETRICHOR_NOINLINE bool op_iter_state(const uint32_t *p_op, uint8_t *p_frame, const bytecode::Function &p_fn, int p_line) {
		const Array &iter = *reinterpret_cast<const Array *>(p_frame + p_op[3]);
		if (iter.size() != 1) {
			return fail(p_fn, p_line, vformat("%s() left %d elements in the Array it got, which must hold the iteration state as its one element.", p_op[1] == 0 ? "_iter_init" : "_iter_next", iter.size()));
		}
		variant_at(p_frame + p_op[2]) = iter[0];
		return true;
	}

	// As GDScript's ord() checks it (modules/gdscript/gdscript_utility_functions.cpp:128-134; ed1daf0).
	PETRICHOR_NOINLINE bool op_ord(const uint32_t *p_op, uint8_t *p_frame, const bytecode::Function &p_fn, int p_line) {
		const String &text = *reinterpret_cast<const String *>(p_frame + p_op[2]);
		if (text.length() != 1) {
			return fail(p_fn, p_line, vformat("ord() takes one character, found a String of length %d.", text.length()));
		}
		*reinterpret_cast<int64_t *>(p_frame + p_op[1]) = text.unicode_at(0);
		return true;
	}

	// The frames of this language innermost first, as GDScript's print_stack()
	// and get_stack() give its own (modules/gdscript/gdscript_utility_functions.cpp:364-387; ed1daf0).
	PETRICHOR_NOINLINE void op_stack(const uint32_t *p_op, uint8_t *p_frame) {
		const bool printed = Op(p_op[0]) == Op::PRINT_STACK;
		Array frames;
		if (!printed) {
			const TypeImage &type = image.types[p_op[1]];
			String unscripted; // Array[Dictionary]
			typed_array(type.check.element, type.check.class_name, type.check.script, frames, unscripted);
		}
		for (size_t level = 0; level < stack.size(); level++) {
			const StackFrame &frame = stack[stack.size() - 1 - level];
			const String source = frame.image->source;
			const String function = to_godot(frame.function->name);
			if (printed) {
				UtilityFunctions::print(vformat("Frame %d - %s:%d in function '%s'", int64_t(level), source, frame.line, function));
				continue;
			}
			Dictionary info;
			info["source"] = source;
			info["function"] = function;
			info["line"] = frame.line;
			frames.push_back(info);
		}
		if (!printed) {
			*reinterpret_cast<Array *>(p_frame + p_op[2]) = frames;
		}
	}

	// The place an operand names (opcodes.h), of the type: outside the frame,
	// held when `p_runs_code`, as user code that the instruction runs may
	// replace it there; null after a program error.
	uint8_t *place(uint32_t p_place, uint8_t *p_frame, ValueType p_type, bool p_runs_code, std::optional<Held> &r_held, const bytecode::Function &p_fn, int p_line) {
		uint8_t *at = nullptr;
		switch (bytecode::place_space(p_place)) {
			case bytecode::Space::Frame:
				return p_frame + p_place;
			case bytecode::Space::Self:
				at = context.storage->freed.load(std::memory_order_relaxed) ? nullptr : context.storage->members + bytecode::place_offset(p_place);
				break;
			default:
				break;
		}
		at = at ? at : outside_frame(p_place, p_frame, p_fn, p_line);
		return at && p_runs_code ? r_held.emplace(p_type, at).get() : at;
	}

	PETRICHOR_NOINLINE bool op_get_index(const uint32_t *p_op, uint8_t *p_frame, const bytecode::Function &p_fn, int p_line) {
		const TypeImage &base = image.types[p_op[1]];
		const TypeImage &element = image.types[p_op[2]];
		std::optional<Held> held;
		const uint8_t *container = place(p_op[4], p_frame, base.storage, element.holds_references, held, p_fn, p_line);
		if (!container) {
			return on_placeholder(p_op[4], p_frame, false, p_fn, p_line, [&] { return op_get_index(p_op, p_frame, p_fn, p_line); });
		}
		// dst may hold the container, as a struct holds its field: it is read
		// until dst is written.
		if (bytecode::place_space(p_op[4]) == bytecode::Space::Frame && p_op[4] - p_op[3] < element.size) {
			container = held.emplace(base.storage, container).get();
		}
		if (base.storage == ValueType::Dictionary) {
			const Dictionary &dictionary = *reinterpret_cast<const Dictionary *>(container);
			// Through an untyped view, a key looked up must fit (spec §3.8).
			if (base.kind == bytecode::TypeKind::Value && !entry_fits(base, container, p_frame + p_op[5], nullptr)) {
				return fail_helper(p_fn, p_line);
			}
			// kept(), borrowed where the slot holds a Variant.
			std::optional<Variant> made;
			const Variant &key = !base.key || base.key->box ? variant_at(p_frame + p_op[5]) : made.emplace(to_variant(*base.key, p_frame + p_op[5]));
			bool found = false;
			const Variant value = keyed_value(container, key, found);
			if (!found) {
				return fail(p_fn, p_line, vformat("The Dictionary has no key %s.", key_text(key)));
			}
			if (!from_variant(element, value, p_frame + p_op[3], checked_when_read(element))) {
				return fail(p_fn, p_line, read_error(element, value));
			}
			// A packed array read from a read-only Dictionary is a copy (spec §3.8).
			if (element.may_hold_packed && holds_packed(element, p_frame + p_op[3]) && dictionary.is_read_only()) {
				unshare(element, p_frame + p_op[3]);
			}
			return within_depth(p_fn, p_line);
		}
		const int64_t raw = *reinterpret_cast<const int64_t *>(p_frame + p_op[5]);
		const int64_t at = index_at(base.storage, container, raw);
		switch (at < 0 ? ElementRead::Past : read_element(base, element, container, at, p_frame + p_op[3], element.holds_references)) {
			case ElementRead::Done:
				return within_depth(p_fn, p_line);
			case ElementRead::Past:
				return fail(p_fn, p_line, vformat("Index %d is out of bounds (size %d).", raw, array_size(base.storage, container)));
			case ElementRead::Misfit:
				break;
		}
		return fail(p_fn, p_line, misfit_error(element, container, at));
	}

	// The next element, or past the end the jump out of the loop.
	PETRICHOR_NOINLINE bool op_iterate(const uint32_t *p_op, uint8_t *p_frame, size_t &r_pc, const bytecode::Function &p_fn, int p_line) {
		const TypeImage &element = image.types[p_op[2]];
		std::optional<Held> held;
		const uint8_t *container = place(p_op[4], p_frame, image.types[p_op[1]].storage, element.holds_references, held, p_fn, p_line);
		if (!container) {
			return on_placeholder(p_op[4], p_frame, false, p_fn, p_line, [&] { return op_iterate(p_op, p_frame, r_pc, p_fn, p_line); });
		}
		const int64_t counter = ++*reinterpret_cast<int64_t *>(p_frame + p_op[5]);
		switch (read_element(image.types[p_op[1]], element, container, counter, p_frame + p_op[3], false)) {
			case ElementRead::Done:
				r_pc += bytecode::fixed_length(Op::ITERATE);
				return true;
			case ElementRead::Past:
				r_pc = p_op[6];
				return true;
			case ElementRead::Misfit:
				break;
		}
		return fail(p_fn, p_line, misfit_error(element, container, counter));
	}

	PETRICHOR_NOINLINE bool op_set_index(const uint32_t *p_op, uint8_t *p_frame, const bytecode::Function &p_fn, int p_line) {
		const TypeImage &base = image.types[p_op[1]];
		// An element written over may be the last reference to an object.
		const bool drops = (base.storage == ValueType::Array || base.storage == ValueType::Dictionary) && (!base.item || base.item->holds_references);
		std::optional<Held> held;
		uint8_t *container = place(p_op[2], p_frame, base.storage, drops, held, p_fn, p_line);
		if (!container) {
			return on_placeholder(p_op[2], p_frame, true, p_fn, p_line, [&] { return op_set_index(p_op, p_frame, p_fn, p_line); });
		}
		const uint8_t *index = p_frame + p_op[3];
		const uint8_t *src = p_frame + p_op[4];
		if (is_read_only(base.storage, container)) {
			return fail(p_fn, p_line, read_only_error(base.storage));
		}
		// Through an untyped view, values must fit the types the container has (spec §3.8).
		if (base.kind == bytecode::TypeKind::Value && (base.storage == ValueType::Dictionary || base.storage == ValueType::Array) && !entry_fits(base, container, index, src)) {
			return fail_helper(p_fn, p_line);
		}
		if (base.storage == ValueType::Dictionary) {
			Dictionary &dictionary = *reinterpret_cast<Dictionary *>(container);
			Variant key = kept(base.key, index);
			if (keys_hold_containers(dictionary) && !dictionary.has(key)) {
				key = frozen_copy(key);
			}
			dictionary.set(key, kept(base.item, src));
			return within_depth(p_fn, p_line);
		}
		const int64_t raw = *reinterpret_cast<const int64_t *>(index);
		const int64_t at = index_at(base.storage, container, raw);
		if (base.kind == bytecode::TypeKind::Array && is_scalar(base.item->storage) && fast_paths.scalar_arrays) {
			// The typed Array's element is a Variant of the scalar's type, which
			// owns nothing (core/variant/variant.h:268-272): the value replaces
			// its data, without the copy and the check of Array::set() (core/variant/array.cpp:517-523).
			// The element is the Array's own, its shared data copied first, and
			// null past the end (core/extension/gdextension_interface.cpp:1281-1287, core/variant/array.cpp:104-110).
			uint8_t *element = at < 0 ? nullptr : static_cast<uint8_t *>(gdextension_interface::array_operator_index(container, at));
			if (element) {
				std::memcpy(element + 8, src, 8);
				return true;
			}
		} else if (at >= 0 && at < array_size(base.storage, container)) {
			if (base.storage == ValueType::Array) {
				alignas(Variant) uint8_t value[sizeof(Variant)];
				new (value) Variant(kept(base.item, src));
				reinterpret_cast<Array *>(container)->set(at, variant_at(value));
				destroy_value(ValueType::Variant, value);
			} else {
				set_packed_element(base.storage, container, at, src);
			}
			return within_depth(p_fn, p_line);
		}
		return fail(p_fn, p_line, vformat("Index %d is out of bounds (size %d).", raw, array_size(base.storage, container)));
	}

	// EQUAL and LESS.
	PETRICHOR_NOINLINE bool op_compare(const uint32_t *p_op, uint8_t *p_frame, const bytecode::Function &p_fn, int p_line) {
		const bool less = Op(p_op[0]) == Op::LESS;
		*reinterpret_cast<uint64_t *>(p_frame + p_op[2]) = (less ? less_values : equal_values)(image.types[p_op[1]], p_frame + p_op[3], p_frame + p_op[4]) ? 1 : 0;
		return within_depth(p_fn, p_line);
	}

	PETRICHOR_NOINLINE bool op_to_variant(const uint32_t *p_op, uint8_t *p_frame, const bytecode::Function &p_fn, int p_line) {
		variant_at(p_frame + p_op[2]) = to_variant(image.types[p_op[1]], p_frame + p_op[3]);
		return within_depth(p_fn, p_line);
	}

	// A key's box hashes the value.
	PETRICHOR_NOINLINE bool op_box(const uint32_t *p_op, uint8_t *p_frame, const bytecode::Function &p_fn, int p_line) {
		variant_at(p_frame + p_op[2]) = make_box(image.types[p_op[1]], p_frame + p_op[3], p_op[4] != 0);
		return within_depth(p_fn, p_line);
	}

	PETRICHOR_NOINLINE bool op_encode(const uint32_t *p_op, uint8_t *p_frame, const bytecode::Function &p_fn, int p_line) {
		const TypeImage &type = image.types[p_op[1]];
		// Also into a dead slot, which godot-cpp's assignment of a Dictionary
		// would destroy (bytecode::starts_dead()).
		from_variant(type.storage, encode(type, p_frame + p_op[3]), p_frame + p_op[2]);
		return within_depth(p_fn, p_line);
	}

	// The function that the method call `p_call` names in `p_callee`, linked
	// by name, with the signature the call was compiled against, also as one
	// it overrides or an interface's (spec §4.6, §3.9); -1 when there is none.
	int linked_function(const ClassImage &p_callee, uint32_t p_call) const {
		const StringName &name = image.method_names[p_call];
		const uint32_t signature = image.call_signatures[p_call];
		std::atomic<uint64_t> &link = image.method_links[p_call];
		const uint32_t linked = linked_index(link);
		if (linked < p_callee.function_names.size() && same_name(p_callee.function_names[linked], name) && !p_callee.module.functions[linked].is_lambda && p_callee.function_signatures[linked] == signature) {
			return int(linked);
		}
		const int found = p_callee.find_function(name);
		if (found < 0 || !p_callee.has_signature(name, signature)) {
			return -1;
		}
		relink(link, uint32_t(found));
		return found;
	}

	PETRICHOR_NOINLINE bool op_call_method(const uint32_t *p_op, uint8_t *p_frame, const std::atomic<bool> &p_freed, const bytecode::Function &p_fn, int p_line) {
		const uint32_t target = p_op[1];
		const int32_t static_class = image.module.method_calls[target].static_class;
		const ClassImage *callee = nullptr;
		int index = -1;
		const InstanceContext *callee_context = &context;
		ScriptedObject receiver;
		if (Op(p_op[0]) == Op::CALL_SUPER) {
			callee = image.base_ptr();
		} else if (static_class >= 0) {
			const uint32_t generation = link_generation();
			if (!static_target || static_target->call != target || static_target->generation != generation) {
				ClassHandle owner = image.link_class(uint32_t(static_class));
				if (!owner) {
					static_target.reset();
				} else {
					const int method = linked_function(*owner, target);
					static_target.emplace(StaticTarget{ std::move(owner), generation, target, method });
				}
			}
			if (static_target) {
				callee = static_target->image.get();
				index = static_target->function;
				vm::use_class(*callee);
			}
			callee_context = &receiver.context;
		} else {
			ObjectView view(nullptr);
			Variant *object = resolve_object(p_frame, p_op[3], p_freed, view, p_fn, p_line);
			if (!object) {
				return false;
			}
			if (!scripted_object(object_pointer(*object), receiver)) {
				return fail_receiver(object_pointer(*object), String(image.method_names[target]) + "()", p_fn, p_line);
			}
			if (receiver.context.storage == context.storage && context.self_image) {
				receiver.image = context.self_image;
			}
			receiver.context.self_image = std::move(receiver.image);
			callee = receiver.context.self_image.get();
			callee_context = &receiver.context;
		}
		if ((static_class < 0 || Op(p_op[0]) == Op::CALL_SUPER) && callee) {
			index = linked_function(*callee, target);
		}
		if (index < 0 || (static_class >= 0 && !callee->module.functions[index].is_static)) {
			return fail(p_fn, p_line, vformat("%s() is not the method this script was compiled against. Build the project again.", image.method_names[target]));
		}
		if (!invoke_slots(*callee, index, *callee_context, p_op, p_frame, image.module.method_calls[target].result, p_fn, p_line)) {
			return false;
		}
		if (!within_depth(p_fn, p_line)) {
			returned_at_once = false; // No await follows a program error.
			return false;
		}
		return true;
	}

	// The base's function runs as GDScript runs it, directly
	// (modules/gdscript/gdscript_vm.cpp:2494-2532; ed1daf0): a _ready() so
	// entered runs no ready initializers (op_ready()).
	PETRICHOR_NOINLINE bool op_call_super(const uint32_t *p_op, uint8_t *p_frame, const std::atomic<bool> &p_freed, const bytecode::Function &p_fn, int p_line) {
		const size_t outer = std::exchange(super_depth, stack.size() + 1);
		const bool ran = op_call_method(p_op, p_frame, p_freed, p_fn, p_line);
		super_depth = outer;
		return ran;
	}

	// The ready initializers of self's class, as GDScript's callp() runs them
	// for every call of _ready() but super._ready() (spec §6.4).
	PETRICHOR_NOINLINE bool op_ready() {
		return stack.size() == super_depth || vm::run_initializers(*context.self_image, context, true);
	}

	std::optional<bool> invoke_callable(const uint32_t *p_op, uint8_t *p_frame, const bytecode::Slot &p_result, CallBoundary p_boundary, const bytecode::Function &p_fn, int p_line) {
		const bool engine_entry = p_boundary == CallBoundary::EngineEntry;
		// A Callable of this library by its exact type: none of these types has
		// subclasses, and comparing types costs less than the casts of
		// get_custom() (thirdparty/godot-cpp/src/variant/callable_custom.cpp:122-125).
		const auto *custom = static_cast<const CallableCustomBase *>(gdextension_interface::callable_custom_get_userdata(reinterpret_cast<const Callable *>(p_frame + p_op[3])->_native_ptr(), gdextension_interface::token));
		// Compared until one matches: a type that does not compares the names.
		const LambdaCallable *lambda = nullptr;
		const MethodCallable *method = nullptr;
		const StaticCallable *static_function = nullptr;
		const StructMethodCallable *struct_method = nullptr;
		if (custom) {
			const std::type_info &kind = typeid(*custom);
			if (kind == typeid(LambdaCallable)) {
				lambda = static_cast<const LambdaCallable *>(custom);
			} else if (kind == typeid(MethodCallable)) {
				method = static_cast<const MethodCallable *>(custom);
			} else if (kind == typeid(StaticCallable)) {
				static_function = static_cast<const StaticCallable *>(custom);
			} else if (kind == typeid(StructMethodCallable) && static_cast<const StructMethodCallable *>(custom)->is_valid()) {
				struct_method = static_cast<const StructMethodCallable *>(custom);
			}
		}
		Variant script;
		if (const ClassHandle made = static_function ? static_function->constructed(script) : nullptr) {
			return construct_directly(made, script, p_op, p_frame, p_result, p_boundary, p_fn, p_line);
		}
		// For a method of self, resolving would end with the image and the
		// context this call holds already.
		const bool on_self = method && context.storage && context.self_image && !context.storage->freed.load(std::memory_order_relaxed) && uint64_t(method->get_object()) == instance_id(context.owner);
		// A lambda is used as it is: the caller's register keeps it until the
		// call returns. A method value's object is resolved into `resolved`.
		ScriptedObject resolved;
		const ClassImage *found = nullptr;
		const InstanceContext *callee_context = nullptr;
		int index = -1;
		const uint8_t *captures = nullptr;
		bool typed = false;
		if (lambda && lambda->is_valid()) {
			found = lambda->get_image().get();
			callee_context = &lambda->get_context();
			index = lambda->get_function();
			captures = lambda->get_captures();
			typed = !engine_entry && found->function_signatures[index] == image.call_signatures[p_op[1]];
		} else if (on_self || (method && method->resolve(resolved, index))) {
			// As op_call_method() finds it.
			if (!on_self && resolved.context.storage == context.storage && context.self_image) {
				resolved.image = context.self_image;
			}
			if (!on_self && !resolved.context.self_image) {
				resolved.context.self_image = resolved.image;
			}
			found = on_self ? context.self_image.get() : resolved.image.get();
			callee_context = on_self ? &context : &resolved.context;
			index = found->find_function(method->get_method());
			if (index < 0) {
				return std::nullopt;
			}
			typed = !engine_entry && found->has_signature(method->get_method(), image.call_signatures[p_op[1]]);
		} else if ((static_function && static_function->resolve(resolved.image, index)) || struct_method) {
			if (struct_method) {
				resolved.image = struct_method->get_image();
				index = struct_method->get_function();
			}
			resolved.context.self_image = resolved.image;
			found = resolved.image.get();
			callee_context = &resolved.context;
			typed = !engine_entry && !struct_method && found->function_signatures[index] == image.call_signatures[p_op[1]];
		} else {
			return std::nullopt;
		}
		const bytecode::Function &function = found->module.functions[index];
		const uint8_t *self_value = struct_method ? struct_method->get_self() : nullptr;
		// A coroutine gives its Task to a call that takes one (§9.1).
		const bool task = !engine_entry && image.types[p_result.type].storage == ValueType::Task;
		if ((function.is_async && !task) || !function.takes(p_op[4] + (self_value ? 1 : 0))) {
			return std::nullopt;
		}
		return invoke_slots(*found, index, *callee_context, p_op, p_frame, p_result, p_fn, p_line, captures, p_boundary, typed, self_value) || engine_entry;
	}

	std::optional<bool> construct_directly(const ClassHandle &p_class, const Variant &p_script, const uint32_t *p_op, uint8_t *p_frame, const bytecode::Slot &p_result, CallBoundary p_boundary, const bytecode::Function &p_fn, int p_line) {
		const int index = p_class->user_init;
		if (index < 0 || !p_class->module.functions[index].takes(p_op[4])) {
			return std::nullopt;
		}
		// _init() gives no result; the call's is the object.
		std::vector<uint32_t> init_call(p_op, p_op + bytecode::call_length(p_op));
		init_call[2] = NO_SLOT;
		bool ok = true;
		const auto init = [&](const ScriptedObject &p_instance) {
			ok = invoke_slots(*p_instance.image, p_instance.image->user_init, p_instance.context, init_call.data(), p_frame, p_result, p_fn, p_line, nullptr, p_boundary, false);
			return ok;
		};
		bool uninitialized = false;
		const Variant object = construct(p_class, p_script, init, uninitialized);
		if ((!ok || uninitialized) && p_boundary == CallBoundary::ScriptChain) {
			return false;
		}
		String error;
		if (p_op[2] == NO_SLOT || entry_check(image.types[p_result.type], object, p_frame + p_op[2], error)) {
			return true;
		}
		return !error.is_empty() && fail(p_fn, p_line, vformat("Result of new(): %s.", error));
	}

	PETRICHOR_NOINLINE bool op_call_value(const uint32_t *p_op, uint8_t *p_frame, const bytecode::Function &p_fn, int p_line) {
		const bytecode::MethodCall &call = image.module.method_calls[p_op[1]];
		// The verifier allows call() and callv() alone.
		const bool callv = image.method_names[p_op[1]] != image.call_method;
		if (!callv) {
			if (const std::optional<bool> done = invoke_callable(p_op, p_frame, call.result, CallBoundary::ScriptChain, p_fn, p_line)) {
				return *done && within_depth(p_fn, p_line);
			}
		}
		// Through the engine, which passes the call on, also through bind(); a
		// program error in the callee aborts this call too (spec §8.1).
		const uint32_t dst = p_op[2];
		const uint32_t argc = p_op[4];
		if (target_freed(*reinterpret_cast<const Callable *>(p_frame + p_op[3]))) {
			return fail_value_gone(*reinterpret_cast<const Callable *>(p_frame + p_op[3]), true, p_fn, p_line);
		}
		Variant callable = *reinterpret_cast<const Callable *>(p_frame + p_op[3]);
		Arguments args(image.types, p_frame, p_op + 5, argc, nullptr);
		std::vector<Variant> spread;
		std::vector<const Variant *> spread_pointers;
		const Variant **pointers = args.as_variants();
		int count = int(argc);
		if (callv) {
			const Array &values = *reinterpret_cast<const Array *>(p_frame + p_op[6]);
			for (int64_t i = 0; i < values.size(); i++) {
				spread.push_back(values[i]);
			}
			for (const Variant &value : spread) {
				spread_pointers.push_back(&value);
			}
			pointers = spread_pointers.data();
			count = int(spread.size());
		}
		CallBridge bridge{ !image.types[call.result.type].check.task_result.empty() };
		if (!callv) {
			bridge.arguments = pointers;
			bridge.pairs = p_op + 5;
			bridge.count = argc;
			bridge.types = &image.types;
			bridge.frame = p_frame;
		}
		if (dst != NO_SLOT && !bridge.task) {
			bridge.result_type = &image.types[call.result.type];
			bridge.destination = p_frame + dst;
		}
		GDExtensionCallError error;
		{
			struct RestoreBridge {
				StackFrame &frame;
				CallBridge *previous;
				~RestoreBridge() { frame.bridge = previous; }
			};
			StackFrame &caller = stack.back();
			RestoreBridge restore{ caller, std::exchange(caller.bridge, &bridge) };
			callable.callp(image.call_method, pointers, count, bridge.result, error);
		}
		if (bridge.failed) {
			return false;
		}
		if (error.error != GDEXTENSION_CALL_OK) {
			return fail_uncalled(callable, error, call.method.c_str(), count, p_fn, p_line);
		}
		String mismatch;
		if (dst != NO_SLOT && !bridge.delivered && !entry_check(image.types[call.result.type], bridge.result, p_frame + dst, mismatch)) {
			return !mismatch.is_empty() && fail(p_fn, p_line, vformat("A function value returned an unexpected %s.", Variant::get_type_name(bridge.result.get_type())));
		}
		return within_depth(p_fn, p_line);
	}

	// Through the method's MethodBind, with pointers to the values, as GDScript
	// calls a method of a class it knows (modules/gdscript/gdscript_vm.cpp:2273-2313).
	PETRICHOR_NOINLINE bool op_call_native(const uint32_t *p_op, uint8_t *p_frame, const std::atomic<bool> &p_freed, const bytecode::Function &p_fn, int p_line) {
		const ClassImage::NativeCall &native = image.native_calls[p_op[1]];
		const bytecode::EngineCall &call = image.module.engine_calls[p_op[1]];
		const uint32_t dst = p_op[2];
		void *object = nullptr; // None for a static method.
		if (call.static_class.empty()) {
			if (p_op[3] == NO_SLOT ? p_freed.load(std::memory_order_relaxed) : !is_live_object(p_frame + p_op[3])) {
				ObjectView view(nullptr);
				return resolve_object(p_frame, p_op[3], p_freed, view, p_fn, p_line); // Reports why.
			}
			// Self's own pointer, not self(): that is null while a RefCounted is
			// being deleted, and so would be the receiver.
			const bool on_self = p_op[3] == NO_SLOT;
			object = on_self ? context.owner->_owner : *reinterpret_cast<const GDExtensionObjectPtr *>(p_frame + p_op[3] + 8);
#ifdef DEBUG_ENABLED
			if (native.queues_free) {
				vm::record_free(on_self ? context.storage->owner_id : *reinterpret_cast<const uint64_t *>(p_frame + p_op[3]), true);
			}
#endif
		}
		const uint32_t argc = p_op[4];
		if (native.loads && argc > 0) {
			const String cycle = load_cycle(*reinterpret_cast<const String *>(p_frame + p_op[6]));
			if (!cycle.is_empty()) {
				return fail(p_fn, p_line, cycle);
			}
		}
		const void *direct[8];
		std::optional<Arguments> args;
		const void **pointers = direct;
		if (native.direct && call.params.size() <= 8) {
			for (uint32_t i = 0; i < argc; i++) {
				direct[i] = engine_argument(call.params[i], p_frame + p_op[6 + 2 * i]);
			}
			std::copy(native.defaults.end() - (call.params.size() - argc), native.defaults.end(), direct + argc);
		} else {
			pointers = args.emplace(image.types, p_frame, p_op + 5, argc, &call.params, &native.defaults).pointers;
		}
		const auto ptrcall = [&](void *r_result) { gdextension_interface::object_method_bind_ptrcall(native.bind, object, pointers, r_result); };
		if (call.return_type == ValueType::Void) {
			ptrcall(nullptr);
		} else if (call.return_type == ValueType::Object) {
			void *returned = nullptr;
			ptrcall(&returned);
			alignas(16) uint8_t unread[16] = {};
			uint8_t *slot = dst == NO_SLOT ? unread : p_frame + dst;
			take_returned_object(slot, returned, call.returns_reference);
			if (slot == unread) {
				destroy_value(ValueType::Object, unread);
			}
		} else if (is_packed(call.return_type)) {
			PackedResult result(call.return_type);
			ptrcall(result.data());
			if (dst != NO_SLOT) {
				result.take(p_frame + dst);
			}
		} else if (dst != NO_SLOT && call.return_type != ValueType::Array) {
			ptrcall(p_frame + dst);
		} else {
			// Some methods fill the Array they are given, which a slot may share
			// (core/variant/method_ptrcall.h:116-123).
			const TypeImage &type = image.types[call.result_type];
			ValueBuffer result(type);
			ptrcall(result.data);
			if (dst != NO_SLOT) {
				copy_value(type, p_frame + dst, result.data);
			}
		}
		return within_depth(p_fn, p_line);
	}

	// Whether a cancellation stops the running coroutine at an await (spec
	// §9.3). On the frame stack it has no task yet, which only its owner's
	// freeing cancels then (§9.7).
	bool cancelling(const CoroutineFrame *p_async) const {
		return p_async ? p_async->task->cancel_requested.load() : context.storage && context.storage->coroutines_cancelled.load();
	}

	// The coroutine of the running function, which an await suspends: for one
	// on the frame stack, made here as it first suspends.
	CoroutineFrame *coroutine(CoroutineFrame *&r_async, Start *p_start) {
		if (r_async) {
			return r_async;
		}
		StackFrame &record = stack.back();
		const TaskRef task = new_task(context, p_start->result_key);
		task->serial = p_start->serial;
		task->continuation = std::make_shared<CoroutineFrame>(image.self_handle(), p_start->function, context, task, p_start->frame.data, record.line);
		p_start->frame.moved = true;
		p_start->lock = std::unique_lock<std::recursive_mutex>(task->mutex);
		if (list_task(task)) {
			task->cancel_requested = true;
		}
		p_start->task = task;
		r_async = task->continuation.get();
		record.frame = r_async->data;
		return r_async;
	}

	// What an await received, checked as its destination's type (spec §9.6).
	bool receive(uint8_t *p_frame, uint32_t p_dst, const Variant &p_value, const bytecode::Function &p_fn, int p_line, const OptionShape &p_shape = OptionShape()) {
		String mismatch;
		return receive_value(image, p_fn, p_frame, p_dst, p_value, mismatch, p_shape) || (!mismatch.is_empty() && fail(p_fn, p_line, "Await result: " + mismatch));
	}

	// Unless the task is being cancelled, suspends it until a GDScript coroutine
	// completes, keeping the coroutine's state, to resume at `p_next`.
	bool await_function_state(CoroutineFrame *&r_async, Start *p_start, const Variant &p_result, Object *p_state, uint32_t p_dst, uint64_t p_watch, size_t p_next, bool &r_done, const bytecode::Function &p_fn, int p_line) {
		r_done = true;
		if (!cancelling(r_async)) {
			CoroutineFrame *async = coroutine(r_async, p_start);
			async->held_state = p_result;
			async->pc = p_next;
			if (!async->suspend(Signal(p_state, "completed"), p_dst, p_watch, true)) {
				return fail_cstr(p_fn, p_line, "Cannot await GDScript completion.");
			}
		}
		return within_depth(p_fn, p_line);
	}

	PETRICHOR_NOINLINE bool op_call_engine(const uint32_t *p_op, uint8_t *p_frame, const std::atomic<bool> &p_freed, CoroutineFrame *&r_async, Start *p_start, size_t &r_pc, bool &r_done, const bytecode::Function &p_fn, int p_line) {
		const uint32_t target = p_op[1];
		const uint32_t dst = p_op[2];
		const uint32_t argc = p_op[4];
		Arguments args(image.types, p_frame, p_op + 5, argc, nullptr);
		Variant result;
		GDExtensionCallError error;
		if (!image.engine_static_classes[target].is_empty()) {
			call_static(image.engine_static_classes[target], image.engine_methods[target], args.as_variants(), argc, result, error);
			if (error.error != GDEXTENSION_CALL_OK) {
				return fail(p_fn, p_line, vformat("Calling %s.%s() failed.", image.engine_static_classes[target], image.engine_methods[target]));
			}
			if (dst != NO_SLOT && !from_variant(image.types[image.module.engine_calls[target].result_type], result, p_frame + dst, false)) {
				return fail(p_fn, p_line, vformat("%s() returned an unexpected %s.", image.engine_methods[target], Variant::get_type_name(result.get_type())));
			}
			r_pc += bytecode::call_length(p_op);
			return within_depth(p_fn, p_line);
		}
		ObjectView view(nullptr);
		Variant *object = resolve_object(p_frame, p_op[3], p_freed, view, p_fn, p_line);
		if (!object) {
			return false;
		}
		object->callp(image.engine_methods[target], args.as_variants(), int(argc), result, error);
		if (error.error != GDEXTENSION_CALL_OK) {
			return fail(p_fn, p_line, vformat("Calling %s() failed.", image.engine_methods[target]));
		}
#ifdef DEBUG_ENABLED
		const ClassImage::NativeCall &native = image.native_calls[target];
		if (native.frees || native.queues_free) {
			vm::record_free(object_id_of(*object), native.queues_free);
		}
#endif
		Object *state = result.get_type() == Variant::OBJECT ? result.get_validated_object() : nullptr;
		if (state && state->is_class("GDScriptFunctionState")) {
			if (Op(p_op[0]) == Op::CALL_AWAIT_ENGINE) {
				return await_function_state(r_async, p_start, result, state, dst, object_id_of(*object), r_pc + bytecode::call_length(p_op), r_done, p_fn, p_line);
			}
			if (dst != NO_SLOT) {
				return fail_cstr(p_fn, p_line, "The method is a GDScript coroutine and needs await.");
			}
		} else if (dst != NO_SLOT && !from_variant(image.types[image.module.engine_calls[target].result_type], result, p_frame + dst, false)) {
			return fail(p_fn, p_line, vformat("%s() returned an unexpected %s.", image.engine_methods[target], Variant::get_type_name(result.get_type())));
		}
		r_pc += bytecode::call_length(p_op);
		return within_depth(p_fn, p_line);
	}

	PETRICHOR_NOINLINE bool op_call_await_builtin(const uint32_t *p_op, uint8_t *p_frame, CoroutineFrame *&r_async, Start *p_start, size_t &r_pc, bool &r_done, const bytecode::Function &p_fn, int p_line) {
		const uint32_t dst = p_op[2];
		const uint32_t argc = p_op[4];
		const Callable &callable = *reinterpret_cast<Callable *>(p_frame + p_op[3]);
		Arguments args(image.types, p_frame, p_op + 5, argc, nullptr);
		Variant base = callable;
		Variant result;
		GDExtensionCallError error;
		const bool freed = target_freed(callable);
		if (!freed) {
			base.callp(to_godot(image.module.builtin_methods[p_op[1]].method), args.as_variants(), int(argc), result, error);
		}
		if (freed || error.error != GDEXTENSION_CALL_OK) {
			return fail_cstr(p_fn, p_line, "Calling the awaited Callable failed.");
		}
		Object *state = result.get_type() == Variant::OBJECT ? result.get_validated_object() : nullptr;
		if (state && state->is_class("GDScriptFunctionState")) {
			return await_function_state(r_async, p_start, result, state, dst, uint64_t(callable.get_object_id()), r_pc + bytecode::call_length(p_op), r_done, p_fn, p_line);
		}
		if (result.get_type() == Variant::SIGNAL) {
			if (cancelling(r_async)) {
				r_done = true;
				return within_depth(p_fn, p_line);
			}
			CoroutineFrame *async = coroutine(r_async, p_start);
			async->destination = dst;
			const Signal signal = result;
			const TaskRef task = task_of(signal.get_object());
			async->pc = r_pc + bytecode::call_length(p_op);
			static const StringName completed("completed");
			if (task && signal.get_name() == completed) {
				if (!async->await_task(task)) {
					return false;
				}
			} else if (!async->suspend(signal, dst, uint64_t(signal.get_object_id()))) {
				return fail_cstr(p_fn, p_line, "Cannot await this signal.");
			}
			if (async->task->state == TaskState::State::Suspended) {
				r_done = true;
				return within_depth(p_fn, p_line);
			}
		} else if (!receive(p_frame, dst, result, p_fn, p_line)) {
			return false;
		}
		r_pc += bytecode::call_length(p_op);
		return within_depth(p_fn, p_line);
	}

	// A plain built-in method (ClassImage::BuiltinCall) with its arguments in
	// their slots, a Variant made only of a scalar; others as op_call_builtin
	// calls them.
	PETRICHOR_NOINLINE bool op_call_plain(const uint32_t *p_op, uint8_t *p_frame, const bytecode::Function &p_fn, int p_line) {
		constexpr uint32_t PLAIN_ARGS = 4;
		const bytecode::BuiltinMethodCall &method = image.module.builtin_methods[p_op[1]];
		const uint32_t dst = p_op[2];
		const uint32_t argc = p_op[4];
		if (argc > PLAIN_ARGS || (dst == NO_SLOT && method.return_type != ValueType::Void)) {
			return op_call_builtin(p_op, p_frame, p_fn, p_line);
		}
		const void *args[PLAIN_ARGS];
		alignas(Variant) uint8_t variants[PLAIN_ARGS][sizeof(Variant)];
		for (uint32_t i = 0; i < argc; i++) {
			const ValueType type = image.types[p_op[5 + 2 * i]].storage;
			uint8_t *slot = p_frame + p_op[6 + 2 * i];
			if (method.params[i] != ValueType::Variant) {
				args[i] = engine_argument(method.params[i], slot);
			} else if (type == ValueType::Variant) {
				args[i] = slot;
			} else if (is_scalar(type)) {
				make_scalar_variant(type, slot, variants[i]);
				args[i] = variants[i];
			} else {
				return op_call_builtin(p_op, p_frame, p_fn, p_line);
			}
		}
		// A static method has no base, which the engine does not read
		// (core/variant/variant_call.cpp:470-472).
		std::optional<Held> held;
		uint8_t *base = p_op[3] == NO_SLOT ? nullptr : place(p_op[3], p_frame, method.base, !image.builtin_calls[p_op[1]].quiet, held, p_fn, p_line);
		if (p_op[3] != NO_SLOT && !base) {
			return on_placeholder(p_op[3], p_frame, !method.is_const, p_fn, p_line, [&] { return op_call_plain(p_op, p_frame, p_fn, p_line); });
		}
		if (!method.is_const && base && is_read_only(method.base, base)) {
			return fail(p_fn, p_line, read_only_error(method.base));
		}
		const GDExtensionPtrBuiltInMethod call = image.builtin_calls[p_op[1]].method;
		void *on = base ? engine_value(method.base, base) : nullptr;
		if (dst != NO_SLOT && is_packed(method.return_type)) {
			PackedResult result(method.return_type);
			call(on, args, result.data(), int(argc));
			result.take(p_frame + dst);
		} else {
			// A method without a result does not write it (core/variant/variant_call.cpp:184-191, 508-510).
			call(on, args, dst == NO_SLOT ? nullptr : p_frame + dst, int(argc));
		}
		return within_depth(p_fn, p_line);
	}

	PETRICHOR_NOINLINE bool op_call_builtin(const uint32_t *p_op, uint8_t *p_frame, const bytecode::Function &p_fn, int p_line) {
		const bytecode::Module &module = image.module;
		const bool utility = Op(p_op[0]) == Op::CALL_UTILITY;
		const uint32_t target = p_op[1];
		const uint32_t dst = p_op[2];
		const uint32_t argc = p_op[4];
		if (!utility && image.builtin_calls[target].calls_callable) {
			bytecode::Slot result;
			result.type = module.builtin_methods[target].result_type;
			if (const std::optional<bool> done = invoke_callable(p_op, p_frame, result, CallBoundary::EngineEntry, p_fn, p_line)) {
				return *done && within_depth(p_fn, p_line);
			}
		}
		if (!utility && image.builtin_calls[target].runs_callable && target_freed(*reinterpret_cast<const Callable *>(p_frame + p_op[3]))) {
			return fail_value_gone(*reinterpret_cast<const Callable *>(p_frame + p_op[3]), true, p_fn, p_line);
		}
		const std::vector<ValueType> &params = utility ? module.utility_calls[target].params : module.builtin_methods[target].params;
		const ValueType returns = utility ? module.utility_calls[target].return_type : module.builtin_methods[target].return_type;
		const TypeImage &result_type = image.types[utility ? module.utility_calls[target].result_type : module.builtin_methods[target].result_type];
		Arguments args(image.types, p_frame, p_op + 5, argc, &params);
		// A static method has no base, which the engine does not read
		// (core/variant/variant_call.cpp:470-472).
		std::optional<Held> held;
		uint8_t *base = p_op[3] == NO_SLOT ? nullptr : place(p_op[3], p_frame, module.builtin_methods[target].base, true, held, p_fn, p_line);
		if (p_op[3] != NO_SLOT && !base) {
			return on_placeholder(p_op[3], p_frame, !module.builtin_methods[target].is_const, p_fn, p_line, [&] { return op_call_builtin(p_op, p_frame, p_fn, p_line); });
		}
		ClassImage::KeyRole keys = ClassImage::KeyRole::None;
		ClassImage::Replaced replaced = ClassImage::Replaced::None;
		std::optional<Variant> inserted; // A Variant is made by a call into the engine.
		const bytecode::ContainerMethod *container = utility || !base ? nullptr : image.builtin_calls[target].container;
		if (!utility && base) {
			const bytecode::BuiltinMethodCall &method = module.builtin_methods[target];
			if (!method.is_const && is_read_only(method.base, base)) {
				return fail(p_fn, p_line, read_only_error(method.base));
			}
			// Through an untyped view, values must fit the types the container has (spec §3.8).
			if (method.checks_elements && container && !arguments_fit(method, *container, args.pointers, base, method.filled_type == NO_SLOT ? nullptr : &image.types[method.filled_type])) {
				return fail_helper(p_fn, p_line);
			}
			// The engine refuses at once a container typed otherwise that it does
			// not convert, though each element fits (core/variant/array.cpp:244-245,
			// 276, core/variant/dictionary.cpp:473-475, 502-503, 526-528; ed1daf0):
			// an untyped one it converts element by element.
			if (method.checks_elements && method.method == "assign") {
				const auto untyped = [&](auto p_untyped) {
					using Container = decltype(p_untyped);
					const Container &source = *static_cast<const Container *>(args.pointers[0]);
					if (!reinterpret_cast<const Container *>(base)->is_same_typed(source)) {
						p_untyped.assign(source);
						inserted = p_untyped;
						args.pointers[0] = data_of(*inserted);
					}
				};
				method.base == ValueType::Array ? untyped(Array()) : untyped(Dictionary());
			}
			if (container && container->needs_element && reinterpret_cast<const Array *>(base)->is_empty()) {
				// The engine returns null, after an error of its own for front() and back().
				return fail(p_fn, p_line, vformat("%s() of an empty array.", method.method.c_str()));
			}
			if (container && container->replaced != ClassImage::Replaced::None && (container->replaced <= ClassImage::Replaced::All || keeps_boxes(to_variant(method.base, base)))) {
				replaced = container->replaced;
			}
			if (container && container->key_role != ClassImage::KeyRole::None && keys_hold_containers(*reinterpret_cast<const Dictionary *>(base))) {
				keys = container->key_role;
			}
			// A new key goes in as a key (spec §3.8).
			if (keys == ClassImage::KeyRole::Inserts && !reinterpret_cast<const Dictionary *>(base)->has(*reinterpret_cast<const Variant *>(args.pointers[0]))) {
				inserted = frozen_copy(*reinterpret_cast<const Variant *>(args.pointers[0]));
				args.pointers[0] = &*inserted;
			}
		}
		// A native result goes straight into its slot, a packed array by way of
		// the engine's layout; a Variant one is checked on the way (spec §10.3).
		// The scratch slot takes a Variant result, or one that nothing reads.
		const bool via_variant = returns == ValueType::Variant || returns == ValueType::Void;
		const bool unread = !via_variant && dst == NO_SLOT;
		const ValueType scratch_type = via_variant ? ValueType::Variant : (unread && !is_packed(returns) ? returns : ValueType::Void);
		alignas(16) uint8_t scratch[LARGEST_VALUE];
		construct_value(scratch_type, scratch);
		std::optional<PackedResult> packed;
		void *result = is_packed(returns) ? packed.emplace(returns).data() : (via_variant || unread ? scratch : p_frame + dst);
		// The engine writes an object as its pointer (core/variant/method_ptrcall.h:252-260).
		void *object = nullptr;
		void *written = returns == ValueType::Object ? static_cast<void *>(&object) : result;
		const int8_t callback_at = utility ? -1 : image.builtin_calls[target].callback;
		std::optional<Callback> callback;
		if (callback_at >= 0) {
			callback.emplace(*static_cast<const Callable *>(args.pointers[callback_at]), image.call_method);
		}
		if (utility) {
			image.utilities[target](written, args.pointers, int(argc));
		} else if (replaced != ClassImage::Replaced::None && replaced <= ClassImage::Replaced::All) {
			run_over(replaced, *reinterpret_cast<const Array *>(base), args.pointers, *callback, result);
		} else if (replaced == ClassImage::Replaced::Hash) {
			*static_cast<int64_t *>(result) = content_hash(to_variant(module.builtin_methods[target].base, base));
		} else if (replaced == ClassImage::Replaced::Sort && module.builtin_methods[target].base == ValueType::Array) {
			reinterpret_cast<Array *>(base)->sort_custom(less_callable());
		} else if (replaced == ClassImage::Replaced::Sort) {
			// The keys in order, each with its value (spec §3.8).
			Dictionary &dictionary = *reinterpret_cast<Dictionary *>(base);
			Array keys_list = dictionary.keys();
			keys_list.sort_custom(less_callable());
			Array values;
			for (int64_t i = 0; i < keys_list.size(); i++) {
				values.push_back(dictionary[keys_list[i]]);
			}
			dictionary.clear();
			for (int64_t i = 0; i < keys_list.size(); i++) {
				dictionary[keys_list[i]] = values[i];
			}
		} else if (replaced == ClassImage::Replaced::Bsearch) {
			const bool before = *static_cast<const uint8_t *>(args.pointers[1]);
			*static_cast<int64_t *>(result) = reinterpret_cast<const Array *>(base)->bsearch_custom(*static_cast<const Variant *>(args.pointers[0]), less_callable(), before);
		} else if (replaced == ClassImage::Replaced::Min || replaced == ClassImage::Replaced::Max) {
			// The first of the least or the greatest, as the engine picks it
			// (core/variant/array.cpp:828-868).
			const Array &array = *reinterpret_cast<const Array *>(base);
			Variant best = array[0];
			for (int64_t i = 1; i < array.size(); i++) {
				if (replaced == ClassImage::Replaced::Min ? variant_less(array[i], best) : variant_less(best, array[i])) {
					best = array[i];
				}
			}
			variant_at(scratch) = best;
		} else if (replaced == ClassImage::Replaced::HasAll) {
			const Dictionary &dictionary = *reinterpret_cast<const Dictionary *>(base);
			const Array &wanted = *static_cast<const Array *>(args.pointers[0]);
			bool all = true;
			for (int64_t i = 0; all && i < wanted.size(); i++) {
				// A box made for a key is hashed.
				const Variant key = wanted[i];
				all = dictionary.has(type_of(key) == Variant::CALLABLE ? frozen_copy(key) : key);
			}
			*static_cast<uint64_t *>(result) = all ? 1 : 0;
		} else if (const CallableCustom *custom = image.builtin_calls[target].calls_callable ? reinterpret_cast<const Callable *>(base)->get_custom() : nullptr) {
			// A Callable of this library: what the engine's Callable.call() runs,
			// without its dispatch, which drops the error too (core/variant/callable.cpp:44-58).
			if (custom->is_valid()) {
				GDExtensionCallError error;
				custom->call(args.as_variants(), int(argc), variant_at(scratch), error);
			}
		} else if (const std::optional<StringName> &vararg = image.builtin_calls[target].vararg) {
			// A Variant that holds the Callable or Signal without a reference:
			// these methods only read it (core/variant/variant_call.cpp:1170-1211).
			alignas(Variant) uint8_t view[sizeof(Variant)] = {};
			*reinterpret_cast<int32_t *>(view) = int32_t(module.builtin_methods[target].base);
			std::memcpy(view + 8, base, 16);
			alignas(Variant) uint8_t returned[sizeof(Variant)];
			GDExtensionCallError error;
			gdextension_interface::variant_call(view, vararg->_native_ptr(), args.pointers, argc, via_variant ? scratch : returned, &error);
			if (!via_variant) {
				from_variant(result_type, variant_at(returned), static_cast<uint8_t *>(result), false);
				destroy_value(ValueType::Variant, returned);
			}
		} else {
			std::optional<Callable> checked;
			if (callback) {
				checked.emplace(memnew(CallbackCallable(*callback)));
				args.pointers[callback_at] = &*checked;
			}
			image.builtin_calls[target].method(base ? engine_value(module.builtin_methods[target].base, base) : nullptr, args.pointers, written, int(argc));
		}
		if (returns == ValueType::Object) {
			take_returned_object(static_cast<uint8_t *>(result), object, false);
		}
		if (packed && !unread) {
			packed->take(p_frame + dst);
		}
		// A deep copy copies the boxes too (spec §3.8).
		const bool deep = (replaced == ClassImage::Replaced::Duplicate && *static_cast<const uint8_t *>(args.pointers[0])) || replaced == ClassImage::Replaced::DuplicateDeep ||
				(replaced == ClassImage::Replaced::Slice && *static_cast<const uint8_t *>(args.pointers[3]));
		if (deep && !unread) {
			const int64_t mode = replaced == ClassImage::Replaced::DuplicateDeep ? *static_cast<const int64_t *>(args.pointers[0]) : -1;
			if (returns == ValueType::Array) {
				Array &copy = *static_cast<Array *>(result);
				for (int64_t i = 0; i < copy.size(); i++) {
					copy[i] = deep_copy(copy[i], mode);
				}
			} else {
				Dictionary &copy = *static_cast<Dictionary *>(result);
				const Array copied = copy.keys();
				for (int64_t i = 0; i < copied.size(); i++) {
					copy[copied[i]] = deep_copy(copy[copied[i]], mode);
				}
			}
		}
		if (keys == ClassImage::KeyRole::HandsOut) {
			// Keys this language obtains cannot be changed, and a packed array
			// is a copy (spec §3.8).
			if (returns == ValueType::Array) {
				Array handed = *reinterpret_cast<const Array *>(result);
				for (int64_t i = 0; i < handed.size(); i++) {
					freeze(handed[i]);
					unshare(handed[i]);
				}
			} else {
				freeze(variant_at(scratch));
				unshare(variant_at(scratch));
			}
		}
		const bool fits = returns != ValueType::Variant || dst == NO_SLOT || from_variant(result_type, variant_at(scratch), p_frame + dst, checked_when_read(result_type));
		const String misfit = fits ? String() : read_error(result_type, variant_at(scratch));
		// The engine's null is also that of a NIL key with the value, the first
		// key with it then (core/variant/dictionary.cpp:237-246; ed1daf0). Only
		// untyped keys and objects take null, and has() reports any other
		// (core/variant/container_type_validate.h:51-58).
		const Dictionary *dictionary = reinterpret_cast<const Dictionary *>(base);
		const bool nil_key = container && container->result == ElementRole::OptionalKey && type_of(variant_at(scratch)) == Variant::NIL &&
				(dictionary->get_typed_key_builtin() == Variant::NIL || dictionary->get_typed_key_builtin() == Variant::OBJECT) && dictionary->has(Variant()) &&
				(*dictionary)[Variant()].hash_compare(*static_cast<const Variant *>(args.pointers[0]));
		destroy_value(scratch_type, scratch);
		if (callback && callback->error.error != GDEXTENSION_CALL_OK) {
			return fail_uncalled(callback->function, callback->error, module.builtin_methods[target].method.c_str(), callback->count, p_fn, p_line);
		}
		if (!fits) {
			return fail(p_fn, p_line, misfit);
		}
		// Some(null) of Variant?; None, which an untyped view put in, is no
		// object type's, as when keys() gives it (spec §3.4, §3.8).
		if (nil_key && result_type.storage == ValueType::Object) {
			ValueCheck key = result_type.check;
			key.nullable = false;
			const String mismatch = entry_mismatch(ValueType::Object, Variant(), key);
			return fail(p_fn, p_line, mismatch.substr(0, 1).to_upper() + mismatch.substr(1) + ".");
		}
		if (nil_key && result_type.kind == bytecode::TypeKind::Option && dst != NO_SLOT) {
			*reinterpret_cast<uint64_t *>(p_frame + dst) = 1;
			variant_at(p_frame + dst + 8) = Variant();
		}
		// A packed array read from a read-only container is a copy; the default
		// get() returns for a missing key is the caller's own (spec §3.8).
		if (result_type.may_hold_packed && dst != NO_SLOT && !utility && base && holds_packed(result_type, p_frame + dst) && is_read_only(module.builtin_methods[target].base, base) &&
				!(module.builtin_methods[target].base == ValueType::Dictionary && module.builtin_methods[target].method == "get" && !reinterpret_cast<const Dictionary *>(base)->has(*reinterpret_cast<const Variant *>(args.pointers[0])))) {
			unshare(result_type, p_frame + dst);
		}
		return within_depth(p_fn, p_line);
	}

	PETRICHOR_NOINLINE bool op_construct(const uint32_t *p_op, uint8_t *p_frame, const bytecode::Function &p_fn, int p_line) {
		const uint32_t target = p_op[1];
		const uint32_t dst = p_op[2];
		const uint32_t argc = p_op[4];
		const bytecode::ConstructorCall &constructor = image.module.constructors[target];
		if (argc <= 8 && argc <= constructor.params.size()) {
			const void *ptrs[8];
			bool native = true;
			for (uint32_t i = 0; i < argc; i++) {
				// Arguments gives an object as its pointer, as Signal(object, name) takes it.
				if (constructor.params[i] == ValueType::Variant || constructor.params[i] == ValueType::Object) {
					native = false;
					break;
				}
				ptrs[i] = engine_value(constructor.params[i], p_frame + p_op[6 + 2 * i]);
			}
			if (native) {
				engine_construct(target, p_frame + dst, ptrs);
				return true;
			}
		}
		Arguments args(image.types, p_frame, p_op + 5, argc, &constructor.params);
		engine_construct(target, p_frame + dst, args.pointers);
		return within_depth(p_fn, p_line);
	}

	// The engine constructs into memory that holds no value, a packed array
	// in its own layout, which then goes into a new Variant (spec §3.8).
	void engine_construct(uint32_t p_target, uint8_t *p_dst, const void *const *p_args) {
		const ValueType type = image.module.constructors[p_target].type;
		if (is_packed(type)) {
			PackedResult made(type);
			image.constructors[p_target](made.data(), p_args);
			made.take(p_dst);
			return;
		}
		destroy_value(type, p_dst);
		image.constructors[p_target](p_dst, p_args);
	}

	// An operator of the engine on packed arrays, or giving one.
	PETRICHOR_NOINLINE void op_evaluate_packed(const uint32_t *p_op, uint8_t *p_frame) {
		const bytecode::OperatorCall &call = image.module.operators[p_op[1]];
		const void *left = engine_value(call.left, p_frame + p_op[3]);
		const void *right = p_op[4] == NO_SLOT ? NOTHING : engine_value(call.right, p_frame + p_op[4]);
		if (!is_packed(call.result)) {
			image.evaluators[p_op[1]](left, right, p_frame + p_op[2]);
			return;
		}
		PackedResult result(call.result);
		image.evaluators[p_op[1]](left, right, result.data());
		result.take(p_frame + p_op[2]);
	}

	// The engine's operator cuts an int divisor to 32 bits and divides each
	// component with no check, which traps on 0 and on the minimum divided by
	// -1 (core/variant/variant_op.cpp:362-406, core/math/vector2i.h:201-219;
	// ed1daf0).
	PETRICHOR_NOINLINE bool op_divide_vector(const uint32_t *p_op, uint8_t *p_frame, const bytecode::Function &p_fn, int p_line) {
		const bytecode::OperatorCall &call = image.module.operators[p_op[1]];
		const bool divide = call.op == Variant::OP_DIVIDE;
		const int count = call.left == ValueType::Vector2i ? 2 : (call.left == ValueType::Vector3i ? 3 : 4);
		const int32_t *left = reinterpret_cast<const int32_t *>(p_frame + p_op[3]);
		const uint8_t *right = p_frame + p_op[4];
		int32_t result[4];
		for (int c = 0; c < count; c++) {
			const int32_t divisor = call.right == ValueType::Int ? int32_t(*reinterpret_cast<const int64_t *>(right)) : reinterpret_cast<const int32_t *>(right)[c];
			if (!bytecode::int_divide(left[c], divisor, !divide, result[c])) {
				return fail_cstr(p_fn, p_line, divide ? "Division by zero." : "Modulo by zero.");
			}
		}
		std::memcpy(p_frame + p_op[2], result, count * sizeof(int32_t));
		return true;
	}

	PETRICHOR_NOINLINE bool op_task_cancel(const uint32_t *p_op, uint8_t *p_frame, const bytecode::Function &p_fn, int p_line) {
		const TaskRef task = task_at(p_frame + p_op[1]);
		if (!task) {
			return fail_cstr(p_fn, p_line, "Expected a Task handle.");
		}
		task->cancel();
		return true;
	}

	// TASK_OF and TASK_DELAY (spec §9.5).
	PETRICHOR_NOINLINE bool op_signal_task(const uint32_t *p_op, uint8_t *p_frame, const bytecode::Function &p_fn, int p_line) {
		Signal signal;
		if (Op(p_op[0]) == Op::TASK_DELAY) {
			SceneTree *tree = Object::cast_to<SceneTree>(Engine::get_singleton()->get_main_loop());
			if (!tree) {
				return fail_cstr(p_fn, p_line, "Task.delay() needs the SceneTree as the main loop.");
			}
			signal = Signal(tree->create_timer(*reinterpret_cast<const double *>(p_frame + p_op[3])).ptr(), "timeout");
		} else {
			signal = *reinterpret_cast<const Signal *>(p_frame + p_op[3]);
		}
		TaskRef task = signal_task(context, signal, image.types[p_op[1]].check.task_result);
		if (!task) {
			return fail_cstr(p_fn, p_line, "Task.of() cannot connect to the signal.");
		}
		task_at(p_frame + p_op[2]) = std::move(task);
		return true;
	}

	PETRICHOR_NOINLINE bool op_task_settled(const uint32_t *p_op, uint8_t *p_frame, const bytecode::Function &p_fn, int p_line) {
		const TaskRef &member = task_at(p_frame + p_op[3]);
		if (!member) {
			return fail_cstr(p_fn, p_line, "Expected a Task handle.");
		}
		task_at(p_frame + p_op[2]) = TaskJoin::make(TaskJoin::Kind::Settled, { member }, { p_op[4] != 0 }, image.types[p_op[1]], context, image.self_handle(), p_fn, p_line);
		return true;
	}

	// TASK_ANY and TASK_ALL (spec §9.5).
	PETRICHOR_NOINLINE bool op_task_join(const uint32_t *p_op, uint8_t *p_frame, const bytecode::Function &p_fn, int p_line) {
		const TaskJoin::Kind kind = Op(p_op[0]) == Op::TASK_ANY ? TaskJoin::Kind::Any : TaskJoin::Kind::All;
		std::vector<TaskRef> members;
		std::vector<bool> owned;
		if (p_op[4] == 1) {
			const Array &tasks = *reinterpret_cast<const Array *>(p_frame + p_op[6]);
			if (kind == TaskJoin::Kind::Any && tasks.is_empty()) {
				return fail_cstr(p_fn, p_line, "Task.any() of an empty Array has no task to wait for.");
			}
			const TypeImage &element = *image.types[p_op[5]].item;
			for (int64_t i = 0; i < tasks.size(); i++) {
				// Another language can put any Callable in it.
				const uint8_t *member = opened(element, tasks[i]);
				if (!member) {
					return fail(p_fn, p_line, read_error(element, tasks[i]));
				}
				members.push_back(task_at(member));
			}
			owned.assign(members.size(), false);
		}
		for (uint32_t i = 0; i + 1 < p_op[4]; i += 2) {
			const TaskRef &member = task_at(p_frame + p_op[6 + 2 * i]);
			if (!member) {
				return fail_cstr(p_fn, p_line, "Expected a Task handle.");
			}
			members.push_back(member);
			owned.push_back(*reinterpret_cast<const int64_t *>(p_frame + p_op[8 + 2 * i]) != 0);
		}
		task_at(p_frame + p_op[2]) = TaskJoin::make(kind, members, owned, image.types[p_op[1]], context, image.self_handle(), p_fn, p_line);
		return true;
	}

	PETRICHOR_NOINLINE bool op_range(const uint32_t *p_op, uint8_t *p_frame, const bytecode::Function &p_fn, int p_line) {
		const int64_t from = *reinterpret_cast<const int64_t *>(p_frame + p_op[6]);
		const int64_t to = *reinterpret_cast<const int64_t *>(p_frame + p_op[8]);
		const int64_t step = *reinterpret_cast<const int64_t *>(p_frame + p_op[10]);
		if (step == 0) {
			return fail_cstr(p_fn, p_line, "The step of range() is 0.");
		}
		// Unsigned, so that no span overflows.
		uint64_t count = 0;
		if (step > 0 ? from < to : from > to) {
			const uint64_t span = step > 0 ? uint64_t(to) - uint64_t(from) : uint64_t(from) - uint64_t(to);
			const uint64_t by = step > 0 ? uint64_t(step) : 0 - uint64_t(step);
			count = span / by + (span % by != 0 ? 1 : 0);
		}
		const TypeImage &type = image.types[p_op[1]];
		if (type.storage == ValueType::Int) {
			// More than INT64_MAX is a loop that no program sees finish.
			*reinterpret_cast<int64_t *>(p_frame + p_op[2]) = int64_t(std::min<uint64_t>(count, INT64_MAX));
			return true;
		}
		// GDScript's limit (modules/gdscript/gdscript_utility_functions.cpp:150, 173, 212; ed1daf0).
		if (count > uint64_t(INT32_MAX)) {
			return fail(p_fn, p_line, vformat("range() would make an Array of %s ints, more than 2147483647.", String::num_uint64(count)));
		}
		PackedInt64Array values;
		values.resize(int64_t(count));
		int64_t *write = values.ptrw();
		for (uint64_t i = 0; i < count; i++) {
			write[i] = int64_t(uint64_t(from) + i * uint64_t(step));
		}
		Array &result = *reinterpret_cast<Array *>(p_frame + p_op[2]);
		String unscripted; // Array[int]
		typed_array(type.check.element, type.check.class_name, type.check.script, result, unscripted);
		result.assign(Array(values));
		return true;
	}

	PETRICHOR_NOINLINE bool op_await_task(const uint32_t *p_op, uint8_t *p_frame, CoroutineFrame *&r_async, Start *p_start, size_t p_pc, bool &r_done, const bytecode::Function &p_fn, int p_line) {
		if (p_op[3] && std::exchange(returned_at_once, false)) {
			r_done = cancelling(r_async);
			return true;
		}
		const TaskRef task = task_at(p_frame + p_op[2]);
		if (!task) {
			return fail_cstr(p_fn, p_line, "Expected a Task handle.");
		}
		if (!r_async && !cancelling(r_async) && task->state == TaskState::State::Finished) {
			return receive(p_frame, p_op[1], task->result, p_fn, p_line, task->result_shape);
		}
		if (cancelling(r_async)) {
			if (r_async && p_op[3]) {
				r_async->child = task;
			}
			r_done = true;
			return true;
		}
		CoroutineFrame *async = coroutine(r_async, p_start);
		if (p_op[3]) {
			async->child = task;
		}
		async->destination = p_op[1];
		async->pc = p_pc + bytecode::fixed_length(Op::AWAIT_TASK);
		if (!async->await_task(task)) {
			return false;
		}
		r_done = async->task->state == TaskState::State::Suspended;
		return true;
	}

	PETRICHOR_NOINLINE bool op_await_signal(const uint32_t *p_op, CoroutineFrame *&r_async, Start *p_start, size_t p_pc, const bytecode::Function &p_fn, int p_line) {
		if (cancelling(r_async)) {
			return true;
		}
		CoroutineFrame *async = coroutine(r_async, p_start);
		const Signal &signal = *reinterpret_cast<const Signal *>(async->data + p_op[2]);
		async->pc = p_pc + bytecode::fixed_length(Op::AWAIT_SIGNAL);
		if (!async->suspend(signal, p_op[1], uint64_t(signal.get_object_id()))) {
			return fail_cstr(p_fn, p_line, "Cannot await this signal.");
		}
		return true;
	}

public:
	Execution(const ClassImage &p_image, const InstanceContext &p_context, bool p_debugging, Execution *p_caller = nullptr) :
			image(p_image), context(p_context), debugging(p_debugging), stack(p_caller ? p_caller->stack : call_stack), frames(p_caller ? p_caller->frames : frame_stack) {
		if (!p_caller && stack.capacity() < MAX_CALL_DEPTH + 1) {
			stack.reserve(MAX_CALL_DEPTH + 1);
		}
	}
	~Execution() {
		if (has_self) {
			variant_at(self_storage).~Variant();
		}
	}
	Execution(const Execution &) = delete;
	Execution &operator=(const Execution &) = delete;

	// Runs an async function as a synchronous call runs, on its frame on the
	// frame stack, until it first suspends. Its task, or None when it returned,
	// with the result at `p_result`, if given.
	TaskRef start_coroutine(uint32_t p_function, Frame &p_frame, uint8_t *p_result, const std::string &p_result_key) {
		Start start{ p_function, p_frame, p_result_key };
		const bool ok = run(p_function, p_frame.data, p_result, nullptr, &start);
		if (start.task) {
			Variant value;
			const TaskState::State ends = start.task->continuation->stopped(ok, p_result, value);
			start.lock.unlock();
			if (ends != TaskState::State::Running) {
				start.task->finish(ends, value);
			}
			return start.task;
		}
		if (!ok) {
			return ended_task(context, p_result_key, TaskState::State::Failed);
		}
		return cancelling(nullptr) ? ended_task(context, p_result_key, TaskState::State::Cancelled) : TaskRef();
	}

	// Runs a function on an initialized frame: a coroutine's on the heap, or
	// on the frame stack until it first suspends. Returns false after a program
	// error, which unwinds every frame of this language up to the engine.
	bool run(uint32_t p_function, uint8_t *frame, uint8_t *p_result, CoroutineFrame *p_async = nullptr, Start *p_start = nullptr) {
#ifdef DEBUG_ENABLED
		// Not at the limit of the stack, which a reload on another thread would
		// leave alone, as it computes the new image's constants on its own.
		if (vm::entering && stack.size() + 1 < MAX_CALL_DEPTH) {
			vm::entering(image, p_function);
		}
#endif
		const bytecode::Module &module = image.module;
		const bytecode::Function &fn = module.functions[p_function];
		const uint32_t *code = fn.code.data();
		const bytecode::Constant *constants = module.constants.data();
		const TypeImage *types = image.types.data();
		uint8_t *members = context.storage ? context.storage->members : nullptr;
		const std::atomic<bool> &freed = context.storage ? context.storage->freed : NO_INSTANCE_FREED;
		if (stack.size() >= MAX_CALL_DEPTH) {
			return fail_stack_overflow();
		}
		stack.push_back({ &image, context.self_image.get(), &fn, frame, context.storage.get(), p_async ? p_async->line : int(fn.line) });
		StackFrame &record = stack.back();
		if (debugging) {
			debugger::step_depth(1);
		}
		struct Pop {
			std::vector<StackFrame> &stack;
			bool debugging;
			~Pop() {
				if (debugging) {
					debugger::step_depth(-1);
				}
				stack.pop_back();
			}
		} pop{ stack, debugging };

#define I64(m_offset) (*reinterpret_cast<int64_t *>(frame + (m_offset)))
#define U64(m_offset) (*reinterpret_cast<uint64_t *>(frame + (m_offset)))
#define F64(m_offset) (*reinterpret_cast<double *>(frame + (m_offset)))
#define STR(m_offset) (*reinterpret_cast<String *>(frame + (m_offset)))
// Wrapping arithmetic on int, as in GDScript; through unsigned to stay defined.
#define WRAP(m_op) int64_t(uint64_t(I64(code[pc + 2])) m_op uint64_t(I64(code[pc + 3])))
// self and the members, unless the engine deleted the instance while this
// function ran (spec §3.3).
#define SELF_ALIVE() \
	if (freed.load(std::memory_order_relaxed)) { \
		return fail_self_freed(fn, record.line); \
	}
// The place a place operand of GET_FIELD or SET_FIELD names (opcodes.h): a
// slot, a member of a self that is alive, or one outside_frame() finds, whose
// program error ends the call; a placeholder's @export member, which has
// none, runs the instruction apart.
#define PLACE(m_name, m_operand, m_op) \
	uint8_t *const m_name = bytecode::place_space(m_operand) == bytecode::Space::Frame ? frame + (m_operand) : (bytecode::place_space(m_operand) == bytecode::Space::Self && !freed.load(std::memory_order_relaxed) ? members + bytecode::place_offset(m_operand) : outside_frame(m_operand, frame, fn, record.line)); \
	if (!m_name) { \
		NEXT_IF(m_op, op_field_on_placeholder(code + pc, frame, fn, record.line)); \
	}
// On to the instruction after this one, of a fixed size: a constant per case.
#define NEXT(m_op) \
	pc += bytecode::fixed_length(Op::m_op); \
	break
// After a helper that returns false on a program error, which ends the call.
#define NEXT_IF(m_op, m_ran) \
	if (!(m_ran)) { \
		return false; \
	} \
	NEXT(m_op)
// Likewise for an instruction of the call form.
#define NEXT_CALL_IF(m_ran) \
	if (!(m_ran)) { \
		return false; \
	} \
	pc += bytecode::call_length(code + pc); \
	break

		size_t pc = p_async ? p_async->pc : 0;
		while (true) {
			switch (Op(code[pc])) {
				case Op::LINE:
					record.line = int(code[pc + 1]);
					if (p_async) {
						p_async->line = record.line;
					}
					if (debugging) {
						step_debugger(record.line);
					}
					NEXT(LINE);
				case Op::BREAKPOINT:
					if (debugging) {
						debugger::breakpoint();
					}
					NEXT(BREAKPOINT);
				case Op::CONST_INT:
					I64(code[pc + 1]) = constants[code[pc + 2]].i;
					NEXT(CONST_INT);
				case Op::CONST_FLOAT:
					F64(code[pc + 1]) = constants[code[pc + 2]].f;
					NEXT(CONST_FLOAT);
				case Op::CONST_BOOL:
					U64(code[pc + 1]) = code[pc + 2];
					NEXT(CONST_BOOL);
				case Op::CONST_STRING:
					STR(code[pc + 1]) = *reinterpret_cast<const String *>(image.native_values[code[pc + 2]]);
					NEXT(CONST_STRING);
				case Op::CONST_VALUE:
					if (const uint8_t *native = image.native_values[code[pc + 3]]) {
						copy_value(types[code[pc + 1]].storage, frame + code[pc + 2], native);
					} else {
						from_variant(types[code[pc + 1]], image.values[code[pc + 3]], frame + code[pc + 2], false);
					}
					// A packed array read from a constant is a copy (spec §3.8).
					if (types[code[pc + 1]].may_hold_packed) {
						unshare(types[code[pc + 1]], frame + code[pc + 2]);
					}
					NEXT(CONST_VALUE);
				case Op::MOVE_8:
					U64(code[pc + 1]) = U64(code[pc + 2]);
					NEXT(MOVE_8);
				case Op::MOVE_STRING:
					STR(code[pc + 1]) = STR(code[pc + 2]);
					NEXT(MOVE_STRING);
				case Op::MOVE_VALUE:
					copy_value(types[code[pc + 1]], frame + code[pc + 2], frame + code[pc + 3]);
					NEXT(MOVE_VALUE);
				case Op::LOAD_MEMBER_8:
					SELF_ALIVE();
					std::memcpy(frame + code[pc + 1], members + code[pc + 2], 8);
					NEXT(LOAD_MEMBER_8);
				case Op::LOAD_MEMBER_STRING:
					SELF_ALIVE();
					STR(code[pc + 1]) = *reinterpret_cast<String *>(members + code[pc + 2]);
					NEXT(LOAD_MEMBER_STRING);
				case Op::LOAD_MEMBER_VALUE:
					SELF_ALIVE();
					copy_value(types[code[pc + 1]], frame + code[pc + 2], members + code[pc + 3]);
					NEXT(LOAD_MEMBER_VALUE);
				case Op::STORE_MEMBER_8:
					SELF_ALIVE();
					std::memcpy(members + code[pc + 1], frame + code[pc + 2], 8);
					NEXT(STORE_MEMBER_8);
				case Op::STORE_MEMBER_STRING:
					SELF_ALIVE();
					*reinterpret_cast<String *>(members + code[pc + 1]) = STR(code[pc + 2]);
					NEXT(STORE_MEMBER_STRING);
				case Op::STORE_MEMBER_VALUE:
					SELF_ALIVE();
					copy_value(types[code[pc + 1]], members + code[pc + 2], frame + code[pc + 3]);
					NEXT(STORE_MEMBER_VALUE);
				case Op::LOAD_STATIC:
					NEXT_IF(LOAD_STATIC, op_load_static(code + pc, frame, fn, record.line));
				case Op::STORE_STATIC:
					NEXT_IF(STORE_STATIC, op_store_static(code + pc, frame, fn, record.line));
				case Op::INIT_STATIC:
					op_init_static(code + pc, frame);
					NEXT(INIT_STATIC);
				case Op::USE_CLASS:
					NEXT_IF(USE_CLASS, op_use_class(code + pc, fn, record.line));
				case Op::INIT_CONSTANT:
					image.set_constant(code[pc + 2], frame + code[pc + 3]);
					NEXT(INIT_CONSTANT);
				case Op::LOAD_RESOURCE:
					NEXT_IF(LOAD_RESOURCE, op_load_resource(code + pc, frame, fn, record.line));
				case Op::INT_TO_FLOAT:
					F64(code[pc + 1]) = double(I64(code[pc + 2]));
					NEXT(INT_TO_FLOAT);
				case Op::FLOAT_TO_INT: {
					const double value = F64(code[pc + 2]);
					if (!(value >= -9223372036854775808.0 && value < 9223372036854775808.0)) {
						return fail_float_to_int(fn, record.line, value);
					}
					I64(code[pc + 1]) = int64_t(value);
					NEXT(FLOAT_TO_INT);
				}
				case Op::ADD_INT:
					I64(code[pc + 1]) = WRAP(+);
					NEXT(ADD_INT);
				case Op::SUB_INT:
					I64(code[pc + 1]) = WRAP(-);
					NEXT(SUB_INT);
				case Op::MUL_INT:
					I64(code[pc + 1]) = WRAP(*);
					NEXT(MUL_INT);
				case Op::DIV_INT:
				case Op::MOD_INT: {
					const bool modulo = Op(code[pc]) == Op::MOD_INT;
					if (!bytecode::int_divide(I64(code[pc + 2]), I64(code[pc + 3]), modulo, I64(code[pc + 1]))) {
						return fail_cstr(fn, record.line, modulo ? "Modulo by zero." : "Division by zero.");
					}
					NEXT(DIV_INT);
				}
				case Op::POSMOD_INT:
					if (I64(code[pc + 3]) == 0) {
						return fail_cstr(fn, record.line, "Modulo by zero.");
					}
					I64(code[pc + 1]) = bytecode::int_posmod(I64(code[pc + 2]), I64(code[pc + 3]));
					NEXT(POSMOD_INT);
				case Op::NEG_INT:
					I64(code[pc + 1]) = int64_t(0ull - uint64_t(I64(code[pc + 2])));
					NEXT(NEG_INT);
				case Op::AND_INT:
					I64(code[pc + 1]) = I64(code[pc + 2]) & I64(code[pc + 3]);
					NEXT(AND_INT);
				case Op::OR_INT:
					I64(code[pc + 1]) = I64(code[pc + 2]) | I64(code[pc + 3]);
					NEXT(OR_INT);
				case Op::XOR_INT:
					I64(code[pc + 1]) = I64(code[pc + 2]) ^ I64(code[pc + 3]);
					NEXT(XOR_INT);
				case Op::NOT_INT:
					I64(code[pc + 1]) = ~I64(code[pc + 2]);
					NEXT(NOT_INT);
				case Op::SHL_INT:
				case Op::SHR_INT: {
					const bool left = Op(code[pc]) == Op::SHL_INT;
					if (!bytecode::int_shift(I64(code[pc + 2]), I64(code[pc + 3]), left, I64(code[pc + 1]))) {
						return fail_shift(fn, record.line, I64(code[pc + 2]), I64(code[pc + 3]), left);
					}
					NEXT(SHL_INT);
				}
				case Op::POW_INT:
					if (!bytecode::int_power(I64(code[pc + 2]), I64(code[pc + 3]), I64(code[pc + 1]))) {
						return fail_pow_int(fn, record.line, I64(code[pc + 3]));
					}
					NEXT(POW_INT);
				case Op::ADD_FLOAT:
					F64(code[pc + 1]) = F64(code[pc + 2]) + F64(code[pc + 3]);
					NEXT(ADD_FLOAT);
				case Op::SUB_FLOAT:
					F64(code[pc + 1]) = F64(code[pc + 2]) - F64(code[pc + 3]);
					NEXT(SUB_FLOAT);
				case Op::MUL_FLOAT:
					F64(code[pc + 1]) = F64(code[pc + 2]) * F64(code[pc + 3]);
					NEXT(MUL_FLOAT);
				case Op::DIV_FLOAT:
					F64(code[pc + 1]) = F64(code[pc + 2]) / F64(code[pc + 3]);
					NEXT(DIV_FLOAT);
				case Op::POW_FLOAT:
					// As the engine's Math::pow (core/math/math_funcs.h:185-187; ed1daf0).
					F64(code[pc + 1]) = std::pow(F64(code[pc + 2]), F64(code[pc + 3]));
					NEXT(POW_FLOAT);
				case Op::NEG_FLOAT:
					F64(code[pc + 1]) = -F64(code[pc + 2]);
					NEXT(NEG_FLOAT);
				case Op::ADD_STRING:
					op_add_string(code + pc, frame);
					NEXT(ADD_STRING);
				case Op::FORMAT:
					NEXT_IF(FORMAT, op_format(code + pc, frame, fn, record.line));
#define COMPARE(m_op, m_access, m_cmp) \
	case Op::m_op: \
		U64(code[pc + 1]) = (m_access(code[pc + 2]) m_cmp m_access(code[pc + 3])) ? 1 : 0; \
		NEXT(m_op);
					COMPARE(EQ_INT, I64, ==)
					COMPARE(NE_INT, I64, !=)
					COMPARE(LT_INT, I64, <)
					COMPARE(LE_INT, I64, <=)
					COMPARE(GT_INT, I64, >)
					COMPARE(GE_INT, I64, >=)
					COMPARE(EQ_FLOAT, F64, ==)
					COMPARE(NE_FLOAT, F64, !=)
					COMPARE(LT_FLOAT, F64, <)
					COMPARE(LE_FLOAT, F64, <=)
					COMPARE(GT_FLOAT, F64, >)
					COMPARE(GE_FLOAT, F64, >=)
					COMPARE(EQ_BOOL, U64, ==)
					COMPARE(NE_BOOL, U64, !=)
					COMPARE(EQ_STRING, STR, ==)
					COMPARE(NE_STRING, STR, !=)
#undef COMPARE
				case Op::NOT:
					U64(code[pc + 1]) = U64(code[pc + 2]) ? 0 : 1;
					NEXT(NOT);
				case Op::EVALUATE: {
					const bytecode::OperatorCall &call = module.operators[code[pc + 1]];
					if (is_packed(call.left) || is_packed(call.right) || is_packed(call.result)) {
						op_evaluate_packed(code + pc, frame);
						NEXT(EVALUATE);
					}
					const uint32_t right = code[pc + 4];
					image.evaluators[code[pc + 1]](frame + code[pc + 3], right == NO_SLOT ? NOTHING : frame + right, frame + code[pc + 2]);
					NEXT(EVALUATE);
				}
				case Op::DIVIDE_VECTOR:
					NEXT_IF(DIVIDE_VECTOR, op_divide_vector(code + pc, frame, fn, record.line));
				case Op::GET_FIELD: {
					PLACE(base, code[pc + 3], GET_FIELD);
					image.getters[code[pc + 1]](base, frame + code[pc + 2]);
					NEXT(GET_FIELD);
				}
				case Op::SET_FIELD: {
					PLACE(base, code[pc + 2], SET_FIELD);
					image.setters[code[pc + 1]](base, frame + code[pc + 3]);
					NEXT(SET_FIELD);
				}
				case Op::GET_PROPERTY:
					NEXT_IF(GET_PROPERTY, op_get_property(code + pc, frame, freed, fn, record.line));
				case Op::CHECK_ENUM:
					if (!is_enum_value(types[code[pc + 1]], I64(code[pc + 2]))) {
						return fail_check_enum(fn, record.line, code[pc + 1], I64(code[pc + 2]));
					}
					NEXT(CHECK_ENUM);
				case Op::HAS_MEMBER:
					NEXT_IF(HAS_MEMBER, op_has_member(code + pc, frame, freed, fn, record.line));
				case Op::SET_PROPERTY:
					NEXT_IF(SET_PROPERTY, op_set_property(code + pc, frame, freed, fn, record.line));
				case Op::GET_MEMBER_OF:
					NEXT_IF(GET_MEMBER_OF, op_get_member_of(code + pc, frame, fn, record.line));
				case Op::SET_MEMBER_OF:
					NEXT_IF(SET_MEMBER_OF, op_set_member_of(code + pc, frame, fn, record.line));
				case Op::NEW_OBJECT:
				case Op::NEW_WITHOUT_INIT: {
					bool initialized;
					if (!new_object(image, code[pc + 1], Op(code[pc]) == Op::NEW_WITHOUT_INIT, frame + code[pc + 2], initialized)) {
						// Else the initializers reported their program error, which ends
						// this chain too (spec §6.1).
						return initialized ? fail_helper(fn, record.line) : false;
					}
					pc += bytecode::fixed_length(Op::NEW_OBJECT);
					break;
				}
				case Op::GET_SCRIPT:
					NEXT_IF(GET_SCRIPT, op_get_script(code + pc, frame, fn, record.line));
				case Op::GET_OWNER:
					NEXT_IF(GET_OWNER, op_get_owner(code + pc, frame, freed, fn, record.line));
				case Op::GET_SELF:
					NEXT_IF(GET_SELF, op_get_self(code + pc, frame, freed, fn, record.line));
				case Op::GET_SINGLETON:
					NEXT_IF(GET_SINGLETON, op_get_singleton(code + pc, frame, fn, record.line));
				case Op::GET_AUTOLOAD:
					NEXT_IF(GET_AUTOLOAD, op_get_autoload(code + pc, frame, fn, record.line));
				case Op::METHOD_VALUE:
				case Op::ENGINE_METHOD_VALUE:
					NEXT_IF(METHOD_VALUE, op_method_value(code + pc, frame, freed, fn, record.line));
				case Op::STATIC_VALUE:
					op_static_value(code + pc, frame);
					NEXT(STATIC_VALUE);
				case Op::STRUCT_METHOD_VALUE:
					NEXT_IF(STRUCT_METHOD_VALUE, op_struct_method_value(code + pc, frame, fn, record.line));
				case Op::MAKE_LAMBDA:
					NEXT_CALL_IF(op_make_lambda(code + pc, frame, freed, fn, record.line));
				case Op::GET_SIGNAL:
					NEXT_IF(GET_SIGNAL, op_get_signal(code + pc, frame, freed, fn, record.line));
				case Op::CHECK_MUST:
					SELF_ALIVE();
					if (!image.assigned(members, code[pc + 1])) {
						return fail_unassigned(fn, record.line, image, code[pc + 1]);
					}
					NEXT(CHECK_MUST);
				case Op::MARK_ASSIGNED:
					SELF_ALIVE();
					image.assigned(members, code[pc + 1]) = 1;
					NEXT(MARK_ASSIGNED);
				case Op::CHECK_PROVIDED:
					SELF_ALIVE();
					NEXT_IF(CHECK_PROVIDED, check_provided(fn, members));
				case Op::READY:
					NEXT_IF(READY, op_ready());
				case Op::CHECK_RANGE: {
					const bytecode::IntRange range = bytecode::IntRange(code[pc + 1]);
					if (!bytecode::int_in_range(range, I64(code[pc + 2]))) {
						return fail_range(fn, record.line, range, I64(code[pc + 2]));
					}
					NEXT(CHECK_RANGE);
				}
				case Op::CHECK_OBJECT:
					NEXT_IF(CHECK_OBJECT, op_check_object(code + pc, frame, fn, record.line, false));
				case Op::CHECK_ELEMENT:
					NEXT_IF(CHECK_ELEMENT, op_check_object(code + pc, frame, fn, record.line, true));
				case Op::CHECK_LIVE:
					if (!is_live_object(frame + code[pc + 1])) {
						return fail_freed(fn, record.line, "The object given to the engine was freed.", *reinterpret_cast<const uint64_t *>(frame + code[pc + 1]));
					}
					NEXT(CHECK_LIVE);
				case Op::DEBUG_BUILD:
#ifdef DEBUG_ENABLED
					U64(code[pc + 1]) = 1;
#else
					U64(code[pc + 1]) = 0;
#endif
					NEXT(DEBUG_BUILD);
				case Op::ASSERT_FAIL:
					return fail_assert(fn, record.line, frame, code[pc + 1]);
				case Op::CAST_OBJECT:
					op_cast_object(code + pc, frame);
					NEXT(CAST_OBJECT);
				case Op::NEW_CONTAINER:
					NEXT_IF(NEW_CONTAINER, op_new_container(code + pc, frame, fn, record.line));
				case Op::GET_INDEX:
					NEXT_IF(GET_INDEX, op_get_index(code + pc, frame, fn, record.line));
				case Op::SET_INDEX:
					NEXT_IF(SET_INDEX, op_set_index(code + pc, frame, fn, record.line));
				case Op::ITER_STATE:
					NEXT_IF(ITER_STATE, op_iter_state(code + pc, frame, fn, record.line));
				case Op::ORD:
					NEXT_IF(ORD, op_ord(code + pc, frame, fn, record.line));
				case Op::PRINT_STACK:
				case Op::GET_STACK:
					op_stack(code + pc, frame);
					pc += bytecode::fixed_length(Op(code[pc]));
					break;
				case Op::IS_INSTANCE:
					op_is_instance(code + pc, frame);
					NEXT(IS_INSTANCE);
				case Op::IS_SCRIPT:
					op_is_script(code + pc, frame);
					NEXT(IS_SCRIPT);
				case Op::IS_NONE: {
					const uint8_t *src = frame + code[pc + 3];
					const TypeImage &type = types[code[pc + 1]];
					if (type.kind == bytecode::TypeKind::Option) {
						U64(code[pc + 2]) = U64(code[pc + 3]) ? 0 : 1;
					} else if (type.storage == ValueType::Object) {
						U64(code[pc + 2]) = is_live_object(src) ? 0 : 1; // A freed object reads as None in T? (spec §3.3).
					} else if (type.storage == ValueType::Task) {
						U64(code[pc + 2]) = task_at(src) ? 0 : 1;
					} else {
						const Variant &value = variant_at(src);
						U64(code[pc + 2]) = is_none(value) || (value.get_type() == Variant::OBJECT && !value.booleanize()) ? 1 : 0;
					}
					NEXT(IS_NONE);
				}
				case Op::SOME: {
					const TypeImage &option = types[code[pc + 1]];
					copy_value(*option.element, frame + code[pc + 2] + 8, frame + code[pc + 3]);
					U64(code[pc + 2]) = 1;
					NEXT(SOME);
				}
				case Op::EQUAL:
				case Op::LESS:
					NEXT_IF(EQUAL, op_compare(code + pc, frame, fn, record.line));
				case Op::SAME_OBJECT:
					U64(code[pc + 2]) = same_object(frame + code[pc + 3], code[pc + 1] & 1, frame + code[pc + 4], code[pc + 1] & 2) ? 1 : 0;
					NEXT(SAME_OBJECT);
				case Op::TO_VARIANT:
					NEXT_IF(TO_VARIANT, op_to_variant(code + pc, frame, fn, record.line));
				case Op::FROM_VARIANT:
					if (!read_variant(types[code[pc + 1]], frame + code[pc + 3], frame + code[pc + 2])) {
						return fail_helper(fn, record.line);
					}
					NEXT(FROM_VARIANT);
				case Op::VARIANT_OBJECT:
					set_object(frame + code[pc + 1], variant_at(frame + code[pc + 2]));
					NEXT(VARIANT_OBJECT);
				case Op::IS_TYPE:
					U64(code[pc + 2]) = is_exactly(types[code[pc + 1]], variant_at(frame + code[pc + 3])) ? 1 : 0;
					NEXT(IS_TYPE);
				case Op::CONSTRUCT_FROM:
					if (!construct_from(types[code[pc + 1]], frame + code[pc + 3], frame + code[pc + 2])) {
						return fail_helper(fn, record.line);
					}
					NEXT(CONSTRUCT_FROM);
				case Op::VARIANT_EQUAL:
				case Op::MATCHES:
					if (!compare_variants(frame + code[pc + 2], frame + code[pc + 3], Op(code[pc]) == Op::MATCHES, U64(code[pc + 1]))) {
						return fail_helper(fn, record.line);
					}
					NEXT(VARIANT_EQUAL);
				case Op::BOX:
					NEXT_IF(BOX, op_box(code + pc, frame, fn, record.line));
				case Op::ENCODE:
					NEXT_IF(ENCODE, op_encode(code + pc, frame, fn, record.line));
				case Op::UNWRAP: {
					const TypeImage &type = types[code[pc + 1]];
					const uint8_t *src = frame + code[pc + 3];
					// An object's T? holds the object as T does, and a freed one reads
					// as None (spec §3.3), a task's T? as T does too; T? of another
					// type holds a tag first.
					const bool option = type.kind == bytecode::TypeKind::Option;
					const bool none = option ? U64(code[pc + 3]) == 0 : (type.storage == ValueType::Task ? !task_at(src) : !is_live_object(src));
					if (none) {
						return fail_unwrap(fn, record.line, frame, code[pc + 4]);
					}
					copy_value(option ? *type.element : type, frame + code[pc + 2], option ? src + 8 : src);
					NEXT(UNWRAP);
				}
				case Op::TRY_FROM:
					if (!try_from(types[code[pc + 1]], *reinterpret_cast<const Variant *>(frame + code[pc + 3]), frame + code[pc + 2])) {
						// A default's program error is reported already, a walk too deep not.
						return walked_too_deep() && fail_too_deep(fn, record.line);
					}
					NEXT(TRY_FROM);
				case Op::UNWRAP_OK: {
					// The index of the variant, 0 for Ok, then Ok's value (module.h).
					const TypeImage &type = types[code[pc + 1]];
					const uint8_t *src = frame + code[pc + 3];
					if (U64(code[pc + 3]) != 0) {
						return fail_unwrap_err(fn, record.line, frame, type, src, code[pc + 4]);
					}
					copy_value(*type.fields[1].type, frame + code[pc + 2], src + type.fields[1].offset);
					NEXT(UNWRAP_OK);
				}
				case Op::JUMP:
					pc = code[pc + 1];
					break;
				case Op::JUMP_IF_FALSE:
					pc = U64(code[pc + 1]) ? pc + bytecode::fixed_length(Op::JUMP_IF_FALSE) : code[pc + 2];
					break;
				case Op::JUMP_IF_TRUE:
					pc = U64(code[pc + 1]) ? code[pc + 2] : pc + bytecode::fixed_length(Op::JUMP_IF_TRUE);
					break;
				case Op::ITERATE_INT:
					pc = ++I64(code[pc + 1]) < I64(code[pc + 2]) ? pc + bytecode::fixed_length(Op::ITERATE_INT) : code[pc + 3];
					break;
				case Op::ITERATE:
					if (!op_iterate(code + pc, frame, pc, fn, record.line)) {
						return false;
					}
					break;
				// Calls: target, dst, base, argc, then (type, offset) per argument.
				case Op::CALL: {
					const uint32_t target = code[pc + 1];
					const ClassImage *owner = module.functions[target].is_static || !context.self_image ? &image : context.self_image.get();
					NEXT_CALL_IF(invoke_slots(*owner, int(target), context, code + pc, frame, module.functions[target].result, fn, record.line));
				}
				case Op::CALL_SUPER:
					NEXT_CALL_IF(op_call_super(code + pc, frame, freed, fn, record.line));
				case Op::CALL_METHOD:
					NEXT_CALL_IF(op_call_method(code + pc, frame, freed, fn, record.line));
				case Op::CALL_VALUE:
					NEXT_CALL_IF(op_call_value(code + pc, frame, fn, record.line));
				case Op::CLEAR:
					for (uint32_t i = 0; i < code[pc + 4]; i++) {
						clear_value(image.types[code[pc + 5 + 2 * i]], frame + code[pc + 6 + 2 * i], true);
					}
					pc += bytecode::call_length(code + pc);
					break;
				case Op::TASK_ANY:
				case Op::TASK_ALL:
					NEXT_CALL_IF(op_task_join(code + pc, frame, fn, record.line));
				case Op::RANGE:
					NEXT_CALL_IF(op_range(code + pc, frame, fn, record.line));
				case Op::MAKE_CONTAINER:
					NEXT_CALL_IF(op_make_container(code + pc, frame, fn, record.line));
				case Op::CALL_AWAIT_ENGINE:
				case Op::CALL_ENGINE: {
					if (image.native_calls[code[pc + 1]].bind) {
						NEXT_CALL_IF(op_call_native(code + pc, frame, freed, fn, record.line));
					}
					bool done = false;
					if (!op_call_engine(code + pc, frame, freed, p_async, p_start, pc, done, fn, record.line)) {
						return false;
					}
					if (done) {
						return true;
					}
					break;
				}
				case Op::CALL_AWAIT_BUILTIN: {
					bool done = false;
					if (!op_call_await_builtin(code + pc, frame, p_async, p_start, pc, done, fn, record.line)) {
						return false;
					}
					if (done) {
						return true;
					}
					// It may have moved off the frame stack, and not suspended.
					frame = p_async ? p_async->data : frame;
					break;
				}
				case Op::CALL_UTILITY:
				case Op::CALL_BUILTIN: {
					const bool plain = Op(code[pc]) == Op::CALL_BUILTIN && image.builtin_calls[code[pc + 1]].plain;
					NEXT_CALL_IF(plain ? op_call_plain(code + pc, frame, fn, record.line) : op_call_builtin(code + pc, frame, fn, record.line));
				}
				case Op::CONSTRUCT:
					NEXT_CALL_IF(op_construct(code + pc, frame, fn, record.line));
				case Op::TASK_CANCEL:
					NEXT_IF(TASK_CANCEL, op_task_cancel(code + pc, frame, fn, record.line));
				case Op::TASK_OF:
				case Op::TASK_DELAY:
					NEXT_IF(TASK_OF, op_signal_task(code + pc, frame, fn, record.line));
				case Op::TASK_SETTLED:
					NEXT_IF(TASK_SETTLED, op_task_settled(code + pc, frame, fn, record.line));
				case Op::AWAIT_TASK: {
					bool done = false;
					if (!op_await_task(code + pc, frame, p_async, p_start, pc, done, fn, record.line)) {
						return false;
					}
					if (done) {
						return true;
					}
					frame = p_async ? p_async->data : frame;
					NEXT(AWAIT_TASK);
				}
				case Op::AWAIT_SIGNAL:
					return op_await_signal(code + pc, p_async, p_start, pc, fn, record.line);
				case Op::RETURN:
					// A coroutine on the frame stack that is being cancelled drops its result (spec §9.3).
					if (p_result && !(p_start && cancelling(p_async))) {
						copy_value(types[fn.result.type], p_result, frame + code[pc + 1]);
					}
					return true;
				case Op::RETURN_VOID:
				case Op::COUNT: // None in a verified module.
					return true;
			}
		}
#undef I64
#undef U64
#undef F64
#undef STR
#undef WRAP
#undef SELF_ALIVE
#undef PLACE
#undef NEXT
#undef NEXT_IF
#undef NEXT_CALL_IF
	}
};

} // namespace

InstanceStorage::InstanceStorage(const ClassHandle &p_image, uint64_t p_owner_id) :
		image(p_image), members(static_cast<uint8_t *>(::operator new(p_image->members_layout.size))), owner_id(p_owner_id) {
	image->members_layout.construct(members);
#ifdef DEBUG_ENABLED
	if (!call_stack.empty()) {
		made = here();
	}
#endif
}

InstanceStorage::~InstanceStorage() {
	image->members_layout.destroy(members);
	::operator delete(members);
}

void CoroutineTask::_bind_methods() {
	ClassDB::bind_method(D_METHOD("cancel"), &CoroutineTask::cancel);
	ADD_SIGNAL(MethodInfo("completed", PropertyInfo(Variant::NIL, "result", PROPERTY_HINT_NONE, "", PROPERTY_USAGE_NIL_IS_VARIANT)));
	ADD_SIGNAL(MethodInfo("cancelled", PropertyInfo(Variant::INT, "reason"))); // Spec §9.8.
}

void CoroutineTask::_notification(int p_what) {
	// Before the engine frees it, while object() can still find it gone by
	// its count of references.
	if (p_what == NOTIFICATION_PREDELETE && task) {
		std::lock_guard<std::mutex> lock(task->links_mutex);
		if (task->engine_object == this) {
			task->engine_object = nullptr;
		}
	}
}

void CoroutineTask::cancel() {
	if (task) {
		task->cancel();
	}
}

TaskRef task_of(const Variant &p_value) {
	const CoroutineTask *object = type_of(p_value) == Variant::OBJECT ? Object::cast_to<CoroutineTask>(p_value.get_validated_object()) : nullptr;
	return object ? object->task : TaskRef();
}

TaskState::TaskState() = default;
TaskState::~TaskState() = default;

Ref<CoroutineTask> TaskState::object() {
	Ref<CoroutineTask> found;
	std::lock_guard<std::mutex> lock(links_mutex);
	if (engine_object) {
		found.reference_ptr(engine_object); // None once its count is 0.
	}
	if (found.is_null()) {
		found.instantiate();
		found->task = TaskRef(this);
		engine_object = found.ptr();
		if (!ended()) {
			held = found;
		}
	}
	return found;
}

uint64_t TaskState::on_end(std::function<void()> p_ended) {
	std::lock_guard<std::mutex> lock(links_mutex);
	if (ended()) {
		return 0;
	}
	waiters.emplace_back(++next_waiter, std::move(p_ended));
	return next_waiter;
}

void TaskState::forget(uint64_t p_waiter) {
	std::lock_guard<std::mutex> lock(links_mutex);
	waiters.erase(std::remove_if(waiters.begin(), waiters.end(), [&](const auto &p_entry) { return p_entry.first == p_waiter; }), waiters.end());
}

void TaskState::finish(State p_state, const Variant &p_result) {
	const TaskRef keep(this);
	TaskRef child;
	std::vector<TaskRef> owned;
	{
		std::lock_guard<std::recursive_mutex> lock(mutex);
		if (ended()) {
			return;
		}
		result = p_state == State::Finished ? p_result : Variant();
		state = p_state;
		unlist_task(this);
		if (continuation) {
			const auto frame = std::move(continuation);
			frame->disconnect();
			child = std::move(frame->child);
			if (frame->data) {
				uint8_t *data = frame->data;
				frame->data = nullptr;
				frame->image->frames[frame->function].destroy(data);
				::operator delete(data);
			}
		}
		if (const std::shared_ptr<TaskJoin> stopped = std::move(join)) {
			owned = stopped->stop();
		}
	}
	// Cancelled as its owner is freed, it leaves the tasks it owns running, as
	// GDScript does; those on the same owner are cancelled with it (spec §9.3).
	if (p_state == State::Cancelled && owner_freed) {
		child = TaskRef();
		owned.clear();
	}
	if (p_state == State::Cancelled && child) {
		child->cancel();
	}
	for (const TaskRef &member : owned) {
		member->cancel();
	}
	// The state says ended before these are taken, so no waiter comes after.
	std::vector<std::pair<uint64_t, std::function<void()>>> ended;
	Ref<CoroutineTask> seen;
	{
		std::lock_guard<std::mutex> lock(links_mutex);
		ended.swap(waiters);
		seen = held;
		held.unref();
	}
	static const StringName cancelled_name("cancelled");
	static const StringName completed_name("completed");
	if (seen.is_valid() && p_state == State::Cancelled) {
		seen->emit_signal(cancelled_name, cancel_reason());
	}
	for (const auto &waiter : ended) {
		waiter.second();
	}
	if (seen.is_valid()) {
		seen->emit_signal(completed_name, result);
	}
}

void TaskState::cancel() {
	{
		std::lock_guard<std::recursive_mutex> lock(mutex);
		if (ended()) {
			return;
		}
		cancel_requested = true;
		if (state != State::Suspended) {
			return; // A running coroutine ends itself once it stops.
		}
	}
	finish(State::Cancelled);
}
void TaskState::cancel_owner() {
	{
		std::lock_guard<std::recursive_mutex> lock(mutex);
		if (ended()) {
			return;
		}
		owner_freed = true;
		owner_freed_frame = task_frame.load();
	}
	cancel();
}

void CoroutineFrame::disconnect() {
	++generation;
	lost_object = 0;
	signalled = TaskRef();
	if (!waits) {
		return;
	}
	waits = false;
	if (waited_task) {
		// A wait for a task holds nothing of the engine.
		waited_task->forget(waiter);
		waiter = 0;
		waited_task = TaskRef();
		return;
	}
	if (connected && waiting.get_object() && waiting.is_connected(callback)) {
		waiting.disconnect(callback);
	}
	connected = false;
	if (!script_changed.is_null() && script_changed.get_object() && script_changed.is_connected(changed_callback)) {
		script_changed.disconnect(changed_callback);
	}
	object_watch::unwatch(watch);
	watch = {};
	waiting = Signal();
	callback = Callable();
	script_changed = Signal();
	changed_callback = Callable();
	held_state = Variant();
}

void CoroutineFrame::report_error(const String &p_message) {
	const auto &fn = image->module.functions[function];
	const bool already_running = !call_stack.empty() && call_stack.back().frame == data;
	if (!already_running) {
		if (call_stack.capacity() < MAX_CALL_DEPTH + 1) {
			call_stack.reserve(MAX_CALL_DEPTH + 1);
		}
		call_stack.push_back({ image.get(), context.self_image.get(), &fn, data, context.storage.get(), line });
	}
	vm::report_error(*image, fn.name.c_str(), line, p_message);
	if (!already_running) {
		call_stack.pop_back();
	}
}

static String awaited_object_freed(uint64_t p_object) {
	return vformat("The awaited object %d was freed or lost its script.", int64_t(p_object)) + vm::freed_site(p_object);
}

bool CoroutineFrame::await_task(const TaskRef &p_task) {
	if (p_task->state == TaskState::State::Finished) {
		child = TaskRef();
		return receive(p_task->result, p_task->result_shape);
	}
	if (p_task->state == TaskState::State::Failed) {
		return false;
	}
	if (p_task->owner_freed) {
		const uint64_t id = p_task->owner_id;
		if (p_task->owner_freed_frame != task_frame.load()) {
			report_error(awaited_object_freed(id));
			return false;
		}
		child = TaskRef();
		lose(id);
		task->state = TaskState::State::Suspended;
		return true;
	}
	if (p_task->state == TaskState::State::Cancelled) {
		report_error("The awaited task was cancelled.");
		return false;
	}
	if (!fast_paths.lazy_tasks) {
		// As the engine awaits it (spec §9.8), to look at it again once it ends.
		if (!suspend(Signal(p_task->object().ptr(), "completed"), destination, 0)) {
			return false;
		}
		signalled = p_task;
		return true;
	}
	// The callback waits for this task's lock, which the caller holds, so it
	// finds the wait set up.
	const uint64_t ticket = ++generation;
	const std::weak_ptr<CoroutineFrame> weak = shared_from_this();
	const uint64_t id = p_task->on_end([weak, ticket] {
		if (const auto frame = weak.lock()) {
			frame->complete_wait(ticket, Variant());
		}
	});
	if (!id) {
		return await_task(p_task); // Ended meanwhile on another thread.
	}
	waits = true;
	waiter = id;
	waited_task = p_task;
	task->state = TaskState::State::Suspended;
	return true;
}

bool CoroutineFrame::receive(const Variant &p_value, const OptionShape &p_shape) {
	String mismatch;
	if (receive_value(*image, image->module.functions[function], data, destination, p_value, mismatch, p_shape)) {
		return true;
	}
	if (!mismatch.is_empty()) {
		report_error("Await result: " + mismatch);
	}
	return false;
}

bool CoroutineFrame::suspend(const Signal &p_signal, uint32_t p_dst, uint64_t p_watch, bool p_script) {
	waits = true;
	destination = p_dst;
	waiting = p_signal;
	task->state = TaskState::State::Suspended;
	const uint64_t ticket = ++generation;
	const std::weak_ptr<CoroutineFrame> weak = shared_from_this();
	const std::function<void(const Variant &)> resume = [weak, ticket](const Variant &value) {
		if (const auto frame = weak.lock()) {
			frame->complete_wait(ticket, value);
		}
	};
	callback = Callable(memnew(ResumeCallable(resume)));
	if (!gdextension_interface::object_get_instance_from_id(uint64_t(waiting.get_object_id()))) {
		lose(p_watch);
		return true;
	}
	if (waiting.connect(callback, Object::CONNECT_ONE_SHOT) != OK) {
		return false;
	}
	connected = true;
	if (p_watch) {
		const GDExtensionObjectPtr watched = gdextension_interface::object_get_instance_from_id(p_watch);
		if (!watched) {
			lose(p_watch);
		} else {
			watch = object_watch::watch(watched, [weak, ticket](uint64_t id) {
				if (const auto frame = weak.lock(); frame && frame->generation == ticket) {
					frame->lose(id);
				}
			});
			if (p_script) {
				script_changed = Signal(ObjectDB::get_instance(ObjectID(p_watch)), "script_changed");
				const std::function<void(const Variant &)> changed = [weak, ticket, p_watch](const Variant &) {
					if (const auto frame = weak.lock(); frame && frame->generation == ticket) {
						frame->lose(p_watch);
					}
				};
				changed_callback = Callable(memnew(ResumeCallable(changed)));
				script_changed.connect(changed_callback);
			}
		}
	}
	return true;
}

void CoroutineFrame::lose(uint64_t p_object) {
	awaited_freed = true;
	lost_object = p_object;
	decide_later(task);
}

void CoroutineFrame::complete_wait(uint64_t p_generation, const Variant &p_value) {
	// The frame keeps its task.
	const auto keep_frame = shared_from_this();
	bool failed = false;
	{
		std::lock_guard<std::recursive_mutex> lock(task->mutex);
		if (p_generation != generation || task->ended() || awaited_freed) {
			return;
		}
		connected = false; // The engine has dropped the one-shot connection.
		const TaskRef completed = waited_task ? waited_task : signalled;
		disconnect();
		child = TaskRef();
		if (image && completed) {
			failed = !await_task(completed);
			if (!failed && awaited_freed) {
				return;
			}
		} else if (image) {
			failed = !receive(p_value);
		}
	}
	if (!image) {
		task->finish(TaskState::State::Finished, p_value); // A task of a signal.
		return;
	}
	if (failed) {
		task->finish(TaskState::State::Failed);
		return;
	}
	resume();
}

void CoroutineFrame::resume() {
	// The frame keeps its task.
	const auto keep_frame = shared_from_this();
	TaskState::State ends = TaskState::State::Running;
	Variant value;
	{
		std::lock_guard<std::recursive_mutex> lock(task->mutex);
		if (task->ended()) {
			return; // Cancelled on another thread meanwhile.
		}
		if (task->cancel_requested) {
			ends = TaskState::State::Cancelled;
		} else {
			task->state = TaskState::State::Running;
			ValueBuffer result(image->types[image->module.functions[function].result.type]);
			if (!let_go_of_self.empty()) {
				SlotLayout::hold_again(data, Variant(context.owner), let_go_of_self);
				let_go_of_self.clear();
			}
			ends = stopped(Execution(*image, context, debugger::is_active()).run(function, data, result.data, this), result.data, value);
		}
	}
	if (ends != TaskState::State::Running) {
		task->finish(ends, value);
	}
}

TaskState::State CoroutineFrame::stopped(bool p_ok, const uint8_t *p_result, Variant &r_value) {
	// A program error wins over a pending cancel() (spec §9.3). Stopping at an
	// await for the cancellation is no error.
	if (!p_ok) {
		return TaskState::State::Failed;
	}
	if (task->cancel_requested) {
		return TaskState::State::Cancelled;
	}
	if (task->state == TaskState::State::Running) {
		if (p_result) {
			const TypeImage &type = image->types[image->module.functions[function].result.type];
			r_value = outward_variant(type, p_result);
			task->result_shape = option_shape(type);
		}
		return TaskState::State::Finished;
	}
	if (context.storage && context.owner) {
		// A suspended coroutine does not keep self alive (spec §9.4). It is
		// cancelled if self goes meanwhile (§9.7), so self is there again when
		// it resumes.
		image->frames[function].let_go(data, instance_id(context.owner), let_go_of_self);
	}
	return TaskState::State::Running;
}

TaskRef TaskJoin::make(Kind p_kind, const std::vector<TaskRef> &p_members, const std::vector<bool> &p_owned, const TypeImage &p_result, const InstanceContext &p_context, const ClassHandle &p_image, const bytecode::Function &p_function, int p_line) {
	const TaskRef task = new_task(p_context, p_result.result_key);
	const auto join = std::make_shared<TaskJoin>();
	join->kind = p_kind;
	join->task = task;
	join->context = p_context;
	join->image = p_image;
	join->result_type = &p_result;
	join->function = p_function.name;
	join->line = p_line;
	join->members = p_members;
	join->owned = p_owned;
	join->seen.assign(p_members.size(), false);
	task->join = join;
	if (list_task(task)) {
		task->finish(TaskState::State::Cancelled);
		return task;
	}
	join->start();
	return task;
}

void TaskJoin::start() {
	{
		std::lock_guard<std::recursive_mutex> lock(task->mutex);
		task->state = TaskState::State::Suspended;
		const uint64_t ticket = ++generation;
		const std::weak_ptr<TaskJoin> weak = shared_from_this();
		for (size_t i = 0; i < members.size(); i++) {
			waiters.push_back(members[i]->on_end([weak, ticket, i] {
				if (const auto join = weak.lock(); join && join->generation == ticket) {
					join->member_ended(i);
				}
			}));
		}
	}
	// Those that ended already; Task.all() of none has none to wait for.
	for (size_t i = 0; i < members.size(); i++) {
		if (members[i]->ended()) {
			member_ended(i);
		}
	}
	if (members.empty()) {
		task->finish(TaskState::State::Finished);
	}
}

void TaskJoin::member_ended(size_t p_member) {
	const auto keep = shared_from_this();
	const TaskRef own = task;
	TaskState::State ends = TaskState::State::Finished;
	Variant value;
	{
		std::lock_guard<std::recursive_mutex> lock(own->mutex);
		const TaskRef &member = members[p_member];
		if (own->ended() || seen[p_member] || !member->ended()) {
			return;
		}
		seen[p_member] = true;
		if (member->state == TaskState::State::Failed) {
			ends = TaskState::State::Failed;
		} else if (member->state == TaskState::State::Finished) {
			if (kind == Kind::Settled) {
				value = finished_value(*member.get());
			} else if (kind == Kind::Any) {
				value = int64_t(p_member);
			} else if (++finished < members.size()) {
				return;
			}
		} else if (member->owner_freed && member->owner_freed_frame == task_frame.load()) {
			awaited_freed = true;
			freed_member = p_member;
			decide_later(own);
			return;
		} else if (kind == Kind::Settled) {
			value = cancelled(*member.get());
		} else {
			// As awaiting it would be (spec §9.2).
			report_error(member->owner_freed ? awaited_object_freed(member->owner_id) : String("The awaited task was cancelled."));
			ends = TaskState::State::Failed;
		}
	}
	own->finish(ends, value);
}

void TaskJoin::report_error(const String &p_message) const {
	vm::report_error(*image, function.c_str(), line, p_message);
}

// Finished(v), as Settled[T] holds it (spec §9.2): in a box when T has more
// Options than the type that v was made from, which encoding it would lose
// (§3.14).
Variant TaskJoin::finished_value(const TaskState &p_member) const {
	const bool holds = result_type->enum_declared[0].second;
	const FieldImage &field = result_type->fields[1];
	if (holds && adds_options(p_member.result_shape, option_shape(*field.type))) {
		ValueBuffer settled(*result_type);
		String mismatch;
		if (entry_check_as(*field.type, p_member.result, p_member.result_shape, settled.data + field.offset, mismatch)) {
			return make_box(*result_type, settled.data, false);
		}
	}
	return encode_variant(*result_type, 0, holds ? std::vector<Variant>{ p_member.result } : std::vector<Variant>());
}

// Cancelled(reason), as Settled[T] holds it (spec §9.2).
Variant TaskJoin::cancelled(const TaskState &p_member) const {
	return encode_variant(*result_type, 1, { p_member.cancel_reason() });
}

// Lets go of the members, and gives those it owns that run on, to cancel.
std::vector<TaskRef> TaskJoin::stop() {
	++generation;
	std::vector<TaskRef> running;
	for (size_t i = 0; i < members.size(); i++) {
		if (i < waiters.size()) {
			members[i]->forget(waiters[i]);
		}
		if (owned[i] && !members[i]->ended()) {
			running.push_back(members[i]);
		}
	}
	return running;
}

namespace tasks {
void cancel_owner(const std::shared_ptr<InstanceStorage> &p_storage) {
	p_storage->coroutines_cancelled = true;
	for (const auto &task : listed_tasks(p_storage->tasks, &TaskState::among_owners)) {
		task->cancel_owner();
	}
}
void frame() {
	++task_frame;
	std::vector<TaskRef> tasks;
	{
		std::lock_guard<std::mutex> lock(tasks_mutex);
		tasks.swap(undecided);
	}
	// In the order they started, as their errors are reported.
	std::sort(tasks.begin(), tasks.end(), [](const TaskRef &p_a, const TaskRef &p_b) { return p_a->serial < p_b->serial; });
	for (const auto &task : tasks) {
		// A task locked on another thread may be running there, and waiting for
		// it could deadlock; a later frame looks again.
		std::unique_lock<std::recursive_mutex> lock(task->mutex, std::try_to_lock);
		if (!lock.owns_lock()) {
			decide_later(task);
			continue;
		}
		if (const auto join = task->join; join && join->awaited_freed && !task->ended()) {
			const bool owner_gone = join->context.storage && join->context.storage->coroutines_cancelled;
			const TaskState &member = *join->members[join->freed_member].get();
			const bool settled = join->kind == TaskJoin::Kind::Settled;
			const Variant value = owner_gone || !settled ? Variant() : join->cancelled(member);
			if (!owner_gone && !settled) {
				join->report_error(awaited_object_freed(member.owner_id));
			}
			lock.unlock();
			if (owner_gone) {
				task->cancel_owner();
			} else {
				task->finish(settled ? TaskState::State::Finished : TaskState::State::Failed, value);
			}
			continue;
		}
		const auto frame = task->continuation;
		if (!frame || !frame->awaited_freed || task->ended()) {
			continue;
		}
		if (frame->context.storage && frame->context.storage->coroutines_cancelled) {
			lock.unlock();
			task->cancel_owner();
		} else if (!frame->image) {
			task->source_freed = true; // A task of a signal (spec §9.2).
			lock.unlock();
			task->cancel();
		} else {
			frame->report_error(awaited_object_freed(frame->lost_object));
			lock.unlock();
			task->finish(TaskState::State::Failed);
		}
	}
}
void clear() {
	const std::vector<TaskRef> listed = listed_tasks(all_tasks, &TaskState::among_all);
	// Each lets go of what it awaits first, so that none wakes to report the
	// cancelled task it awaited.
	for (const auto &task : listed) {
		std::lock_guard<std::recursive_mutex> lock(task->mutex);
		if (task->continuation) {
			task->continuation->disconnect();
		}
		if (task->join) {
			task->join->stop();
		}
	}
	for (const auto &task : listed) {
		task->cancel();
	}
	std::vector<TaskRef> decided;
	std::lock_guard<std::mutex> lock(tasks_mutex);
	decided.swap(undecided); // Let go of after the lock, which their freeing may take.
}
} // namespace tasks

namespace vm {

#ifdef DEBUG_ENABLED
void (*entering)(const ClassImage &p_class, uint32_t p_function) = nullptr;
#endif

CallBridge *take_call_bridge(const Variant &p_result) {
	if (!call_stack.empty()) {
		CallBridge *&bridge = call_stack.back().bridge;
		if (bridge && &bridge->result == &p_result) {
			return std::exchange(bridge, nullptr);
		}
	}
	return nullptr;
}

Variant invoke_engine(ClassHandle p_image, int p_function, InstanceContext p_context, const Variant **p_args, int64_t p_argc, GDExtensionCallError &r_error, bool *r_failed, const uint8_t *p_captures, CallBridge *p_bridge, const uint8_t *p_bound_self) {
	if (!p_context.self_image) {
		p_context.self_image = p_image;
	}
	Variant result;
	r_error.error = GDEXTENSION_CALL_OK;
	VariantArgs args{ p_args, p_argc, result, r_error, p_bridge && p_bridge->task, p_bridge };
	CallRequest request{ *p_image, p_function, p_context, p_bridge ? CallBoundary::ScriptChain : CallBoundary::EngineEntry, p_captures, p_bound_self, nullptr, &args };
	const bool ran = invoke(request);
	if (r_failed) {
		*r_failed = !ran && r_error.error == GDEXTENSION_CALL_OK;
	}
	if (p_bridge) {
		p_bridge->failed = !ran && r_error.error == GDEXTENSION_CALL_OK;
	}
	return result;
}

// Finish binding before entering the callee. Its temporaries would otherwise
// stay on the native stack for all 1024 levels (spec §8.1).
template <bool Slots>
PETRICHOR_NOINLINE bool CallRequest::bind(const ClassImage &p_image, int p_index, uint8_t *p_frame, size_t p_argc) const {
	const bytecode::Function &fn = p_image.module.functions[p_index];
	const uint32_t *op = Slots ? slots->instruction : nullptr;
	const auto copy = [&](size_t i, const TypeImage &p_type, uint8_t *dst) {
		if (!Slots || !slots->copies(slots->caller.image.types[op[5 + 2 * i]], p_type)) {
			return false;
		}
		const uint8_t *source = slots->frame + op[6 + 2 * i];
		if (is_scalar(p_type.storage)) {
			std::memcpy(dst, source, sizeof(uint64_t));
		} else {
			copy_value(p_type, dst, source);
		}
		return true;
	};
	const auto argument = [&](size_t i) {
		return Slots ? to_variant(slots->caller.image.types[op[5 + 2 * i]], slots->frame + op[6 + 2 * i]) : *variants->values[i];
	};
	const auto assign = [&](size_t i, const TypeImage &p_type, uint8_t *dst, String &r_error) {
		const TypeImage *from = nullptr;
		const uint8_t *source = nullptr;
		if (Slots) {
			from = &slots->caller.image.types[op[5 + 2 * i]];
			source = slots->frame + op[6 + 2 * i];
		} else if (!variants->bridge || !variants->bridge->argument(variants->values[i], from, source)) {
			return entry_check(p_type, *variants->values[i], dst, r_error);
		}
		return assign_value(*from, source, p_type, dst, r_error);
	};
	const size_t bound = bound_self ? 1 : 0;
	if (fn.given != bytecode::NO_SLOT) {
		*reinterpret_cast<int64_t *>(p_frame + fn.given) = int64_t(p_argc + bound);
	}
	const size_t given = fn.params.size() - fn.captures;
	const size_t fixed = fn.fixed_params();
	const uint8_t *capture = captures;
	for (size_t i = 0; i < fn.params.size(); i++) {
		uint8_t *slot = p_frame + fn.params[i].offset;
		const TypeImage &type = p_image.types[fn.params[i].type];
		const size_t arg = i - bound;
		if (i < bound) {
			copy_value(type, slot, bound_self);
		} else if (i >= given) {
			copy_value(type, slot, capture);
			capture += type.size;
		} else if (i != fixed && arg >= p_argc) {
			// The callee computes it over the default, as the verifier takes
			// every parameter to be written (bytecode::starts_dead()).
			construct_value(type, slot);
		} else if (i == fixed || !copy(arg, type, slot)) {
			String error;
			const auto rest_argument = [&](size_t p_rest) { return argument(arg + p_rest); };
			const auto rest_assign = [&](size_t p_rest, const TypeImage &p_item, uint8_t *p_element, String &r_error) { return assign(arg + p_rest, p_item, p_element, r_error); };
			const bool ok = i == fixed ? fill_rest(type, slot, p_argc > arg ? p_argc - arg : 0, rest_argument, rest_assign, error) : assign(arg, type, slot, error);
			if (ok) {
				continue;
			}
			if (!error.is_empty()) {
				if (Slots && boundary == CallBoundary::ScriptChain) {
					return slots->caller.fail(slots->function, slots->line, vformat("Argument \"%s\" of %s(): %s.", to_godot(fn.params[i].name), p_image.function_names[p_index], error));
				}
				report_argument(p_image, fn, i, error);
			}
			return false;
		}
	}
	return true;
}

template <bool Slots>
PETRICHOR_NOINLINE bool invoke_with_args(CallRequest &p_request) {
	const ClassImage::FunctionOrigin &origin = p_request.lookup.function_origins[p_request.function];
	const int index = origin.index >= 0 ? origin.index : p_request.function;
	const ClassImage &image = origin.index >= 0 ? p_request.lookup.file->at(origin.owner) : p_request.lookup;
	const bytecode::Function &function = image.module.functions[index];
	const InstanceContext &context = p_request.context;
	const SlotArgs *slots = Slots ? p_request.slots : nullptr;
	VariantArgs *variants = Slots ? nullptr : p_request.variants;
	const uint32_t *op = Slots ? slots->instruction : nullptr;
	const size_t argc = Slots ? size_t(op[4]) : size_t(variants->count);
	const TypeImage &returns = image.types[function.result.type];
	const uint32_t dst = Slots ? op[2] : NO_SLOT;
	uint8_t *destination = dst != NO_SLOT ? slots->frame + dst : nullptr;
	const auto failed = [&]() {
		if (!Slots) {
			variants->result = default_variant(returns);
		} else if (destination && p_request.boundary == CallBoundary::EngineEntry) {
			from_variant(slots->result, default_variant(returns), destination, false);
		}
		return false;
	};
	const bool abstract = function.is_abstract;
	const bool missing_receiver = !function.is_static && !function.is_lambda && !context.storage && !p_request.bound_self;
	if (abstract || missing_receiver || (image.module.declarations_only && index != image.module.reflected_function)) {
		String message;
		if (abstract) {
			message = vformat("%s() is abstract, and this object's class does not implement it. Build the project again.", image.function_names[index]);
		} else if (missing_receiver) {
			message = "An instance method needs a receiver. Build the project again.";
		} else {
			message = vformat("%s was only described for the editor; it runs once the project is built.", class_label(image));
		}
		if (Slots) {
			slots->caller.fail(slots->function, slots->line, message);
			return failed();
		}
		ERR_PRINT(message);
		variants->error.error = GDEXTENSION_CALL_ERROR_INVALID_METHOD;
		return false;
	}
	const size_t bound = p_request.bound_self ? 1 : 0;
	if (!function.takes(argc + bound)) {
		if (Slots) {
			slots->caller.fail_cstr(slots->function, slots->line, "Override argument count changed. Rebuild the project.");
			return failed();
		}
		const size_t fixed = function.fixed_params() - bound;
		variants->error.error = argc > fixed ? GDEXTENSION_CALL_ERROR_TOO_MANY_ARGUMENTS : GDEXTENSION_CALL_ERROR_TOO_FEW_ARGUMENTS;
		variants->error.expected = int32_t(argc > fixed ? fixed : fixed - function.defaults.size());
		return false;
	}

	Frame frame(Slots ? slots->caller.frames : frame_stack, image.frames[index]);
	if (!p_request.bind<Slots>(image, index, frame.data, argc)) {
		return failed();
	}
	// The functions that compute constants do not stop in the debugger: GDScript
	// stores a constant's value as it compiles, and runs none of its lines
	// (modules/gdscript/gdscript_compiler.cpp:2930-2935; 6b1d992).
	const bool debugging = Slots ? slots->caller.debugging : debugger::is_active() && index != image.module.constants_function && index != image.module.waiting_function;
	const bool direct = Slots && (!destination || slots->copies(returns, slots->result));
	std::optional<ValueBuffer> buffer;
	if (function.is_async) {
		const bool method = Slots && Op(op[0]) != Op::CALL_VALUE;
		const uint32_t *next = method && destination ? op + bytecode::call_length(op) : nullptr;
		const bool awaited = next && Op(next[0]) == Op::AWAIT_TASK && next[2] == dst && next[3] && direct;
		const std::string &key = !Slots ? returns.result_key : (method ? slots->result.result_key : slots->result.check.task_result);
		uint8_t *into = nullptr;
		if (awaited) {
			into = next[1] == NO_SLOT ? nullptr : slots->frame + next[1];
		} else if (!Slots || destination) {
			into = buffer.emplace(returns).data;
		}
		TaskRef task = Execution(image, context, debugging, Slots ? &slots->caller : nullptr).start_coroutine(index, frame, into, key);
		if (!task && awaited) {
			task_at(destination) = TaskRef();
			slots->caller.returned_at_once = true;
		} else if (!task && !Slots && !variants->task) {
			variants->result = outward_variant(returns, into);
		} else if (destination || !Slots) {
			if (!task) {
				task = ended_task(context, key, TaskState::State::Finished, outward_variant(returns, into), option_shape(returns));
			}
			if (destination) {
				task_at(destination) = std::move(task);
			} else if (variants->task) {
				variants->result = task->object();
			} else {
				variants->result = task->ended() ? task->result : Variant(Signal(task->object().ptr(), "completed"));
				return task->state != TaskState::State::Failed;
			}
		}
		return true;
	}
	uint8_t *into = direct ? destination : buffer.emplace(returns).data;
	const bool here = Slots && &slots->caller.image == &image && &slots->caller.context == &context;
	const bool ran = here ? slots->caller.run(index, frame.data, into) : Execution(image, context, debugging, Slots ? &slots->caller : nullptr).run(index, frame.data, into);
	if (!ran) {
		return failed();
	}
	if (!Slots) {
		CallBridge *bridge = variants->bridge;
		String mismatch;
		if (bridge && bridge->destination) {
			bridge->delivered = assign_value(returns, into, *bridge->result_type, bridge->destination, mismatch);
		}
		if (!bridge || !bridge->delivered) {
			variants->result = outward_variant(returns, into);
		}
	} else if (!direct) {
		String mismatch;
		if (!assign_value(returns, into, slots->result, destination, mismatch)) {
			if (!mismatch.is_empty()) {
				slots->caller.fail(slots->function, slots->line, vformat("Result of %s(): %s.", image.function_names[index], mismatch));
			}
			return failed();
		}
	}
	return true;
}

bool run_initializers(const ClassImage &p_class, const InstanceContext &p_context, bool p_ready) {
	const ClassImage *base = p_class.base_ptr();
	if (base && !run_initializers(*base, p_context, p_ready)) {
		return false;
	}
	const int index = p_ready ? p_class.module.ready_function : p_class.module.init_function;
	if (index < 0) {
		return true;
	}
	GDExtensionCallError error;
	bool failed = false;
	invoke_engine(p_class.self_handle(), index, p_context, nullptr, 0, error, &failed);
	return !failed && error.error == GDEXTENSION_CALL_OK;
}

const std::vector<StackFrame> &stack() {
	return call_stack;
}

void record_free(uint64_t p_object, bool p_queued) {
#ifdef DEBUG_ENABLED
	if (call_stack.empty()) {
		return;
	}
	// Before the hold, as a reader may hold the list while it waits for it.
	const Site site = here();
	ThreadRecords &records = own_records();
	if (const Holding holding{ records, false }) {
		records.frees[records.freed++ % ThreadRecords::FREES] = { p_object, site, p_queued };
	}
#endif
}

String freed_site(uint64_t p_object) {
#ifdef DEBUG_ENABLED
	std::lock_guard<std::mutex> guard(all_records_lock);
	for (ThreadRecords *records : all_records) {
		const Holding holding(*records, true);
		for (size_t i = 1; i <= std::min(records->freed, ThreadRecords::FREES); i++) {
			const Freed &freed = records->frees[(records->freed - i) % ThreadRecords::FREES];
			if (freed.object == p_object) {
				const Site &site = freed.site;
				return vformat(freed.queued ? " queue_free() was called on it at %s:%d in function '%s'." : " It was freed at %s:%d in function '%s'.", site.names->path, site.line, site.names->functions[site.function]);
			}
		}
	}
#endif
	return String();
}

void report_leaks(std::vector<std::pair<String, Site>> p_instances) {
#ifdef DEBUG_ENABLED
	std::map<String, int64_t> places;
	int64_t total = 0;
	const auto count = [&](const String &p_class, const Site &p_site) {
		places[p_site.names ? vformat("%s, made at %s:%d in %s()", p_class, p_site.names->path, p_site.line, p_site.names->functions[p_site.function]) : vformat("%s, made outside this language", p_class)]++;
		total++;
	};
	{
		std::lock_guard<std::mutex> guard(all_records_lock);
		for (const auto &[made, site] : p_instances) {
			count(made, site);
		}
		for (ThreadRecords *records : all_records) {
			const Holding holding(*records, true);
			for (const Made &made : records->made) {
				StringName name;
				const GDExtensionObjectPtr object = gdextension_interface::object_get_instance_from_id(made.object);
				if (object && gdextension_interface::object_get_class_name(object, gdextension_interface::library, name._native_ptr())) {
					count(name, made.site);
				}
			}
			records->made = {};
		}
		// The names go while the engine can still free them; nothing records
		// after this.
		for (SiteNames *names : all_site_names) {
			delete names;
		}
		all_site_names.clear();
	}
	if (places.empty()) {
		return;
	}
	std::vector<std::pair<int64_t, String>> counted;
	for (const auto &[place, made] : places) {
		counted.emplace_back(-made, place);
	}
	std::sort(counted.begin(), counted.end());
	const auto plural = [](int64_t p_count, const char *p_word) { return vformat(p_count == 1 ? "%d %s" : "%d %ss", p_count, p_word); };
	String message = plural(total, "object") + " of this language leaked at exit, at " + plural(int64_t(counted.size()), "place") + ":";
	const int64_t width = String::num_int64(-counted[0].first).length();
	for (size_t i = 0; i < std::min<size_t>(counted.size(), 5); i++) {
		message += "\n  " + String::num_int64(-counted[i].first).lpad(width) + " " + String::chr(0xD7) + " " + counted[i].second;
	}
	if (counted.size() > 5) {
		message += "\n  and " + plural(int64_t(counted.size() - 5), "more place");
	}
	// With no place, which the engine's printing at exit then leaves out
	// (core/error/error_macros.cpp:51-61, 110-114, ed1daf0).
	_err_print_error(nullptr, nullptr, 0, message, false, true);
#endif
}
namespace {

// The pub static variable of that name of the class or a base: the image of
// the class that declares it, and its index there.
ClassHandle pub_static(const ClassHandle &p_image, const StringName &p_name, int &r_index) {
	for (ClassHandle owner = p_image; owner; owner = owner->base_class_image()) {
		r_index = owner->find_static(p_name);
		if (r_index >= 0) {
			return owner->module.statics[r_index].is_pub ? owner : nullptr;
		}
	}
	return nullptr;
}

// Whether code may use the variable, reporting why not.
bool static_usable(const ClassImage &p_owner, int p_index) {
	String error;
	if (p_owner.statics->state.load(std::memory_order_acquire) == Statics::State::Initialized || static_ready(p_owner, uint32_t(p_index), error)) {
		return true;
	}
	const bytecode::Member &variable = p_owner.module.statics[p_index];
	report_error(p_owner, variable.name.c_str(), int(variable.line), error);
	return false;
}

// Of a variable that tracks whether it has been assigned, after its value.
uint64_t &assigned_mark(const ClassImage &p_image, const bytecode::Member &p_variable, uint8_t *p_slot) {
	return *reinterpret_cast<uint64_t *>(p_slot + p_image.types[p_variable.type].size);
}

} // namespace

bool get_static(const ClassHandle &p_image, const StringName &p_name, Variant &r_value) {
	int index = -1;
	const ClassHandle owner = pub_static(p_image, p_name, index);
	if (!owner) {
		return false;
	}
	use_class(*p_image);
	const bytecode::Member &variable = owner->module.statics[index];
	r_value = static_usable(*owner, index) ? read_variable(owner, variable, owner->statics->at(variable.offset), InstanceContext(), true) : default_variant(owner->types[variable.type]);
	return true;
}

bool set_static(const ClassHandle &p_image, const StringName &p_name, const Variant &p_value) {
	int index = -1;
	const ClassHandle owner = pub_static(p_image, p_name, index);
	if (!owner) {
		return false;
	}
	use_class(*p_image);
	const bytecode::Member &variable = owner->module.statics[index];
	if (static_usable(*owner, index)) {
		write_variable(owner, variable, owner->statics->at(variable.offset), InstanceContext(), true, p_value);
	}
	return true;
}

Variant read_variable(const ClassHandle &p_image, const bytecode::Member &p_variable, uint8_t *p_slot, const InstanceContext &p_context, bool p_accessors) {
	if (p_variable.getter >= 0 && p_accessors) {
		GDExtensionCallError error;
		return invoke_engine(p_image, p_variable.getter, p_context, nullptr, 0, error);
	}
	// Null until assigned (spec §6.2, §6.3), with no program error: the debugger's
	// inspector reads every property (scene/debugger/scene_debugger_object.cpp:85).
	if ((p_variable.must_assign || p_variable.is_late) && !assigned_mark(*p_image, p_variable, p_slot)) {
		return Variant();
	}
	return outward_variant(p_image->types[p_variable.type], p_slot);
}

void write_variable(const ClassHandle &p_image, const bytecode::Member &p_variable, uint8_t *p_slot, const InstanceContext &p_context, bool p_accessors, const Variant &p_value) {
	// None leaves an @late one not yet assigned so, as a scene that stores
	// none does (spec §6.3).
	if (p_variable.is_late && is_none(p_value) && !assigned_mark(*p_image, p_variable, p_slot)) {
		return;
	}
	// The scene, the inspector, Tween and other classes write through the
	// setter (spec §4.4), whose entry check takes the value.
	if (p_variable.setter >= 0 && p_accessors) {
		const Variant *args[] = { &p_value };
		GDExtensionCallError error;
		invoke_engine(p_image, p_variable.setter, p_context, args, 1, error);
		return;
	}
	String mismatch;
	const bool written = entry_write(p_image->types[p_variable.type], p_value, p_slot, mismatch);
	if (!mismatch.is_empty()) {
		report_error(*p_image, p_variable.name.c_str(), int(p_variable.line), vformat("\"%s\" was not written: %s.", to_godot(p_variable.name), mismatch));
	} else if (written && p_variable.tracks_assignment()) {
		assigned_mark(*p_image, p_variable, p_slot) = 1;
	}
}

void use_class(const ClassImage &p_image) {
	static const bool editor = Engine::get_singleton()->is_editor_hint();
	if (!editor || p_image.statics->state.load(std::memory_order_acquire) == Statics::State::Initialized) {
		return;
	}
	const ClassHandle top = file_class(p_image);
	if (std::find(initializing_files.begin(), initializing_files.end(), top->statics.get()) != initializing_files.end()) {
		return;
	}
	const Statics::State file_state = top->statics->state.load(std::memory_order_acquire);
	if (file_state == Statics::State::Uninitialized) {
		initialize_statics(top);
	} else if (file_state != Statics::State::Initializing && p_image.statics->state.load(std::memory_order_acquire) == Statics::State::Uninitialized) {
		// Its static variables started again after a change in the editor (spec
		// §12.6), and its file's did not.
		initialize_class(p_image.self_handle());
	}
}

bool initialize_statics(const ClassHandle &p_image) {
	const bool file = p_image->index == 0;
	if (file) {
		initializing_files.push_back(p_image->statics.get());
	}
	bool ok = initialize_class(p_image);
	for (ClassLocation child : p_image->children) {
		const ClassHandle inner = p_image->file->resolve(child);
		ok = initialize_statics(inner) && ok;
	}
	if (file) {
		initializing_files.pop_back();
	}
	return ok;
}

namespace {
// The errors the editor has printed, by file, as "line:message".
std::mutex reported_lock;
std::map<StringName, std::set<String>> reported;
} // namespace

void forget_errors(const StringName &p_file) {
	std::lock_guard<std::mutex> guard(reported_lock);
	reported.erase(p_file);
}

void report_error(const ClassImage &p_image, const char *p_function, int p_line, const String &p_message) {
	// A walk too deep in the chain this error ends needs no report of its
	// own, as when a value that failed to decode is described.
	walked_too_deep();
	// The debugger breaks while the stack is still intact (spec §12.5).
	debugger::error(p_message);
	String message = p_message;
	// The editor runs without the debugger, and its output panel shows no
	// stack of the engine's (editor/editor_log.cpp:54-71; ed1daf0): the error goes there
	// with the stack, once for its place and message until the script reloads,
	// as an error each frame would repeat until the editor fails (spec §12.6).
	static const bool editor = Engine::get_singleton()->is_editor_hint();
	if (editor) {
		{
			std::lock_guard<std::mutex> guard(reported_lock);
			if (!reported[p_image.source].insert(String::num_int64(p_line) + ":" + p_message).second) {
				return;
			}
		}
		for (auto frame = call_stack.rbegin(); frame != call_stack.rend(); ++frame) {
			message += vformat("\n    at %s:%d in %s()", frame->image->source, frame->line, to_godot(frame->function->name));
		}
	}
	const CharString description = message.utf8();
	const CharString file = String(p_image.source).utf8(); // An inner class's is its file's.
	godot::gdextension_interface::print_script_error(description.get_data(), p_function, file.get_data(), p_line, true);
}

bool check_parent(const ClassImage &p_image, Object *p_node) {
	const int32_t index = p_image.module.parent_class;
	const Node *node = Object::cast_to<Node>(p_node);
	Node *parent = node ? node->get_parent() : nullptr;
	if (index < 0 || (parent && p_image.fits_class(parent, uint32_t(index)))) {
		return true;
	}
	report_error(p_image, "@parent", int(p_image.module.parent_line), vformat("The parent: %s (@parent).", entry_mismatch(ValueType::Object, Variant(parent), class_check(p_image, uint32_t(index)))));
	return false;
}

} // namespace vm

} // namespace petrichor
