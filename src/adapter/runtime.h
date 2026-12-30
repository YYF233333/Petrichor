#pragma once

#include "adapter/exports.h"
#include "adapter/signal.h"
#include "adapter/text.h"
#include "exec/domain.h"
#include "exec/exec.h"
#include "library/value.h"

#include <godot_cpp/variant/callable.hpp>
#include <godot_cpp/variant/dictionary.hpp>
#include <godot_cpp/variant/string.hpp>
#include <godot_cpp/variant/string_name.hpp>
#include <godot_cpp/variant/variant.hpp>

#include <atomic>
#include <cstdint>
#include <deque>
#include <list>
#include <map>
#include <memory>
#include <mutex>
#include <optional>
#include <string>
#include <thread>
#include <unordered_map>
#include <unordered_set>
#include <variant>
#include <vector>

// The run time that Core-K programs meet in Godot: the storage families and
// requests (Σ③⑤) it binds for the executor, the host's entry into a program,
// and the tasks and their waits on engine signals (spec §5.3).

namespace petrichor {

namespace k = exec::k;

constexpr int64_t MAX_DEPTH = 1024; // §4.1.3 point 2.

// spec §5.3.3.
enum StopReason : uint64_t {
	REQUESTED = 0,
	OWNER_FREED = 1,
	AWAITED_FREED = 2,
};

// The declaration preserves all aliases. The execution layout keeps only the first name of each number.
const k::TypeDecl::Enum *enum_declaration(const exec::Image &p_image, const exec::TypeRecord &p_type);

struct Crossing;
struct PetInstance;
struct Property;
struct PreloadedValue;

struct TaskRecord;

struct OwnerState {
	std::map<uint64_t, TaskRecord *> children;
	std::map<uint64_t, TaskRecord *> stopped_children;
	bool closed = false;
	bool deferred = false; // The next to go was still on the stack, and whoever ends it queues the one behind it.
};

// Identity at the host boundary. Core-K lays out the two arms of Ctx.
struct Ctx {
	enum class Evaluation {
		NORMAL,
		CONSTANT, // Each reader of the constant tells of its error, and not the script that loads it (§3.6.3).
		METHOD_LIST,
	};
	k::ExecCtx kind = k::ExecCtx::SYNC;
	exec::Slot payload = 0;
	uint64_t delivery_root = 0;
	Evaluation evaluation = Evaluation::NORMAL;

	static Ctx sync(exec::Slot p_serial) { return { k::ExecCtx::SYNC, p_serial }; }
	static Ctx running(TaskRecord &p_task) { return { k::ExecCtx::RUN, exec::Slot(uintptr_t(&p_task)) }; }
	static Ctx read(const exec::TypeRecord &p_type, const exec::Slot *p_slots);
	void write(const exec::TypeRecord &p_type, exec::Slot *r_slots) const;
	TaskRecord *task() const { return kind == k::ExecCtx::RUN ? reinterpret_cast<TaskRecord *>(uintptr_t(payload)) : nullptr; }
	uint64_t id() const;
};

// A handle points here. Its count is independent of task ownership (§5.3.1).
struct TaskRecord {
	enum Kind { BODY,
		SIGNAL,
		TIMER,
		SETTLED,
		ALL,
		ANY } kind = BODY;
	std::unique_ptr<exec::Task> task;
	std::vector<std::shared_ptr<const PreloadedValue>> preloads;
	std::thread::id thread = std::this_thread::get_id(); // Another one only once Runtime::clear takes it over.
	std::string entry;
	const uint64_t id;
	const Ctx owner;
	const uint64_t owner_id;
	TaskRecord *owner_task = nullptr;
	uint64_t root = 0;
	uint64_t receiver = 0;
	std::vector<const exec::TypeRecord *> outputs; // Runtime::records owns these across image unloads.
	const exec::TypeRecord *conversion = nullptr;
	exec::Slot converter = 0;
	std::atomic<size_t> references{ 0 };
	TaskRecord *retain() {
		++references;
		return this;
	}
	void release() {
		if (!--references) {
			delete this;
		}
	}

	// Only the owner runs the frame. Seal under Runtime::mutex, read plan
	// from the running frame without the lock (§8.2.3).
	static constexpr uint64_t NONE = UINT64_MAX;
	std::atomic<uint64_t> plan{ NONE };
	enum Stage {
		RUNNING,
		PARKED,
		DECIDED,
		FINISHING,
		DRAINING,
		DONE,
	} stage = RUNNING;
	uint64_t ticket = 0;
	exec::Outcome outcome;

	TaskRecord *thread_prev = nullptr;
	TaskRecord *thread_next = nullptr;
	bool thread_linked = false;
	TaskRecord *recv_prev = nullptr;
	TaskRecord *recv_next = nullptr;
	bool recv_linked = false;
	bool deferred = false;

	OwnerState owned;
	struct Observer {
		uint64_t ticket;
		size_t index;
		size_t watch_slot;
	};
	std::list<Observer> observers;

	explicit TaskRecord(Ctx p_owner);
	~TaskRecord();
	bool closing() const { return stage != DONE && (plan != NONE || stage == FINISHING || stage == DRAINING); }
	bool belongs_to(Ctx p_ctx) const { return !root && owner_id == p_ctx.id(); }
};

class TaskRef {
	TaskRecord *value;

public:
	explicit TaskRef(TaskRecord *p_task) :
			value(p_task ? p_task->retain() : nullptr) {}
	TaskRef() : value(nullptr) {}
	TaskRef(const TaskRef &p_from) : TaskRef(p_from.value) {}
	TaskRef(TaskRef &&p_from) noexcept : value(p_from.value) { p_from.value = nullptr; }
	TaskRef &operator=(TaskRef p_from) {
		std::swap(value, p_from.value);
		return *this;
	}
	~TaskRef() {
		if (value) {
			value->release();
		}
	}
	TaskRecord *get() const { return value; }
	TaskRecord *operator->() const { return value; }
	TaskRecord &operator*() const { return *value; }
	explicit operator bool() const { return value; }
};

struct Retired {
	std::shared_ptr<const exec::Image> image;
	const exec::Class *cls = nullptr;
	std::unique_ptr<exec::Slot[]> members;
	std::vector<std::shared_ptr<ScriptConnection>> connections;
	std::vector<std::weak_ptr<ScriptConnection>> incoming;
	Batches batches;
	size_t next_incoming = 0;
	size_t next_connection = 0;
	const exec::Class *cur_cls = nullptr;
	size_t cur_member = 0;

	Retired(std::shared_ptr<const exec::Image> p_image, const exec::Class *p_cls, std::unique_ptr<exec::Slot[]> p_members, std::vector<std::shared_ptr<ScriptConnection>> p_connections, std::vector<std::weak_ptr<ScriptConnection>> p_incoming, Batches p_batches) :
			image(std::move(p_image)),
			cls(p_cls),
			members(std::move(p_members)),
			connections(std::move(p_connections)),
			incoming(std::move(p_incoming)),
			batches(std::move(p_batches)),
			cur_cls(p_cls),
			cur_member(p_cls ? p_cls->members.size() : 0) {}
};

// The arguments that the host can give to an entry, behind the Ctx and the owner, if it takes one.
// Each is a parameter of its own. Where a call can leave some out they are one parameter together, the
// Args[G] of the method as it is open to the host (spec §8.2.1 第 3 点), and the method that
// runs works out the others by its own defaults (§6.3.2 第 1 点).
struct Taken {
	size_t least = 0, most = 0; // Required and fixed parameter counts, both included.
	const exec::TypeRecord *rest = nullptr; // Element type of a variadic tail, or null.
	// Of the argument `p_index`, below `most` or in `rest`.
	const exec::TypeRecord &type(size_t p_index) const;

	// How they stand in the entry, for Runtime::call.
	const exec::EntryInfo *entry = nullptr;
	size_t before = 0; // How many parameters stand before them.
	const exec::TypeRecord *together = nullptr; // Args[G], with a case for each number of them, or null.
	const exec::TypeRecord *signature = nullptr; // The function signature granted to a callable.

	void join(const exec::TypeRecord *p_all);
};

class Runtime final : public exec::Host {
public:
	static Runtime &get();

	// The scripts of the game, which take from each other (PetScript::read_unit).
	exec::Domain &project();

	// The program's Σ is the one of src/ops/ops.txt, with this Godot's methods
	// and signals (exec::check_sigma).
	bool check_sigma(const exec::Image &p_image, std::string &r_error) override;
	bool bind_storage(const exec::Image &p_image, uint32_t p_storage, const Types &p_types, exec::StorageFns &r_fns, std::string &r_error) override;
	bool bind_request(const exec::Image &p_image, uint32_t p_request, const Types &p_types, exec::RequestFn &r_fn, std::string &r_error) override;
	bool needs_function_binding(const exec::Image &p_image) const override;
	void bind_function(const exec::Image &p_image, exec::FunctionSite &r_site) override;
	// The task body or field defaults that the request may enter.
	static std::vector<exec::EntryRef> request_entries(const exec::RequestFn &p_ask);
	// The class that the request makes an object of, or null.
	static const exec::Class *made_class(const exec::RequestFn &p_ask);
	bool make_text(exec::k::Lit::Kind p_kind, const std::string &p_text, std::shared_ptr<const void> &r_kept, exec::Slot &r_value) override;
	bool bind_prim(const exec::Image &p_image, uint32_t p_prim, const Types &p_types, exec::PrimFn &r_fn, std::string &r_error) override;
	exec::TypeRecords &records() override;
	exec::ClassOf class_of() const override;
	exec::Slot binding_ended() const override { return fault("BindingTerminated"); }

	// What `call` accepts for an entry of a class for the host (exec::Class::host, attach and
	// ready), whose form the loader has checked. Without `p_on_object` it is one that takes no
	// owner: C.class.new (PetScript::maker).
	static Taken taken(exec::EntryRef p_entry, bool p_on_object = true);
	static Taken taken(const exec::TypeRecord &p_signature);
	struct Failure {
		exec::Slot fault;
		exec::Raised at;
	};
	// The host enters an entry that takes the context sync: an independent
	// sync(i) (spec §5.3.1). Its parameters are the Ctx, `p_self` unless that is null, and the
	// arguments. Where their number or one of them is wrong, `r_error` says so, nothing
	// runs, and whatever they held is let go. A ProgramError is reported here and gives
	// null with CALL_OK (spec §4.1.3); `r_failure` tells it from a null that the entry gave.
	godot::Variant call(exec::EntryRef p_entry, const PetInstance *p_self, const godot::Variant **p_args, int p_count, GDExtensionCallError &r_error, std::optional<Failure> &r_failure, const Property *p_leaf = nullptr);
	struct Callback {
		const godot::Variant **args;
		int count;
		godot::Variant *result; // Null for a delivery, which grants no result even when called directly (§6.3.3).
		GDExtensionCallError &error;
	};
	struct Emission {
		library::Lent payload;
		uint64_t source;
	};
	bool can_adopt_here(uint64_t p_root);
	void deliver(exec::Slot p_function, const exec::TypeRecord &p_signature, std::variant<Callback, Emission> p_input, bool p_async);
	// Runs C.class.static, which sets the static variables of a class, in a
	// sync(I) of its own (spec §5.2.2 第 1 点). 0, or its Fault, which the run
	// that needs the class goes on with. `r_why` then says what error that was, for those
	// that need the class later.
	exec::Slot run_static(exec::Thread &p_thread, exec::EntryRef p_entry, std::string &r_why);
	// A method list takes the result directly from the outcome. A field takes it in r_field.
	exec::Outcome run_initializer(exec::Thread &p_thread, exec::EntryRef p_entry, Ctx::Evaluation p_evaluation, exec::Slot *r_field = nullptr);
	// The binding ends and its root(b) closes: queues own tasks and returns external
	// signal waiters so the caller can enqueue them behind the instance's members.
	std::vector<TaskRef> close_root(uint64_t p_binding);
	void enqueue_tasks(std::vector<TaskRef> p_tasks);
	void source_freed(uint64_t p_source);
	void enqueue_retired(Retired p_retired);
	// At a safe handoff on this thread, also before it leaves the language.
	bool drain(bool p_leaving = false);

	void wake(uint64_t p_ticket, const godot::Variant **p_args, int p_count, const library::Lent *p_payload = nullptr);
	bool ticket_live(uint64_t p_ticket);

	// False where an object is gone or a reference's binding has ended, which
	// goes out as null (spec §6.1.1); `gone` is the kind of that error.
	static bool to_variant(const exec::TypeRecord &p_type, const exec::Slot *p_slots, godot::Variant &r_value);
	static const char *gone(const exec::TypeRecord &p_type);
	static bool to_slots(const exec::TypeRecord &p_type, const godot::Variant &p_value, std::vector<exec::Slot> &r_out);
	// A Fault of the run time's, of a kind of src/ops/ops.txt. The executor
	// raises it at the place of the request that gives it.
	static exec::Slot fault(const char *p_kind);
	// Reports a ProgramError that no run raised. `p_where` tells what the host did then.
	void report(const char *p_kind, const std::string &p_where);
	// The same where the host turned away what it was asked for, which `p_what` tells, at a
	// place of a program or null.
	void refuse(const char *p_kind, const exec::Place *p_place, const std::string &p_what);
	void report_stuck(const std::string &p_entry);

	// Before the library closes: the engine's values it keeps go while the
	// engine is still there, and so do the tasks that threads outside of the engine have left.
	void clear();

private:
	struct WaitSite {
		godot::StringName signal;
		const exec::TypeRecord *payload;
	};
	struct StartSite {
		exec::EntryRef entry;
		uint32_t width; // Of the arguments, the Ctx first.
		bool method; // The second argument is the receiver.
		const exec::TypeRecord *conversion;

		exec::Slot binding(const exec::Slot *p_args) const {
			return method ? p_args[entry.info().params.front()->width + 1] : 0;
		}
	};
	struct Wait {
		TaskRef task;
		uint64_t source = 0;
		uint64_t binding = 0;
		uint64_t ticket = 0;
		godot::StringName signal;
		godot::Callable callable;
		std::weak_ptr<ScriptConnection> internal_conn;
		TaskRef target;
		size_t index = 0;
		bool raw = false;
		const exec::TypeRecord *payload = nullptr;

		Wait *src_prev = nullptr;
		Wait *src_next = nullptr;
		bool src_linked = false;

		struct Watched {
			TaskRef task;
			std::list<TaskRecord::Observer>::iterator at;
		};
		std::vector<Watched> watching;

		explicit Wait(const TaskRef &p_task) : task(p_task) {}
		void disconnect() const;
		bool ready() const;
		void select(const TaskRef &p_target, size_t p_index, std::vector<TaskRef> &r_drop, TaskRecord *p_skip = nullptr);
		bool published(const TaskRef &p_target, size_t p_index, size_t p_watch_slot, std::vector<TaskRef> &r_drop);
		void unwatch_all(std::vector<TaskRef> &r_drop, TaskRecord *p_skip = nullptr);
	};

	struct Batch {
		std::vector<uint64_t> wave;
		size_t wave_head = 0;
		std::vector<uint64_t> wake;
		size_t wake_head = 0;
	};
	struct WorkItem;
	struct ThreadWork;
	struct DrainScope;
	static ThreadWork &thread_work();
	struct DirectOwner {
		OwnerState *state = nullptr;
		bool closed = false;
		TaskRecord *task = nullptr;
	};
	struct TaskList {
		TaskRecord *head = nullptr;
		TaskRecord *tail = nullptr;
	};
	struct WaitList {
		Wait *head = nullptr;
		Wait *tail = nullptr;
	};

	std::mutex mutex;
	std::map<const exec::TypeRecord *, godot::Dictionary> enum_tables;
	uint64_t next_ticket = 1;
	uint64_t seal_epoch = 0; // A place found in a tree of tasks holds until something else is closed.
	std::unordered_map<uint64_t, Wait> waits;
	std::unordered_map<uint64_t, WaitList> waits_by_binding;
	std::unordered_map<uint64_t, WaitList> waits_by_source;
	std::unordered_set<uint64_t> watched_sources;
	std::unordered_map<std::thread::id, TaskList> tasks_by_thread;
	std::unordered_map<uint64_t, TaskList> by_receiver;
	std::unordered_map<uint64_t, OwnerState> roots;
	std::unordered_map<uint64_t, OwnerState> syncs;
	std::unordered_map<uint64_t, std::map<uint64_t, Failure>> debts;
	std::unordered_map<std::thread::id, std::vector<TaskRef>> foreign_inbox;
	std::atomic<bool> foreign_pending{ false };

	TaskRecord *start(const StartSite &p_site, exec::Thread &p_thread, const exec::Slot *p_args, const char *&r_error);
	void answer(const TaskRef &p_task, std::vector<exec::Slot> p_value, exec::Slot p_fault);
	void settle(const TaskRef &p_task, exec::Outcome p_outcome, bool p_enqueue = true);
	void collect(uint64_t p_owner, const Types &p_outputs, exec::Outcome &r_outcome);
	void finish(Ctx p_owner, exec::EntryRef p_entry, exec::Outcome &r_outcome);
	uint64_t open_wait(TaskRecord *p_task, const library::TypedSignal &p_signal, const exec::TypeRecord *p_payload, bool p_raw = false);
	void watch_source(uint64_t p_id, godot::Object *p_source);
	uint64_t observe(const TaskRef &p_task, const std::vector<TaskRef> &p_targets);
	void receive(Wait &p_wait, bool p_enqueue = true);
	void prepare_combinator(Wait &p_wait, exec::Outcome &r_outcome, bool &r_cancelled, uint64_t &r_reason, bool &r_needs_report);
	void stop(const TaskRef &p_task, uint64_t p_reason, bool p_enqueue = true);
	void convert(TaskRecord &r_task);
	bool bind_task(const exec::Image &p_image, uint32_t p_request, const Types &p_types, exec::RequestFn &r_fn, std::string &r_error);
	static uint32_t builtin(exec::Thread &, void *p_context, const exec::Slot *p_args, exec::Slot *r_payload);
	void on_fault(const exec::EntryInfo &p_entry, exec::Slot p_fault, exec::Raised &r_at) override;

	// Under mutex. No call to a script, no destruction of values.
	void link_task(TaskRecord *p_task);
	void unlink_task(TaskRecord *p_task, std::vector<TaskRef> &r_drop);
	void link_wait(Wait &r_wait);
	void unlink_wait(Wait &r_wait);
	bool cancel_task(TaskRecord *p_task, uint64_t p_reason);
	void propagate_cancel(const std::vector<TaskRecord *> &p_roots);
	void seal_owner(Ctx p_owner);
	DirectOwner direct_owner_locked(TaskRecord *p_task);
	void erase_owner_if_idle_locked(TaskRecord *p_task);
	TaskRecord *owner_head_locked(const DirectOwner &p_owner, TaskRecord *p_candidate);
	TaskRef owner_ready_locked(const DirectOwner &p_owner);
	bool combinator_blocked_locked(TaskRecord *p_task);
	TaskRecord *locate_leaf_locked(TaskRecord *p_task, TaskRef &r_cursor, uint64_t &r_epoch, bool &r_blocked);
	TaskRef publish_locked(TaskRecord *p_task, Batch &r_batch, std::vector<TaskRef> &r_drop);
	bool foreign_root(uint64_t p_root) const;

	void enqueue_local_task(TaskRef p_task);
	void enqueue_local_batch(Batch p_batch);
	void pull_foreign(ThreadWork &r_work);
	bool cancel_leaving_thread(ThreadWork &r_work, bool p_initial);
	void step_retired(ThreadWork &r_work);
	void step_task(ThreadWork &r_work);
	void step_batch(ThreadWork &r_work);

	void report(exec::Slot p_fault, exec::Raised &r_at, const std::string &p_entry);
	void say(exec::Slot p_fault, const exec::Place *p_place, const std::string &p_entry, const std::string &p_what);

	static uint32_t fail(exec::Thread &p_thread, void *p_kind, const exec::Slot *p_args, exec::Slot *r_payload);
	static uint32_t fail_with(exec::Thread &p_thread, void *p_kind, const exec::Slot *p_args, exec::Slot *r_payload);
	static uint32_t class_script(exec::Thread &p_thread, void *p_class, const exec::Slot *p_args, exec::Slot *r_payload);
	static uint32_t object_new(exec::Thread &p_thread, void *p_class, const exec::Slot *p_args, exec::Slot *r_payload);
	static uint32_t wait_signal(exec::Thread &, void *p_context, const exec::Slot *p_args, exec::Slot *r_payload);
	static uint32_t task_wait(exec::Thread &, void *p_context, const exec::Slot *p_args, exec::Slot *r_payload);
	static uint32_t task_start(exec::Thread &, void *p_context, const exec::Slot *p_args, exec::Slot *r_payload);
	static uint32_t task_detach(exec::Thread &, void *p_context, const exec::Slot *p_args, exec::Slot *r_payload);
	static uint32_t task_cancel(exec::Thread &, void *p_context, const exec::Slot *p_args, exec::Slot *r_payload);
	static uint32_t task_release(exec::Thread &, void *p_context, const exec::Slot *p_args, exec::Slot *r_payload);
};

// The context that runs on this thread now: sync(0) outside any run.
Ctx &current_ctx();

// A reentrant callback may have stopped the task while the engine ran.
bool stop_pending();

} // namespace petrichor
