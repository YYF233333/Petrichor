#pragma once

#include "adapter/classes.h"
#include "adapter/text.h"
#include "exec/exec.h"

#include <godot_cpp/variant/callable.hpp>
#include <godot_cpp/variant/string.hpp>
#include <godot_cpp/variant/string_name.hpp>
#include <godot_cpp/variant/variant.hpp>

#include <cstdint>
#include <deque>
#include <memory>
#include <mutex>
#include <string>
#include <thread>
#include <vector>

// The run time that Core-K programs meet in Godot: the storage families and
// requests (Σ③⑤) it binds for the executor, the host's entry into a program,
// and the tasks and their waits on engine signals (spec §5.3).

namespace petrichor {

namespace k = exec::k;

// spec §5.3.3.
enum StopReason : uint64_t {
	REQUESTED = 0,
	OWNER_FREED = 1,
	AWAITED_FREED = 2,
};

struct Crossing;
struct PetInstance;

// A Ctx as its two slots: sync(i) is { i, 0 }, run(t) { t, 1 } with t the
// address of the task's record.
struct Ctx {
	exec::Slot n = 0;
	exec::Slot run = 0;
	bool operator==(const Ctx &p_other) const { return n == p_other.n && run == p_other.run; }
};

// A task body (spec §5.3.1): it belongs to the thread that starts it, sleeps
// in at most one wait at a time, and ends once. Its Task handle is its
// address.
struct TaskRecord {
	std::unique_ptr<exec::Task> task;
	std::thread::id thread;
	exec::Outcome outcome; // The last; final once `done`.
	bool done = false;
	uint64_t ticket = 0; // The wait it sleeps in; 0 when it does not.
	// plan(t) (§8.2.3 第 5 条): a stop asked for while it ran.
	bool stop_planned = false;
	uint64_t stop_reason = 0;
	// Its direct owner: the context that started it, until task.detach
	// moves it to root(b) of the binding `root`, a handle (PetInstance).
	Ctx owner;
	uint64_t root = 0;
	// The binding of a method's task, whose ending stops it.
	uint64_t receiver = 0;
	bool held = true; // Its handle, until task.release.
	std::string entry;
};

// The program that names a class on this thread, for as long as this is there: the
// one whose rows are bound, that runs, or whose value crosses. All programs share the
// description of a type (exec::TypeRecord), so the name of a class alone does not tell
// which of two programs with a class of that name is meant (PetScript::named).
class Within {
	const exec::Image *outer;

public:
	explicit Within(const exec::Image &p_image);
	~Within();
	Within(const Within &) = delete;
	Within &operator=(const Within &) = delete;

	// The innermost, or null.
	static const exec::Image *image();
};

class Runtime final : public exec::Host {
public:
	static Runtime &get();

	// The program's Σ is the one of src/ops/ops.txt, with this Godot's methods
	// and signals (exec::check_sigma).
	bool check_sigma(const exec::Image &p_image, std::string &r_error) override;
	bool bind_storage(const exec::Image &p_image, uint32_t p_storage, const Types &p_types, exec::StorageFns &r_fns, std::string &r_error) override;
	bool bind_request(const exec::Image &p_image, uint32_t p_request, const Types &p_types, exec::RequestFn &r_fn, std::string &r_error) override;
	bool make_text(exec::k::Lit::Kind p_kind, const std::string &p_text, std::shared_ptr<const void> &r_kept, exec::Slot &r_value) override;
	bool bind_prim(const exec::Image &p_image, uint32_t p_prim, const Types &p_types, exec::PrimFn &r_fn, std::string &r_error) override;
	exec::TypeRecords &records() override;

	// The host enters an entry that takes the context sync: an independent
	// sync(i) (spec §5.3.1). Its parameters are the Ctx, `p_self` and the
	// arguments in turn. A ProgramError is reported here and gives null with
	// CALL_OK (spec §4.1.3).
	godot::Variant call(const exec::Image &p_image, uint32_t p_entry, const PetInstance &p_self, const godot::Variant **p_args, int p_count, GDExtensionCallError &r_error);
	// Runs C.class.static, which sets the static variables of a class, in a
	// sync(I) of its own (spec §5.2.2 第 1 点). 0, or its Fault.
	exec::Slot run_static(exec::Thread &p_thread, const exec::Image &p_image, uint32_t p_entry);
	// The binding ends and its root(b) closes: the tasks it owns or runs a
	// method of stop with OWNER_FREED (spec §5.3.3).
	void close_root(uint64_t p_binding);
	// Drops a Task handle (task.release). A task that is not detached stops
	// with REQUESTED.
	void release(TaskRecord *p_task);

	// The wait's callable, on the thread that emitted the signal.
	void wake(uint64_t p_ticket, const godot::Variant **p_args, int p_count);
	bool ticket_live(uint64_t p_ticket);

	// False where an object is gone or a reference's binding has ended, which
	// goes out as null (spec §6.1.1); `gone` is the kind of that error.
	static bool to_variant(const exec::Image &p_image, k::TyId p_type, const exec::Slot *p_slots, godot::Variant &r_value);
	static const char *gone(const exec::Image &p_image, k::TyId p_type);
	static bool to_slots(const exec::Image &p_image, k::TyId p_type, const godot::Variant &p_value, std::vector<exec::Slot> &r_out);
	// A Fault of the run time's, of a kind of src/ops/ops.txt.
	static exec::Slot fault(const char *p_kind, uint32_t p_site = exec::NO_SITE);
	// The text of a ProgramError of a run of the image.
	static std::string fault_text(const exec::Image &p_image, exec::Slot p_fault);
	void report(const exec::Image &p_image, exec::Slot p_fault, const std::string &p_entry);
	// Reports a ProgramError that no run raised: the host turned away what it was asked
	// for. `p_what` tells what that was.
	void refuse(const exec::Image &p_image, const char *p_kind, uint32_t p_site, const std::string &p_what);
	void report_stuck(const std::string &p_entry);
	std::string last_report;
	// For tests: each task's end as "entry exit(values)", while on.
	bool log_tasks = false;
	std::vector<std::string> task_log;

	// Before the library closes: the engine's values it keeps go while the
	// engine is still there.
	void clear();

private:
	struct ObjectSite {
		const exec::Image *image;
		const ScriptClass *cls;
	};
	struct WaitSite {
		godot::StringName signal;
		uint32_t waiting;
		uint32_t failed;
	};
	struct StartSite {
		const exec::Image *image;
		uint32_t entry;
		uint32_t width; // Of the arguments, the Ctx first.
		bool method; // The second argument is the receiver.
		uint32_t started;
		uint32_t failed;
	};
	struct Wait {
		uint32_t generation = 0;
		bool live = false;
		TaskRecord *task = nullptr;
		std::thread::id thread;
		uint64_t source = 0;
		godot::StringName signal;
		godot::Callable callable;
	};

	std::mutex mutex; // Over the bindings, the waits and the task list, which other threads reach.
	std::deque<ObjectSite> object_sites;
	std::deque<WaitSite> wait_sites;
	std::deque<StartSite> start_sites;
	std::vector<Wait> waits;
	std::vector<std::shared_ptr<TaskRecord>> tasks; // Each until it ends and its handle is gone.

	TaskRecord *start(const StartSite &p_site, exec::Thread &p_thread, const exec::Slot *p_args);
	void stop(TaskRecord &p_task, uint64_t p_reason);
	// Takes what a run gave back: its holdings to the finisher, a park, an end.
	void settle(const std::shared_ptr<TaskRecord> &p_task, exec::Outcome p_outcome);
	void finish(const exec::Image &p_image, const exec::Outcome &p_outcome);
	void forget(TaskRecord *p_task);
	uint64_t open_wait(TaskRecord *p_task, uint64_t p_source, const godot::StringName &p_signal);
	void close_wait(uint64_t p_ticket);
	std::shared_ptr<TaskRecord> find(TaskRecord *p_task);
	void say(const exec::Image &p_image, exec::Slot p_fault, const std::string &p_entry, const std::string &p_what);

	static uint32_t fail(exec::Thread &, void *p_context, const exec::Slot *p_args, exec::Slot *r_payload);
	static uint32_t fail_with(exec::Thread &, void *p_context, const exec::Slot *p_args, exec::Slot *r_payload);
	static uint32_t object_new(exec::Thread &p_thread, void *p_site, const exec::Slot *p_args, exec::Slot *r_payload);
	static uint32_t wait_signal(exec::Thread &, void *p_context, const exec::Slot *p_args, exec::Slot *r_payload);
	static uint32_t task_start(exec::Thread &, void *p_context, const exec::Slot *p_args, exec::Slot *r_payload);
	static uint32_t task_detach(exec::Thread &, void *p_context, const exec::Slot *p_args, exec::Slot *r_payload);
	static uint32_t task_release(exec::Thread &, void *p_context, const exec::Slot *p_args, exec::Slot *r_payload);
};

// The context that runs on this thread now: sync(0) outside any run.
Ctx &current_ctx();

} // namespace petrichor
