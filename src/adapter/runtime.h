#pragma once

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

// A task body (spec §5.3.1): it belongs to the thread that starts it, sleeps
// in at most one wait at a time, and ends once.
struct TaskRecord {
	std::unique_ptr<exec::Task> task;
	std::thread::id thread;
	exec::Outcome outcome; // The last; final once `done`.
	bool done = false;
	uint64_t ticket = 0; // The wait it sleeps in; 0 when it does not.
	// plan(t) (§8.2.3 第 5 条): a stop asked for while it ran.
	bool stop_planned = false;
	uint64_t stop_reason = 0;
	std::string entry;
};

class Runtime final : public exec::Host {
public:
	static Runtime &get();

	bool bind_storage(const exec::Image &p_image, uint32_t p_storage, exec::StorageFns &r_fns, std::string &r_error) override;
	bool bind_request(const exec::Image &p_image, uint32_t p_request, const std::vector<k::TyId> &p_static_args, exec::RequestFn &r_fn, std::string &r_error) override;

	// The host enters an entry that does not park: an independent sync(i)
	// (spec §5.3.1). Its Ctx parameter takes a new sync(i), a parameter
	// named self the owner, the others the arguments in turn. A ProgramError
	// is reported here and gives null with CALL_OK (spec §4.1.3).
	godot::Variant call(const std::shared_ptr<const exec::Image> &p_image, uint32_t p_entry, godot::Object *p_self, const godot::Variant **p_args, int p_count, GDExtensionCallError &r_error);
	// Starts a task body with run(t) as its Ctx and runs it to its first park
	// or its end.
	std::shared_ptr<TaskRecord> start(const std::shared_ptr<const exec::Image> &p_image, uint32_t p_entry, godot::Object *p_self, const godot::Variant **p_args, int p_count, godot::String &r_error);
	// A task that sleeps: revoke its wait, then run its stop arm (not a
	// layer, spec §4.1.3). A task on the stack: only plan(t).
	void stop(TaskRecord &p_task, uint64_t p_reason);

	// The wait's callable, on the thread that emitted the signal.
	void wake(uint64_t p_ticket, const godot::Variant **p_args, int p_count);
	bool ticket_live(uint64_t p_ticket);

	static godot::Variant to_variant(const exec::Image &p_image, k::TyId p_type, const exec::Slot *p_slots);
	static bool to_slots(const exec::Image &p_image, k::TyId p_type, const godot::Variant &p_value, std::vector<exec::Slot> &r_out);
	// The text of a ProgramError of a run of the image.
	static std::string fault_text(const exec::Image &p_image, exec::Slot p_fault);
	void report(const exec::Image &p_image, exec::Slot p_fault, const std::string &p_entry);
	std::string last_report;

	// Before the library closes: the engine's values it keeps go while the
	// engine is still there.
	void clear();

private:
	struct EngineCall {
		GDExtensionMethodBindPtr bind;
		std::vector<exec::ValueKind> args; // After the receiver.
		exec::ValueKind result; // OTHER: none.
		uint32_t ok;
		uint32_t null; // The reply of a null object, or none.
	};
	struct WaitSite {
		godot::StringName signal;
		uint32_t waiting;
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

	std::mutex mutex; // Over the bindings and the waits, which another thread's signal may reach.
	std::deque<EngineCall> engine_calls;
	std::deque<WaitSite> wait_sites;
	std::vector<Wait> waits;
	std::vector<std::shared_ptr<TaskRecord>> tasks; // Each until it ends.
	uint64_t next_sync = 1;

	void settle(const std::shared_ptr<TaskRecord> &p_task, exec::Outcome p_outcome);
	uint64_t open_wait(TaskRecord *p_task, uint64_t p_source, const godot::StringName &p_signal, std::string &r_error);
	void close_wait(uint64_t p_ticket);
	std::shared_ptr<TaskRecord> find(TaskRecord *p_task);

	static uint32_t fail(exec::Thread &, void *p_context, const exec::Slot *p_args, exec::Slot *r_payload);
	static uint32_t engine_call(exec::Thread &, void *p_context, const exec::Slot *p_args, exec::Slot *r_payload);
	static uint32_t wait_signal(exec::Thread &, void *p_context, const exec::Slot *p_args, exec::Slot *r_payload);
};

// The task that runs on this thread now, if any.
TaskRecord *&current_task();

} // namespace petrichor
