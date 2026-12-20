#pragma once

#include "adapter/runtime.h"

#include <godot_cpp/classes/ref_counted.hpp>
#include <godot_cpp/classes/script.hpp>
#include <godot_cpp/variant/packed_int64_array.hpp>
#include <godot_cpp/variant/packed_string_array.hpp>

#include <memory>

// What tests/exec/project reaches of the executor and the run time that no
// program can: the scripted runs of tests/exec/runs.txt, task bodies started
// and stopped by hand, the machine stack of reentry, and threads with a
// stack of a given size. Registered in debug builds only.

namespace petrichor {

class PetTask : public godot::RefCounted {
	GDCLASS(PetTask, godot::RefCounted);

protected:
	static void _bind_methods();

public:
	std::shared_ptr<TaskRecord> record;

	bool is_done() const { return record && record->done; }
	bool is_asleep() const { return record && !record->done && record->task->asleep(); }
	// "ok", "fault" or "stop" once done.
	godot::String exit_kind() const;
	// The result of ok, the reason of stop, the text of fault.
	godot::Variant result() const;
	void stop();
};

class PetExecTest : public godot::Object {
	GDCLASS(PetExecTest, godot::Object);

protected:
	static void _bind_methods();

public:
	static void allow_unadmitted(bool p_allow);
	// Each case of the runs text on the artifacts in `p_dir`, named by the
	// program's path with "-" for "/": "ok <line>", or what differed.
	static godot::PackedStringArray run_cases(const godot::String &p_runs, const godot::String &p_dir);
	static godot::Ref<PetTask> start_task(const godot::Ref<godot::Script> &p_script, const godot::String &p_entry, const godot::Array &p_args);
	static godot::String last_report();
	static int64_t depth();

	// The machine stack at each notification that reaches a script instance,
	// with the call depth there: address, depth, address, depth...
	static void record_stack(bool p_record);
	static godot::PackedInt64Array stack_marks();
	static void mark_stack();
	// Sends `p_what` to `p_object` on a new thread whose stack has
	// `p_stack_bytes`, and waits for it.
	static void notify_on_thread(int64_t p_stack_bytes, godot::Object *p_object, int64_t p_what);
};

} // namespace petrichor
