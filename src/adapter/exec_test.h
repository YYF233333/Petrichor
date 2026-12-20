#pragma once

#include "adapter/runtime.h"

#include <godot_cpp/classes/object.hpp>
#include <godot_cpp/variant/packed_int64_array.hpp>
#include <godot_cpp/variant/packed_string_array.hpp>

#include <memory>

// What tests/exec/project reaches of the executor and the run time that no
// program can: the scripted runs of tests/exec/runs.txt, how tasks end, the
// machine stack of reentry, and threads with a stack of a given size.
// Registered in debug builds only.

namespace petrichor {

class PetExecTest : public godot::Object {
	GDCLASS(PetExecTest, godot::Object);

protected:
	static void _bind_methods();

public:
	static void allow_unadmitted(bool p_allow);
	// Each case of the runs text on the artifacts in `p_dir`, named by the
	// program's path with "-" for "/": "ok <line>", or what differed.
	static godot::PackedStringArray run_cases(const godot::String &p_runs, const godot::String &p_dir);
	// Each task's end from now on, as "entry exit(values)" (Runtime::task_log).
	static void log_tasks(bool p_log);
	static godot::PackedStringArray task_log();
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
