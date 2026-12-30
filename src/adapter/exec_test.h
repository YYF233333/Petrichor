#pragma once

#include "adapter/runtime.h"

#include <godot_cpp/classes/object.hpp>
#include <godot_cpp/classes/script.hpp>
#include <godot_cpp/variant/packed_byte_array.hpp>
#include <godot_cpp/variant/packed_int64_array.hpp>
#include <godot_cpp/variant/packed_string_array.hpp>

#include <memory>

// Debug builds expose the executor and runtime to tests/exec and tests/library.
// Core-E fixtures exercise admission and execution independently of the editor.

namespace petrichor {

class PetExecTest : public godot::Object {
	GDCLASS(PetExecTest, godot::Object);

protected:
	static void _bind_methods();

public:
	// Each case of the runs text on the artifacts in `p_dir`, named by the
	// program's path with "-" for "/": "ok <line>", or what differed.
	static godot::PackedStringArray run_cases(const godot::String &p_runs, const godot::String &p_dir);
	// Lower and admit the Core-E file, then load the artifact as a script.
	static godot::Ref<godot::Script> load_core_e(const godot::String &p_path);
	// The artifact that Lean gives Core-E text in this process; empty where
	// it gives none.
	static godot::PackedByteArray admit_core_e(const godot::PackedByteArray &p_text);
	// A script of its own of a program written by hand, from its Core-E (.e) or its artifact
	// (.petk). Unlike any other script's, its members are there for `get` and `set` without
	// entries of the program (spec §6.3.1). It is not the script that the engine loads from
	// that path, and leaves that one as it is.
	static godot::Ref<godot::Script> load_fixture(const godot::String &p_path);
	// Each task's end from now on, as "entry exit(values)".
	static bool logging_tasks();
	static void record_task(const std::string &p_end);
	static void record_report(const std::string &p_report);
	static void log_tasks(bool p_log);
	static godot::PackedStringArray task_log();
	static godot::String last_report();
	// The same, and none until the next report.
	static godot::String take_report();
	static int64_t depth();
	static int64_t live_nodes();
	// Whether the handle leads to a binding (PetInstance::bound).
	static bool finds_binding(int64_t p_handle);
	// In the editor, every report of the project's scripts, a line each
	// (EditorProject::check_all).
	static godot::String check_project();
	// In the editor, holds up every check from now on, or lets them go on
	// (EditorProject::hold_checks).
	static void hold_checks(bool p_hold);
	// In the editor, what the engine reads of the project's scenes otherwise than the front
	// end does (editor/scene_compare.h).
	static godot::PackedStringArray compare_scenes();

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
