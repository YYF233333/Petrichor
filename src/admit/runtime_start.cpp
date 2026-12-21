// Compiled into Lean's runtime in place of src/runtime/stack_overflow.cpp and
// src/runtime/libuv.cpp of v4.34.1, whose starts lean_initialize_runtime_module
// calls (init_module.cpp:33-34): the library runs in the editor's process,
// whose state they would change for good, and lean/Admit.lean runs no IO.
// - stack_overflow.cpp:101-118 adds, on Windows, a vectored exception handler
//   that ends the process on a stack overflow of any thread, ahead of the
//   engine's crash handler; elsewhere SIGSEGV and SIGBUS handlers where none
//   is set.
// - libuv.cpp:19-27 starts the thread of libuv's event loop, whose first loop
//   sets on Windows the process's error mode, the CRT's invalid parameter
//   handler and a console control handler (libuv v1.52.1 src/win/core.c:179-223,
//   src/win/signal.c:42-46).

#include "runtime/libuv.h"
#include "runtime/stack_overflow.h"

namespace lean {

stack_guard::stack_guard() {}
stack_guard::~stack_guard() {}
void initialize_stack_overflow() {}
void finalize_stack_overflow() {}

extern "C" void initialize_libuv() {}
extern "C" LEAN_EXPORT char **lean_setup_args(int, char **p_argv) {
	return p_argv;
}
extern "C" LEAN_EXPORT lean_obj_res lean_libuv_version(lean_obj_arg) {
	return lean_box(0);
}

} // namespace lean
