#include "admit/lean_start.h"

#include <lean/lean.h>

#ifdef _WIN32
#include <fcntl.h>
#include <io.h>

#include <cstdio>
#else
#include <csignal>
#endif

extern "C" {
lean_object *initialize_corek_Admit(uint8_t p_builtin);
lean_object *initialize_corek_Front_Entry(uint8_t p_builtin);
void lean_initialize_runtime_module();
}

namespace petrichor::admit {

namespace {

// lean_initialize_runtime_module also sets, for the whole process, the
// standard streams to binary on Windows and SIGPIPE to be ignored elsewhere
// (src/runtime/io.cpp:1653-1669 at v4.34.1); the entries write nothing, so the
// process gets back what it had (runtime_start.cpp has the rest).
bool start() {
#ifdef _WIN32
	FILE *const streams[] = { stdin, stdout, stderr };
	int modes[3];
	for (int i = 0; i < 3; i++) {
		modes[i] = _setmode(_fileno(streams[i]), _O_BINARY);
		if (modes[i] != -1) {
			_setmode(_fileno(streams[i]), modes[i]);
		}
	}
#else
	struct sigaction broken_pipe;
	sigaction(SIGPIPE, nullptr, &broken_pipe);
#endif
	lean_initialize_runtime_module();
#ifdef _WIN32
	for (int i = 0; i < 3; i++) {
		if (modes[i] != -1) {
			_setmode(_fileno(streams[i]), modes[i]);
		}
	}
#else
	sigaction(SIGPIPE, &broken_pipe, nullptr);
#endif
	bool ok = true;
	for (const auto initialize : { initialize_corek_Admit, initialize_corek_Front_Entry }) {
		lean_object *result = initialize(1);
		if (!lean_io_result_is_ok(result)) {
			lean_io_result_show_error(result);
			ok = false;
		}
		lean_dec(result);
	}
	lean_io_mark_end_initialization();
	return ok;
}

} // namespace

bool lean_started() {
	static const bool started = start();
	return started;
}

} // namespace petrichor::admit
