#pragma once

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef struct PetrichorBytes {
	const uint8_t *data;
	size_t size;
} PetrichorBytes;

// Front.Wire encodes one host question and its answer. The host must give the
// same answer throughout a call. The answer lives until the next question or
// the end of the call. Neither callback may re-enter Lean, throw or longjmp.
// An empty question signals a malformed answer. Reject it like any unknown
// question. On failure or cancellation return empty answers and drop the result.
typedef void (*PetrichorFrontAsk)(void *p_context, const uint8_t *p_question, size_t p_size, PetrichorBytes *r_answer);

// The answer is borrowed for the duration of the callback.
typedef void (*PetrichorFrontResult)(void *p_context, const PetrichorBytes *p_answer);

typedef enum PetrichorFrontJob {
	// 0 through 5 are reserved.
	// Input: whether it is a debug build, every script of the project with its path and the
	// bytes of its text, and the rest of the project or none where nobody has read it
	// (Front.ProgramWire.snapshot): its other files, with what each scene and resource file says
	// by itself, and the settings that lead to files (Front.Scene.World).
	// Answer: for each script, in the same order, its artifact and lines, or why it has none.
	// Then what the scenes, the resource files and the settings have wrong and what was not
	// checked in them, or none where they were not checked at all (Front.ProgramWire.answer).
	// No script lacks its artifact for that.
	PETRICHOR_FRONT_BUILD = 6,
	// Same input as BUILD. Front.ProgramWire.analysis returns structured diagnostics
	// before emission and linking.
	PETRICHOR_FRONT_CHECK = 7,
} PetrichorFrontJob;

// The stack in bytes that the thread of a call has to have. Lean goes over a
// list by recursion, a frame an item, and the lists in a source have no bound:
// of 128,567 scripts, 45 have one of over 1,000 items, the longest 25,088. The
// main thread's 8 MiB hold about 70,000 frames of the smallest loops. The size
// is only reserved, and memory taken as it is used: on Windows by CreateThread
// with STACK_SIZE_PARAM_IS_A_RESERVATION, elsewhere by
// pthread_attr_setstacksize.
#define PETRICHOR_FRONT_STACK (1024 * 1024 * 1024)

typedef enum PetrichorFrontStatus {
	PETRICHOR_FRONT_DONE = 0,
	// The thread has less stack than PETRICHOR_FRONT_STACK.
	PETRICHOR_FRONT_SMALL_STACK = 1,
	// Lean's runtime did not start; its reason went to the standard error.
	PETRICHOR_FRONT_NO_RUNTIME = 2,
	// The input is not what the job takes.
	PETRICHOR_FRONT_BAD_INPUT = 3,
} PetrichorFrontStatus;

// Makes one call, on a thread with a stack of PETRICHOR_FRONT_STACK. Calls on
// several threads may run at once, each with its own `p_ask_context`. `p_result` is
// called once, on this thread, before the function returns DONE, and never if it
// returns anything else.
typedef PetrichorFrontStatus (*PetrichorFront)(PetrichorFrontJob p_job, const uint8_t *p_input, size_t p_size, PetrichorFrontAsk p_ask, void *p_ask_context, PetrichorFrontResult p_result, void *p_result_context);

#define PETRICHOR_FRONT_SYMBOL "petrichor_front_v2"

#ifdef __cplusplus
}
#endif
