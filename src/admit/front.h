#pragma once

// The C interface of the front end in the Lean library (admit.h tells how the
// library is built and loaded). lean/Front says what each call works out, and
// what the bytes are: lean/Front/Wire.lean those of questions, answers and
// items, 32-bit words in little-endian order, so sizes are multiples of 4;
// lean/Front/InputWire.lean those of what a call gets, which has syntax trees
// after such words.

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef struct PetrichorBytes {
	const uint8_t *data;
	size_t size;
} PetrichorBytes;

// Answers one question of a call, on the thread of the call.
//
// The question holds only during this call. The answer belongs to the host and
// has to hold until the host is asked again or the call ends: the library
// copies it at once.
//
// Within one call the same question gets the same answer, so an answer that
// depends on something that changes is fixed when the call starts. A question
// about an item (first word 1) that is not worked out yet gets the size 0, and
// so does a fact that the host cannot answer without one (Front.mayAskFact).
// All that the call asks from then on may follow from that placeholder: the
// host notes the first such item, ignores later ones, drops the call's result,
// and works that item out before it makes the call again.
//
// The questions up to the end of the call, or to the first such item, and the
// answers' bytes are what the call has read. Its result can be used again as long
// as its input is the same and each of these questions would get the same bytes.
// The text and the number of a name never change in a process, so they need no
// record. The bytes hold numbers that a process gives to names, files and
// declarations, so they compare only within one.
//
// The host may do work of its own in here, such as reading a file or the
// outline of one, but none that needs a thread that waits for the call, as the
// engine's main thread may. It must not call the library, throw, or leave by
// longjmp.
typedef void (*PetrichorFrontAsk)(void *p_context, const uint8_t *p_question, size_t p_size, PetrichorBytes *r_answer);

// What a call worked out, which holds only during this call. `p_errors` is
// what it reports of the source that it was given.
typedef void (*PetrichorFrontResult)(void *p_context, const PetrichorBytes *p_answer, const PetrichorBytes *p_errors);

typedef enum PetrichorFrontJob {
	// Input: an item and the trees that it is worked out from
	// (Front.InputWire.item). Answer: what the host stores for the item and
	// gives back when asked for it.
	PETRICHOR_FRONT_ITEM = 0,
	// Input: the items of a cycle, each waiting for the next and the last for
	// the first, with their trees (Front.InputWire.cycle). Answer: a substitute
	// for each. Asks for no item.
	PETRICHOR_FRONT_CYCLE = 1,
	// Input: every tree of one file (Front.InputWire.file). Answer: for each body
	// what others need of it (Front.Summary), then the artifact, or nothing for
	// it where the file or a declaration it uses has an error.
	PETRICHOR_FRONT_FILE = 2,
	// Input: an item and the questions that its call asked. Answer: one word, 1
	// if the call may ask them (Front.DeclView.inOrder). For debug builds.
	PETRICHOR_FRONT_IN_ORDER = 3,
	// Input: a question and an answer, each after its size in bytes. Answer: one
	// word, 1 if Lean writes the answer so (Front.wellWritten). For tests.
	PETRICHOR_FRONT_WELL_WRITTEN = 4,
} PetrichorFrontJob;

// The stack in bytes that the thread of a call has to have. Lean goes over a
// list by recursion, a frame an item, and the lists in a source have no bound:
// of 128,567 scripts, 45 have one of over 1,000 items, the longest 25,088. The
// main thread's 8 MiB hold about 70,000 frames of the smallest loops. The size
// is only reserved, and memory taken as it is used: on Windows by CreateThread
// with STACK_SIZE_PARAM_IS_A_RESERVATION, elsewhere by
// pthread_attr_setstacksize.
#define PETRICHOR_FRONT_STACK (1024 * 1024 * 1024)

// Makes one call, on a thread with a stack of PETRICHOR_FRONT_STACK. Calls on
// several threads may run at once, each with its own `p_ask_context`.
// `p_result` is called once, on this thread, before the function returns 1. On a
// thread with less stack it returns 0 and does nothing else. A host that no
// longer needs the call answers every further question with the size 0, and
// drops the result.
typedef int (*PetrichorFront)(PetrichorFrontJob p_job, const uint8_t *p_input, size_t p_size, PetrichorFrontAsk p_ask, void *p_ask_context, PetrichorFrontResult p_result, void *p_result_context);

#define PETRICHOR_FRONT_SYMBOL "petrichor_front"

#ifdef __cplusplus
}
#endif
