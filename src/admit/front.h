#pragma once

// The C interface of the front end in the Lean library (admit.h tells how the
// library is built and loaded). lean/Front says what each call works out, and
// what the bytes are: Wire.lean those of questions, answers and items, OutWire.lean
// those of what a call says beside its answer, and InputWire.lean those of what a
// call gets, which has syntax trees after such words. compiler/front/wire.gen.h is
// the C++ side of the first two.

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
// so does a fact that the host cannot answer without one (Front.mayAskFact) or
// without an input that only the engine has. All that the call asks from then
// on may follow from that placeholder: the host notes the first such item or
// input, ignores later ones, drops the call's result, and gets what was missing
// before it makes the call again.
//
// The questions up to the end of the call, or to the first of those, and the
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

// What a call worked out, which holds only during this call: its answer, and what
// it says beside that, both as the job says. Either can be empty.
typedef void (*PetrichorFrontResult)(void *p_context, const PetrichorBytes *p_answer, const PetrichorBytes *p_said);

typedef enum PetrichorFrontJob {
	// Input: an item and the trees that it is worked out from
	// (Front.InputWire.item). Answer: what the host stores for the item and
	// gives back when asked for it (Front.Wire.result). Beside it: its reports, and
	// on whose errors it rests (Front.Wire.itemSaid).
	PETRICHOR_FRONT_ITEM = 0,
	// Input: the items of a cycle, each waiting for the next and the last for
	// the first, with their trees (Front.InputWire.cycle). Answer: what the host
	// stores for each, the count of its bytes before it (Front.Wire.substitutes).
	// Beside it: the reports of the cycle (Front.Wire.itemSaid). Asks for no item of
	// the cycle. Of a cycle of `loaded` it asks for the `body` items of those files.
	PETRICHOR_FRONT_CYCLE = 1,
	// Input: the heads of one file's declarations (Front.InputWire.file, without bodies,
	// each of which is an item). No answer. Beside it: the reports and tables of each
	// declaration (Front.Wire.fileSaid).
	PETRICHOR_FRONT_FILE = 2,
	// Input: a scene or resource file, or none for the autoloads
	// (Front.Wire.savedInput). No answer. Beside it: its reports, and what its names
	// stand for (Front.Wire.savedSaid).
	PETRICHOR_FRONT_SAVED = 3,
	// 4 is reserved. No editor node query is implemented.
	// Input: types, and the declaration in which they are to be written or none for
	// messages (Front.Wire.texts). Answer: a text for each, or none where the type
	// has no name there (a list of optional strings). Nothing beside it.
	PETRICHOR_FRONT_TEXTS = 5,
	// Input: whether it is a debug build, every script of the project with its path and the
	// bytes of its text, and the rest of the project or none where nobody has read it
	// (Front.ProgramWire.snapshot): its other files, with what each scene and resource file says
	// by itself, and the settings that lead to files (Front.Scene.World).
	// Answer: for each script, in the same order, its artifact and lines, or why it has none.
	// Then what the scenes, the resource files and the settings have wrong and what was not
	// checked in them, or none where they were not checked at all (Front.ProgramWire.answer).
	// No script lacks its artifact for that. Nothing beside it.
	// Lean reads the scripts itself, and the prelude, and puts the scenes together. It asks for
	// no item, and of the facts for the texts of names, what the engine has, and which names
	// autoloads and scripts in other languages have. The last it needs only without the rest
	// of the project.
	PETRICHOR_FRONT_BUILD = 6,
	// Input: that of a build. Answer: for each script, in the same order, what a build says of
	// its source, with the severity, the name and the place of each report by itself, and then
	// the scenes as a build has them (Front.ProgramWire.analysis). Nothing beside it.
	// It makes no program, so what only that finds is not here: that the code of a script is
	// not supported yet, or that a script which it uses has no program.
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
//
// A call cannot be broken off. A host that no longer needs it answers every
// further question with the size 0 and drops the result. The call then ends after few
// more questions: at most 39 for any item of the samples.
typedef PetrichorFrontStatus (*PetrichorFront)(PetrichorFrontJob p_job, const uint8_t *p_input, size_t p_size, PetrichorFrontAsk p_ask, void *p_ask_context, PetrichorFrontResult p_result, void *p_result_context);

#define PETRICHOR_FRONT_SYMBOL "petrichor_front"

#ifdef __cplusplus
}
#endif
