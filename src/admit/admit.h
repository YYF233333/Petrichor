#pragma once

// The C interface of the Lean library, which the build links from Lean's
// runtime and the C that Lean emits for lean/Admit.lean (library.py), and the
// extension loads beside itself (adapter/admit.h). C alone crosses it: the
// library carries its own C++ standard library.

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

// Receives the artifact (`p_ok` 1) or Lean's reason in UTF-8 (`p_ok` 0),
// which hold only during the call.
typedef void (*PetrichorAdmitResult)(void *p_context, int p_ok, const uint8_t *p_data, size_t p_size);

// Lowers the Core-E text, admits the lowering and encodes it, on the calling
// thread, from any thread. The first call starts Lean's runtime.
typedef void (*PetrichorAdmit)(const uint8_t *p_text, size_t p_size, PetrichorAdmitResult p_result, void *p_context);

#define PETRICHOR_ADMIT_SYMBOL "petrichor_admit"

#ifdef __cplusplus
}
#endif
