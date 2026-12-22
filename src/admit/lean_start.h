#pragma once

// What the entries of the Lean library share (admit.cpp, front.cpp).

#ifdef _WIN32
#define PETRICHOR_EXPORT __declspec(dllexport)
#else
#define PETRICHOR_EXPORT __attribute__((visibility("default")))
#endif

namespace petrichor::admit {

// Starts Lean's runtime and the modules of the entries, once in the process. False if one
// did not start; the reason went to the standard error.
bool lean_started();

} // namespace petrichor::admit
