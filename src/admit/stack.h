#pragma once

// Whether a thread has the stack that a call of the Lean front end needs
// (front.h).

#include "admit/front.h"

#ifdef _WIN32
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#ifndef NOMINMAX
#define NOMINMAX
#endif
#include <windows.h>
#else
#include <pthread.h>
#endif

namespace petrichor::admit {

// The whole stack of the calling thread, reserved or in use.
inline size_t stack_size() {
#ifdef _WIN32
	ULONG_PTR low = 0;
	ULONG_PTR high = 0;
	GetCurrentThreadStackLimits(&low, &high);
	return high - low;
#elif defined(__APPLE__)
	return pthread_get_stacksize_np(pthread_self());
#else
	pthread_attr_t attributes;
	if (pthread_getattr_np(pthread_self(), &attributes) != 0) {
		return 0;
	}
	size_t size = 0;
	pthread_attr_getstacksize(&attributes, &size);
	pthread_attr_destroy(&attributes);
	return size;
#endif
}

// A platform may count its guard pages out of what was asked for.
inline bool has_front_stack() {
	return stack_size() >= PETRICHOR_FRONT_STACK - 1024 * 1024;
}

} // namespace petrichor::admit
