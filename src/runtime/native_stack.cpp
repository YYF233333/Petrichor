#include "runtime/vm.h"

#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#elif defined(__EMSCRIPTEN__)
#include <emscripten/stack.h>
#else
#include <pthread.h>
#endif

namespace petrichor::vm {

uintptr_t lowest_stack_address() {
#if defined(_WIN32)
	ULONG_PTR low = 0;
	ULONG_PTR high = 0;
	GetCurrentThreadStackLimits(&low, &high);
	return uintptr_t(low);
#elif defined(__EMSCRIPTEN__)
	return emscripten_stack_get_end();
#elif defined(__APPLE__)
	// The address it gives is the stack's highest.
	const pthread_t self = pthread_self();
	return uintptr_t(pthread_get_stackaddr_np(self)) - pthread_get_stacksize_np(self);
#else
	pthread_attr_t attributes;
	if (pthread_getattr_np(pthread_self(), &attributes) != 0) {
		return 0;
	}
	void *low = nullptr;
	size_t size = 0;
	if (pthread_attr_getstack(&attributes, &low, &size) != 0) {
		low = nullptr;
	}
	pthread_attr_destroy(&attributes);
	return uintptr_t(low);
#endif
}

} // namespace petrichor::vm
