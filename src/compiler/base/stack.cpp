#include "compiler/base/stack.h"

#include <climits>
#include <cstdint>

#ifdef _WIN32
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#ifndef NOMINMAX
#define NOMINMAX
#endif
#include <windows.h>

#include <process.h>
#else
#include <limits.h>
#include <pthread.h>
#include <unistd.h>
#endif

namespace petrichor::compiler::base {

struct StackThread::State {
	void (*work)(void *p_context);
	void *context;
#ifdef _WIN32
	uintptr_t thread;
	static unsigned __stdcall run(void *p_start) {
#else
	pthread_t thread;
	static void *run(void *p_start) {
#endif
		const State *start = static_cast<const State *>(p_start);
		start->work(start->context);
		return 0;
	}
};

StackThread::StackThread() = default;

StackThread::~StackThread() {
	join();
}

bool StackThread::start(size_t p_stack_bytes, void (*p_work)(void *), void *p_context) {
	if (state_) {
		return false;
	}
	auto state = std::make_unique<State>();
	state->work = p_work;
	state->context = p_context;
#ifdef _WIN32
	if (p_stack_bytes > UINT_MAX) {
		return false;
	}
	state->thread = _beginthreadex(nullptr, unsigned(p_stack_bytes), State::run, state.get(), STACK_SIZE_PARAM_IS_A_RESERVATION, nullptr);
	if (!state->thread) {
		return false;
	}
#else
	// macOS takes only whole pages.
	const size_t page = size_t(sysconf(_SC_PAGESIZE));
	size_t size = p_stack_bytes;
#ifdef PTHREAD_STACK_MIN
	if (size < size_t(PTHREAD_STACK_MIN)) {
		size = size_t(PTHREAD_STACK_MIN);
	}
#endif
	if (size > SIZE_MAX - page) {
		return false;
	}
	size = (size + page - 1) / page * page;
	pthread_attr_t attributes;
	if (pthread_attr_init(&attributes) != 0) {
		return false;
	}
	const bool made = pthread_attr_setstacksize(&attributes, size) == 0 && pthread_create(&state->thread, &attributes, State::run, state.get()) == 0;
	pthread_attr_destroy(&attributes);
	if (!made) {
		return false;
	}
#endif
	state_ = std::move(state);
	return true;
}

void StackThread::join() {
	if (!state_) {
		return;
	}
#ifdef _WIN32
	WaitForSingleObject(reinterpret_cast<HANDLE>(state_->thread), INFINITE);
	CloseHandle(reinterpret_cast<HANDLE>(state_->thread));
#else
	pthread_join(state_->thread, nullptr);
#endif
	state_.reset();
}

bool run_on_stack(size_t p_stack_bytes, void (*p_work)(void *p_context), void *p_context) {
	StackThread thread;
	return thread.start(p_stack_bytes, p_work, p_context);
}

} // namespace petrichor::compiler::base
