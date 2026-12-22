#pragma once

// Running work on a thread with a stack of a chosen size. B1 needs it for its
// own criterion (chains parsed and walked on a 512 KiB thread); B6b builds the
// compile threads on it (target architecture §7 "编译线程", 16 MiB for now).
// std::thread cannot set a stack size, so this uses the platform's thread API:
// pthread_attr_setstacksize on Linux, macOS and Android, and on Windows
// _beginthreadex with STACK_SIZE_PARAM_IS_A_RESERVATION, without which the
// size is only what is committed first and the reserve comes from the
// executable (8 MiB for compiler_tests, SConstruct:417-418). That each
// platform honours the size is a fact B1's tests measure on CI's platforms
// (risks.md: until then it rests on memory).

#include <cstddef>
#include <memory>
#include <type_traits>

namespace petrichor::compiler::base {

// The stack the B1 tests and the stack budget tests run on (rewrite plan B0,
// B1): below macOS's 1 MiB background threads (spec §2.7), so passing here
// leaves room there. Under the sanitizers, whose frames are several times
// larger, the same tests run on 4 MiB: they check correctness there, and the
// budget only in plain builds (SConstruct:335-338 defines ASAN_ENABLED).
#ifdef ASAN_ENABLED
inline constexpr size_t TEST_STACK_BYTES = 4 * 1024 * 1024;
#else
inline constexpr size_t TEST_STACK_BYTES = 512 * 1024;
#endif

// Starts the work and returns at once. The context has to live until
// join(), which destruction also calls.
class StackThread {
public:
	StackThread();
	~StackThread();
	StackThread(const StackThread &) = delete;
	StackThread &operator=(const StackThread &) = delete;

	// False if already running or if the thread could not be made.
	bool start(size_t p_stack_bytes, void (*p_work)(void *), void *p_context);
	void join();

private:
	struct State;
	std::unique_ptr<State> state_;
};

// Runs `p_work(p_context)` on a new thread whose stack is at least
// `p_stack_bytes`, and waits for it. False if the thread could not be made,
// in which case `p_work` has not run. A crash on that thread ends the
// process as on any other: this measures stack use, it does not contain it.
bool run_on_stack(size_t p_stack_bytes, void (*p_work)(void *p_context), void *p_context);

template <typename F>
bool run_on_stack(size_t p_stack_bytes, F &&p_work) {
	using Work = std::remove_reference_t<F>;
	return run_on_stack(
			p_stack_bytes, [](void *p_context) { (*static_cast<Work *>(p_context))(); }, const_cast<void *>(static_cast<const void *>(&p_work)));
}

} // namespace petrichor::compiler::base
