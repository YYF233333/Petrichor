#define DOCTEST_CONFIG_IMPLEMENT
#include "doctest.h"
#include "helpers.h"

#include <cstdlib>

#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#else
#include <sys/resource.h>
#endif

// A recovery of the parser that takes no token can allocate until the machine
// runs out of memory. Past about three times what a run takes, allocations
// fail and the run ends. AddressSanitizer reserves far more address space.
static void limit_memory() {
#ifndef ASAN_ENABLED
	constexpr size_t limit = size_t(1) << 30;
#ifdef _WIN32
	JOBOBJECT_EXTENDED_LIMIT_INFORMATION info = {};
	info.BasicLimitInformation.LimitFlags = JOB_OBJECT_LIMIT_PROCESS_MEMORY;
	info.ProcessMemoryLimit = limit;
	const HANDLE job = CreateJobObjectW(nullptr, nullptr);
	SetInformationJobObject(job, JobObjectExtendedLimitInformation, &info, sizeof(info));
	AssignProcessToJobObject(job, GetCurrentProcess());
#else
	const rlimit bound = { limit, limit };
	setrlimit(RLIMIT_AS, &bound);
#endif
#endif
}

// A crash ends the run, and doctest tells the INFO only of a failed check: what
// was compiled, such as a mutant or a line cut, is told here.
struct CrashContexts : doctest::IReporter {
	std::ostream &stream;

	explicit CrashContexts(const doctest::ContextOptions &p_options) :
			stream(*p_options.cout) {}

	void test_case_exception(const doctest::TestCaseException &p_exception) override {
		for (int i = 0; p_exception.is_crash && i < get_num_active_contexts(); i++) {
			stream << "  while: ";
			get_active_contexts()[i]->stringify(&stream);
			stream << std::endl;
		}
	}
	void report_query(const doctest::QueryData &) override {}
	void test_run_start() override {}
	void test_run_end(const doctest::TestRunStats &) override {}
	void test_case_start(const doctest::TestCaseData &) override {}
	void test_case_reenter(const doctest::TestCaseData &) override {}
	void test_case_end(const doctest::CurrentTestCaseStats &) override {}
	void subcase_start(const doctest::SubcaseSignature &) override {}
	void subcase_end() override {}
	void log_assert(const doctest::AssertData &) override {}
	void log_message(const doctest::MessageData &) override {}
	void test_case_skipped(const doctest::TestCaseData &) override {}
};
DOCTEST_REGISTER_LISTENER("crash_contexts", 1, CrashContexts);

#ifdef DEBUG_ENABLED
static void check_live_types() {
	const int64_t live = petrichor::compiler::Type::Lifetime::live.load();
	std::cerr << "Live compiler Types: " << live << std::endl;
	if (live != 0) {
		std::_Exit(EXIT_FAILURE);
	}
}
#endif

int main(int p_argc, char **p_argv) {
#ifdef DEBUG_ENABLED
	if (std::atexit(check_live_types) != 0) {
		return EXIT_FAILURE;
	}
#endif
	limit_memory();
	for (int i = 1; i < p_argc; i++) {
		const std::string arg = p_argv[i];
		if (arg.rfind("--fuzz=", 0) == 0) {
			petrichor::tests::fuzz(std::stoull(arg.substr(7)), std::stoi(arg.substr(arg.find(':') + 1)));
		}
	}
	return doctest::Context(p_argc, p_argv).run();
}
