#define DOCTEST_CONFIG_IMPLEMENT
#include "doctest.h"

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
#ifndef PETRICHOR_SANITIZE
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

int main(int p_argc, char **p_argv) {
	limit_memory();
	return doctest::Context(p_argc, p_argv).run();
}
