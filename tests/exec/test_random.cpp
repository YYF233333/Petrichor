// getenv() reads PETRICHOR_EXEC_RANDOM here, without the warning MSVC gives in
// favor of its own functions.
#define _CRT_SECURE_NO_WARNINGS

#include "doctest.h"
#include "exec/script.h"

#include <algorithm>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iterator>
#include <random>
#include <string>
#include <vector>

// The executor's side of tests/exec/random_runs.py, which gives the directory
// of the random programs: three runs of each function with random arguments
// and answers, written down for Lean to run again.

namespace {

using namespace petrichor;

TEST_CASE("Random programs run and leave the script of each run") {
	const char *directory = std::getenv("PETRICHOR_EXEC_RANDOM");
	if (!directory) {
		return;
	}
	std::vector<std::filesystem::path> programs;
	for (const auto &file : std::filesystem::directory_iterator(directory)) {
		if (file.path().extension() == ".petk") {
			programs.push_back(file.path());
		}
	}
	std::sort(programs.begin(), programs.end());
	REQUIRE(!programs.empty());
	for (const std::filesystem::path &path : programs) {
		std::ifstream file(path, std::ios::binary);
		const std::string bytes((std::istreambuf_iterator<char>(file)), std::istreambuf_iterator<char>());
		std::ofstream runs(std::filesystem::path(path).replace_extension(".runs"), std::ios::binary);
		std::mt19937_64 random(std::stoull(path.stem().string()));
		for (int round = 0; round < 3; round++) {
			std::string error;
			runs << exec::random_cases(path.stem().string() + ".k", reinterpret_cast<const uint8_t *>(bytes.data()), bytes.size(), random, error);
			CHECK_MESSAGE(error.empty(), error);
		}
	}
}

} // namespace
