#include "front/lean_library.h"

#include "doctest.h"
#include "front/load_front.h"

#include <cstdlib>
#include <string_view>

namespace petrichor::tests {

PetrichorFront lean_front() {
	static const PetrichorFront loaded = []() -> PetrichorFront {
		const char *path = std::getenv("PETRICHOR_LEAN_LIBRARY");
		if (path && std::string_view(path) == "none") {
			MESSAGE("PETRICHOR_LEAN_LIBRARY=none, skipping Lean front tests");
			return nullptr;
		}
		CHECK_MESSAGE(path, "set PETRICHOR_LEAN_LIBRARY to the library that `scons lean_library` builds, or `none` to skip");
		if (!path) {
			return nullptr;
		}
		const PetrichorFront found = load_front(path);
		CHECK_MESSAGE(found, "the Lean library does not load");
		return found;
	}();
	return loaded;
}

void finish(const compiler::front::Ticket &p_ticket) {
	const auto &ended = p_ticket.wait();
	if (const auto *failed = std::get_if<compiler::front::Failed>(&ended)) {
		FAIL(failed->why);
	}
	REQUIRE(std::holds_alternative<compiler::front::Done>(ended));
}

std::shared_ptr<const compiler::front::CheckAnswer> check_project(const FileBytes &p_files) {
	compiler::project::Project project(lean_front());
	auto analysis = project.analyze(snapshot_of(p_files, project.tables()), {}, compiler::front::Worker::Urgency::Awaited);
	finish(analysis.ticket);
	REQUIRE(analysis.found->scenes);
	return analysis.found;
}

std::shared_ptr<const compiler::front::BuildAnswer> build_project(const FileBytes &p_files) {
	compiler::project::Project project(lean_front());
	auto build = project.build(snapshot_of(p_files, project.tables()), std::vector<std::string>(), true);
	finish(build.ticket);
	return build.found;
}

} // namespace petrichor::tests
