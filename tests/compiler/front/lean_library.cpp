#include "front/lean_library.h"

#include "doctest.h"
#include "front/load_front.h"

#include <cstdlib>

namespace petrichor::tests {

PetrichorFront lean_front() {
	static const PetrichorFront loaded = []() -> PetrichorFront {
		const char *path = std::getenv("PETRICHOR_LEAN_LIBRARY");
		if (!path) {
			MESSAGE("no PETRICHOR_LEAN_LIBRARY, the library that `scons lean_library` builds");
			return nullptr;
		}
		const PetrichorFront found = load_front(path);
		CHECK_MESSAGE(found, "the Lean library does not load");
		return found;
	}();
	return loaded;
}

} // namespace petrichor::tests
