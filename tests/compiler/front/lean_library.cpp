#include "front/lean_library.h"

#include "doctest.h"

#include <cstdlib>
#include <filesystem>

#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#ifndef NOMINMAX
#define NOMINMAX
#endif
#include <windows.h>
#else
#include <dlfcn.h>
#endif

namespace petrichor::tests {

PetrichorFront lean_front() {
	static const PetrichorFront loaded = []() -> PetrichorFront {
		const char *path = std::getenv("PETRICHOR_LEAN_LIBRARY");
		if (!path) {
			MESSAGE("no PETRICHOR_LEAN_LIBRARY, the library that `scons lean_library` builds");
			return nullptr;
		}
#ifdef _WIN32
		const HMODULE module = LoadLibraryW(std::filesystem::absolute(path).wstring().c_str());
		PetrichorFront found = module ? reinterpret_cast<PetrichorFront>(GetProcAddress(module, PETRICHOR_FRONT_SYMBOL)) : nullptr;
#else
		void *module = dlopen(std::filesystem::absolute(path).c_str(), RTLD_NOW | RTLD_LOCAL);
		PetrichorFront found = module ? reinterpret_cast<PetrichorFront>(dlsym(module, PETRICHOR_FRONT_SYMBOL)) : nullptr;
#endif
		CHECK_MESSAGE(found, "the Lean library does not load");
		return found;
	}();
	return loaded;
}

} // namespace petrichor::tests
