#include "front/load_front.h"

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

PetrichorFront load_front(const std::filesystem::path &p_library) {
	const std::filesystem::path path = std::filesystem::absolute(p_library);
#ifdef _WIN32
	const HMODULE module = LoadLibraryW(path.wstring().c_str());
	return module ? reinterpret_cast<PetrichorFront>(GetProcAddress(module, PETRICHOR_FRONT_SYMBOL)) : nullptr;
#else
	void *module = dlopen(path.c_str(), RTLD_NOW | RTLD_LOCAL);
	return module ? reinterpret_cast<PetrichorFront>(dlsym(module, PETRICHOR_FRONT_SYMBOL)) : nullptr;
#endif
}

} // namespace petrichor::tests
