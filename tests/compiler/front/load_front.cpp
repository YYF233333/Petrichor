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

namespace {

template <typename F>
F load(const std::filesystem::path &p_library, const char *p_symbol) {
	const std::filesystem::path path = std::filesystem::absolute(p_library);
#ifdef _WIN32
	const HMODULE module = LoadLibraryW(path.wstring().c_str());
	return module ? reinterpret_cast<F>(GetProcAddress(module, p_symbol)) : nullptr;
#else
	void *module = dlopen(path.c_str(), RTLD_NOW | RTLD_LOCAL);
	return module ? reinterpret_cast<F>(dlsym(module, p_symbol)) : nullptr;
#endif
}

} // namespace

PetrichorFront load_front(const std::filesystem::path &p_library) {
	return load<PetrichorFront>(p_library, PETRICHOR_FRONT_SYMBOL);
}

PetrichorAdmit load_admit(const std::filesystem::path &p_library) {
	return load<PetrichorAdmit>(p_library, PETRICHOR_ADMIT_SYMBOL);
}

} // namespace petrichor::tests
