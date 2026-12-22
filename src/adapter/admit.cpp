#include "adapter/admit.h"

#include "admit/admit.h"
#include "admit/library.gen.h"

#include <godot_cpp/classes/file_access.hpp>
#include <godot_cpp/classes/project_settings.hpp>
#include <godot_cpp/godot.hpp>

#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#else
#include <dlfcn.h>
#endif

using namespace godot;

namespace petrichor {

namespace {

struct Library {
	PetrichorAdmit admit = nullptr;
	PetrichorFront front = nullptr;
	std::string error;
};

// The engine gives the extension's own file as it resolved the path in the
// .gdextension file (core/extension/gdextension_library_loader.cpp:187-205,
// platform/windows/os_windows.cpp:555-557, drivers/unix/os_unix.cpp:1028-1029;
// 6b1d992).
Library open() {
	Library library;
	String own;
	gdextension_interface::get_library_path(gdextension_interface::library, own._native_ptr());
	const String path = ProjectSettings::get_singleton()->globalize_path(own).get_base_dir().path_join(PETRICHOR_ADMIT_LIBRARY);
	if (!FileAccess::file_exists(path)) {
		library.error = "the Lean library " + std::string(path.utf8().get_data()) + " is not there";
		return library;
	}
#ifdef _WIN32
	const HMODULE module = LoadLibraryExW(reinterpret_cast<LPCWSTR>(path.utf16().get_data()), nullptr, LOAD_WITH_ALTERED_SEARCH_PATH);
	if (module) {
		library.admit = reinterpret_cast<PetrichorAdmit>(GetProcAddress(module, PETRICHOR_ADMIT_SYMBOL));
		library.front = reinterpret_cast<PetrichorFront>(GetProcAddress(module, PETRICHOR_FRONT_SYMBOL));
	}
	const std::string why = "Windows error " + std::to_string(GetLastError());
#else
	void *module = dlopen(path.utf8().get_data(), RTLD_NOW | RTLD_LOCAL);
	if (module) {
		library.admit = reinterpret_cast<PetrichorAdmit>(dlsym(module, PETRICHOR_ADMIT_SYMBOL));
		library.front = reinterpret_cast<PetrichorFront>(dlsym(module, PETRICHOR_FRONT_SYMBOL));
	}
	const char *error = dlerror();
	const std::string why = error ? error : "";
#endif
	if (!library.admit || !library.front) {
		library = Library();
		library.error = "the Lean library " + std::string(path.utf8().get_data()) + " does not load: " + why;
	}
	return library;
}

const Library &library() {
	static const Library opened = open();
	return opened;
}

struct Result {
	std::vector<uint8_t> &artifact;
	std::string &error;
	bool ok;
};

} // namespace

bool admit_core_e(const uint8_t *p_text, size_t p_size, std::vector<uint8_t> &r_artifact, std::string &r_error) {
	if (!library().admit) {
		r_error = library().error;
		return false;
	}
	Result result{ r_artifact, r_error, false };
	library().admit(
			p_text, p_size, [](void *p_context, int p_ok, const uint8_t *p_data, size_t p_data_size) {
				Result &r = *static_cast<Result *>(p_context);
				r.ok = p_ok != 0;
				if (r.ok) {
					r.artifact.assign(p_data, p_data + p_data_size);
				} else {
					r.error.assign(reinterpret_cast<const char *>(p_data), p_data_size);
				}
			},
			&result);
	return result.ok;
}

PetrichorFront lean_front(std::string &r_error) {
	r_error = library().error;
	return library().front;
}

} // namespace petrichor
