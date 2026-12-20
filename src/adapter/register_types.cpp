#include "adapter/exec_test.h"
#include "adapter/pet_language.h"
#include "adapter/pet_script.h"
#include "adapter/runtime.h"

#include <godot_cpp/classes/engine.hpp>
#include <godot_cpp/classes/resource_loader.hpp>
#include <godot_cpp/core/class_db.hpp>
#include <godot_cpp/godot.hpp>

using namespace godot;
using namespace petrichor;

static PetLanguage *language = nullptr;
static Ref<PetLoader> loader;

static void initialize_petrichor(ModuleInitializationLevel p_level) {
	if (p_level != MODULE_INITIALIZATION_LEVEL_SCENE) {
		return;
	}
	GDREGISTER_INTERNAL_CLASS(PetLanguage);
	GDREGISTER_CLASS(PetScript);
	GDREGISTER_INTERNAL_CLASS(PetLoader);
#ifdef DEBUG_ENABLED
	GDREGISTER_CLASS(PetTask);
	GDREGISTER_CLASS(PetExecTest);
#endif
	language = memnew(PetLanguage);
	Engine::get_singleton()->register_script_language(language);
	loader.instantiate();
	ResourceLoader::get_singleton()->add_resource_format_loader(loader);
}

static void uninitialize_petrichor(ModuleInitializationLevel p_level) {
	if (p_level != MODULE_INITIALIZATION_LEVEL_SCENE) {
		return;
	}
	Runtime::get().clear();
	ResourceLoader::get_singleton()->remove_resource_format_loader(loader);
	loader.unref();
	Engine::get_singleton()->unregister_script_language(language);
	memdelete(language);
	language = nullptr;
}

extern "C" {
GDExtensionBool GDE_EXPORT petrichor_library_init(GDExtensionInterfaceGetProcAddress p_get_proc_address, GDExtensionClassLibraryPtr p_library, GDExtensionInitialization *r_initialization) {
	GDExtensionBinding::InitObject init_obj(p_get_proc_address, p_library, r_initialization);
	init_obj.register_initializer(initialize_petrichor);
	init_obj.register_terminator(uninitialize_petrichor);
	init_obj.set_minimum_library_initialization_level(MODULE_INITIALIZATION_LEVEL_SCENE);
	return init_obj.init();
}
}
