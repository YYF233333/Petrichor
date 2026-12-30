#include "adapter/editor/editor_plugin.h"
#include "adapter/editor/editor_project.h"
#include "adapter/exec_test.h"
#include "adapter/pet_language.h"
#include "adapter/pet_script.h"
#include "adapter/runtime.h"
#include "adapter/scene_tags.h"
#include "library/handed.h"
#include "library/item.h"
#include "library/native.h"

#include <godot_cpp/classes/editor_plugin_registration.hpp>
#include <godot_cpp/classes/engine.hpp>
#include <godot_cpp/classes/resource_loader.hpp>
#include <godot_cpp/classes/resource_saver.hpp>
#include <godot_cpp/core/class_db.hpp>
#include <godot_cpp/godot.hpp>

using namespace godot;
using namespace petrichor;

static PetLanguage *language = nullptr;
static Ref<PetLoader> loader;
static Ref<PetSceneSaver> scene_saver;
#ifdef TOOLS_ENABLED
static Ref<PetSaver> saver;
#endif

static void initialize_petrichor(ModuleInitializationLevel p_level) {
#ifdef TOOLS_ENABLED
	if (p_level == MODULE_INITIALIZATION_LEVEL_EDITOR) {
		GDREGISTER_INTERNAL_CLASS(PetHighlighter);
		GDREGISTER_INTERNAL_CLASS(PetCodeMenu);
		GDREGISTER_INTERNAL_CLASS(PetExportPlugin);
		GDREGISTER_INTERNAL_CLASS(PetEditorPlugin);
		EditorPlugins::add_by_type<PetEditorPlugin>();
	}
#endif
	if (p_level != MODULE_INITIALIZATION_LEVEL_SCENE) {
		return;
	}
	library::init_natives();
	library::init_handed();
	GDREGISTER_INTERNAL_CLASS(PetLanguage);
	GDREGISTER_CLASS(PetScript);
	GDREGISTER_INTERNAL_CLASS(PetLoader);
	GDREGISTER_INTERNAL_CLASS(PetSceneSaver);
#ifdef DEBUG_ENABLED
	GDREGISTER_CLASS(PetExecTest);
#endif
	language = memnew(PetLanguage);
	Engine::get_singleton()->register_script_language(language);
	loader.instantiate();
	ResourceLoader::get_singleton()->add_resource_format_loader(loader);
	scene_saver.instantiate();
	ResourceSaver::get_singleton()->add_resource_format_saver(scene_saver, true);
#ifdef TOOLS_ENABLED
	GDREGISTER_INTERNAL_CLASS(PetSaver);
	saver.instantiate();
	ResourceSaver::get_singleton()->add_resource_format_saver(saver);
#endif
}

static void uninitialize_petrichor(ModuleInitializationLevel p_level) {
#ifdef TOOLS_ENABLED
	if (p_level == MODULE_INITIALIZATION_LEVEL_EDITOR) {
		EditorPlugins::remove_by_type<PetEditorPlugin>();
		EditorProject::close();
	}
#endif
	if (p_level != MODULE_INITIALIZATION_LEVEL_SCENE) {
		return;
	}
	Runtime::get().clear();
	library::clear_handed();
	library::clear_dict_stash();
	ResourceLoader::get_singleton()->remove_resource_format_loader(loader);
	loader.unref();
	ResourceSaver::get_singleton()->remove_resource_format_saver(scene_saver);
	scene_saver.unref();
#ifdef TOOLS_ENABLED
	ResourceSaver::get_singleton()->remove_resource_format_saver(saver);
	saver.unref();
#endif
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
