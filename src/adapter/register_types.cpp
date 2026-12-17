#include "adapter/pet_instance.h"
#include "adapter/pet_language.h"
#include "adapter/pet_resource_format.h"
#include "adapter/pet_script.h"
#include "runtime/method_callable.h"
#include "runtime/task.h"
#include "runtime/values.h"
#include "runtime/vm.h"

#ifdef TOOLS_ENABLED
#include "adapter/editor/pet_editor_plugin.h"
#include "adapter/editor/script_compiler.h"
#include "compiler/compiler.h"

#include <godot_cpp/classes/editor_plugin_registration.hpp>
#include <godot_cpp/classes/project_settings.hpp>
#endif

#include <gdextension_interface.h>
#include <godot_cpp/classes/engine.hpp>
#include <godot_cpp/classes/gd_extension_manager.hpp>
#include <godot_cpp/classes/os.hpp>
#include <godot_cpp/classes/resource_loader.hpp>
#include <godot_cpp/classes/resource_saver.hpp>
#include <godot_cpp/core/class_db.hpp>
#include <godot_cpp/godot.hpp>
#include <godot_cpp/variant/utility_functions.hpp>

#include <algorithm>
#include <atomic>
#include <cstring>
#include <iterator>
#include <utility>
#include <vector>

using namespace godot;
using namespace petrichor;

static PetLanguage *language = nullptr;
static Ref<PetResourceLoader> loader;
static Ref<PetResourceSaver> saver;

// The engine frees some of its singletons and the GDExtension objects only
// after it has closed this library, and then calls the binding of this
// library that each got when code of this language took it as an Object
// (docs/engine-facts.md). A freed singleton stays in the engine's list, so
// they are kept by instance ID at the last level this library initializes,
// when all of them live.
static std::vector<uint64_t> singleton_ids;

static void keep_singletons() {
	singleton_ids.clear();
	for (const String &name : Engine::get_singleton()->get_singleton_list()) {
		if (const GDExtensionObjectPtr singleton = gdextension_interface::global_get_singleton(StringName(name)._native_ptr())) {
			singleton_ids.push_back(gdextension_interface::object_get_instance_id(singleton));
		}
	}
}

static void free_bindings_left() {
	std::vector<GDExtensionObjectPtr> objects;
	for (const uint64_t id : singleton_ids) {
		if (const GDExtensionObjectPtr singleton = gdextension_interface::object_get_instance_from_id(id)) {
			objects.push_back(singleton);
		}
	}
	// Taken through Variants, which give them no binding of this library;
	// the GDExtensionManager keeps them alive.
	GDExtensionManager *extensions = GDExtensionManager::get_singleton();
	for (const String &path : extensions->get_loaded_extensions()) {
		const Variant extension = extensions->call("get_extension", path);
		if (extension.get_type() == Variant::OBJECT && object_pointer(extension)) {
			objects.push_back(object_pointer(extension));
		}
	}
	// Before godot-cpp frees those of its singletons that this left
	// (thirdparty/godot-cpp/src/godot.cpp:274-281), which leave its list as
	// their binding is freed.
	for (const GDExtensionObjectPtr object : objects) {
		gdextension_interface::object_free_instance_binding(object, gdextension_interface::token);
	}
	singleton_ids.clear();
}

#ifdef TOOLS_ENABLED
// core/extension/gdextension_manager.cpp:483-485 (ed1daf0). Without the
// extension the signals pass: taken as an Object, it would get a binding of
// this library, which it calls as it is freed, after it has closed this
// library. The editor passes this one when it loads it on a project's first
// scan, after its initialization connects (core/extension/gdextension_manager.cpp:44-69,
// core/extension/gdextension.cpp:877-879, core/object/object.cpp:2360-2363;
// ed1daf0).
static void connect_extension_signals(bool p_connect) {
	GDExtensionManager *extensions = GDExtensionManager::get_singleton();
	const Callable reloaded = callable_mp_static(&engine_classes_changed);
	const Callable changed = reloaded.unbind(1);
	if (p_connect) {
		extensions->connect("extension_loaded", changed);
		extensions->connect("extension_unloading", changed);
		extensions->connect("extensions_reloaded", reloaded);
	} else {
		extensions->disconnect("extension_loaded", changed);
		extensions->disconnect("extension_unloading", changed);
		extensions->disconnect("extensions_reloaded", reloaded);
	}
}
#endif

// PETRICHOR_OFF turns off the optimizations it names, separated by commas,
// for the tests that compare what programs print with and without each
// (tests/engine/differential.py).
static void turn_off_optimizations() {
#ifdef TOOLS_ENABLED
	bool *places = &compile_optimizations.places;
	bool *folding = &compile_optimizations.folding;
	bool *engine_properties = &compile_optimizations.engine_properties;
	bool *loop_sources = &compile_optimizations.loop_sources;
#else
	bool *places = nullptr;
	bool *folding = nullptr;
	bool *engine_properties = nullptr;
	bool *loop_sources = nullptr;
#endif
	const std::pair<const char *, bool *> optimizations[] = {
		{ "places", places },
		{ "folding", folding },
		{ "engine_calls", &fast_paths.engine_calls },
		{ "engine_properties", engine_properties },
		{ "builtin_calls", &fast_paths.builtin_calls },
		{ "scalar_arrays", &fast_paths.scalar_arrays },
		{ "packed_elements", &fast_paths.packed_elements },
		{ "loop_sources", loop_sources },
		{ "lazy_tasks", &fast_paths.lazy_tasks },
	};
	for (const String &name : OS::get_singleton()->get_environment("PETRICHOR_OFF").split(",", false)) {
		const auto found = std::find_if(std::begin(optimizations), std::end(optimizations), [&](const auto &p_entry) { return name == p_entry.first; });
		if (found == std::end(optimizations)) {
			String names;
			for (const auto &[each, _] : optimizations) {
				names += String(names.is_empty() ? "" : ", ") + each;
			}
			ERR_PRINT(vformat("PETRICHOR_OFF names \"%s\", which is no optimization. They are %s.", name, names));
			continue;
		}
		if (found->second) {
			*found->second = false;
		}
	}
}

#ifdef DEBUG_ENABLED
// PETRICHOR_RELOAD_EVERY=<n>: in a game, every n-th function of this language
// entered first has its file reload, from the same text and bytecode, for the
// tests that compare what programs print with and without.
// The count printed at exit tells them that it did.
static uint64_t reload_every = 0;
static std::atomic<uint64_t> reloads{ 0 };

// Whether the function computes its class's constants, as the class loads or
// reloads.
static bool computes_constants(const ClassImage &p_class, int64_t p_function) {
	return p_function == p_class.module.constants_function || p_function == p_class.module.waiting_function;
}

static void reload_entered(const ClassImage &p_class, uint32_t p_function) {
	static std::atomic<uint64_t> entered{ 0 };
	static std::atomic<bool> reloading{ false };
	if (entered.fetch_add(1, std::memory_order_relaxed) % reload_every != 0) {
		return;
	}
	// Not while this thread loads a file, whose script holds its lock as it
	// takes its image, which a reload on another thread would wait for. The
	// engine reloads on the main thread alone, one script at a time, so not
	// while this thread reloads one either, which computes its constants.
	const std::vector<StackFrame> &stack = vm::stack();
	if (loading_any() || computes_constants(p_class, p_function) || std::any_of(stack.begin(), stack.end(), [](const StackFrame &p_frame) { return computes_constants(*p_frame.image, p_frame.function - p_frame.image->module.functions.data()); }) || reloading.exchange(true)) {
		return;
	}
	// As the engine finds the scripts to reload, by path in the cache, where a
	// file still loading is not yet (core/debugger/remote_debugger.cpp:696-716;
	// ed1daf0).
	const Ref<PetScript> script = ResourceLoader::get_singleton()->get_cached_ref(p_class.path.get_slice("::", 0));
	if (script.is_valid()) {
		language->_reload_scripts(Array::make(script), true);
		reloads++;
	}
	reloading = false;
}

static void reload_on_entry() {
	reload_every = uint64_t(OS::get_singleton()->get_environment("PETRICHOR_RELOAD_EVERY").to_int());
	if (reload_every > 0 && !Engine::get_singleton()->is_editor_hint()) {
		vm::entering = reload_entered;
	}
}
#endif

static void initialize_petrichor(ModuleInitializationLevel p_level) {
	if (p_level == MODULE_INITIALIZATION_LEVEL_SCENE) {
		turn_off_optimizations();
#ifdef DEBUG_ENABLED
		reload_on_entry();
#endif
		init_values();
		GDREGISTER_CLASS(CoroutineTask);
		GDREGISTER_INTERNAL_CLASS(PetLanguage);
		GDREGISTER_CLASS(PetScript);
		GDREGISTER_INTERNAL_CLASS(PetResourceLoader);
		GDREGISTER_INTERNAL_CLASS(PetResourceSaver);

		language = memnew(PetLanguage);
		Engine::get_singleton()->register_script_language(language);
		set_instance_resolver(resolve_instance, resolve_storage, attach_instance, resolve_placeholder);
		set_script_resolver(resolve_script);
		set_inner_script_resolvers(resolve_inner_script, resolve_script_path);

		loader.instantiate();
		ResourceLoader::get_singleton()->add_resource_format_loader(loader);
		saver.instantiate();
		ResourceSaver::get_singleton()->add_resource_format_saver(saver);
		keep_singletons();
	}

#ifdef TOOLS_ENABLED
	if (p_level == MODULE_INITIALIZATION_LEVEL_EDITOR) {
		GDREGISTER_INTERNAL_CLASS(PetExportPlugin);
		GDREGISTER_INTERNAL_CLASS(PetCodeMenu);
		GDREGISTER_INTERNAL_CLASS(PetReferences);
		GDREGISTER_INTERNAL_CLASS(PetHighlighter);
		GDREGISTER_INTERNAL_CLASS(PetEditorPlugin);
		EditorPlugins::add_by_type<PetEditorPlugin>();
		connect_extension_signals(true);
		keep_singletons();
		// An editor loads this library as it starts, before it makes its main
		// loop, unless it cannot: when .godot/extension_list.cfg does not list
		// it, and on Windows while another process holds the copy that each
		// editor loads. It then loads the library in its first scan, which has
		// dropped the global classes of this language by then, and makes its
		// autoloads and plugins next (main/main.cpp:3862, 4477;
		// core/extension/gdextension_manager.cpp:329-344;
		// platform/windows/os_windows.cpp:487-501;
		// editor/file_system/editor_file_system.cpp:333-352; 6b1d992).
		PetEditorPlugin::loaded_late = Engine::get_singleton()->get_main_loop() != nullptr;
		// No one sees the log of an editor that pet runs headless, as only pet
		// passes these arguments. Past the 10,000 lines
		// it keeps, it drops the first for each new one, walking all the others
		// (editor/editor_log.cpp:466-467, scene/gui/rich_text_label.cpp:4685-4734;
		// ed1daf0): some 14 ms an engine error. The log reads the limit, which a
		// project's override gives before the user's, as the editor makes it
		// (editor/settings/editor_settings.cpp:1576-1577), and the plugin takes
		// the override away as it starts (PetEditorPlugin::_enter_tree()).
		if (!ProjectSettings::get_singleton()->has_setting(PetEditorPlugin::LOG_LINES)) {
			for (const String &arg : OS::get_singleton()->get_cmdline_user_args()) {
				if (arg.begins_with("--petrichor-")) {
					ProjectSettings::get_singleton()->set_setting(PetEditorPlugin::LOG_LINES, 100);
					PetEditorPlugin::log_lines_given = true;
					break;
				}
			}
		}
	}
#endif
}

static void uninitialize_petrichor(ModuleInitializationLevel p_level) {
#ifdef TOOLS_ENABLED
	if (p_level == MODULE_INITIALIZATION_LEVEL_EDITOR) {
		connect_extension_signals(false);
	}
#endif
	if (p_level == MODULE_INITIALIZATION_LEVEL_SCENE) {
#ifdef DEBUG_ENABLED
		if (vm::entering) {
			UtilityFunctions::print(vformat("PETRICHOR_RELOAD_EVERY: %d reloads", int64_t(reloads.load())));
		}
#endif
		ResourceSaver::get_singleton()->remove_resource_format_saver(saver);
		saver.unref();
		ResourceLoader::get_singleton()->remove_resource_format_loader(loader);
		loader.unref();

		clear_box_types();
		clear_autoloads();
		set_instance_resolver(nullptr, nullptr, nullptr, nullptr);
		set_script_resolver(nullptr);
		set_inner_script_resolvers(nullptr, nullptr);
		Engine::get_singleton()->unregister_script_language(language);
		memdelete(language);
		language = nullptr;
	}
	// The servers and the scene tree have freed what they held, and only then
	// is what is left a leak (main/main.cpp:5259, 5295-5391, ed1daf0).
	if (p_level == MODULE_INITIALIZATION_LEVEL_CORE) {
		vm::report_leaks(PetScript::live_instances());
		free_bindings_left();
	}
}

extern "C" {
GDExtensionBool GDE_EXPORT petrichor_library_init(GDExtensionInterfaceGetProcAddress p_get_proc_address, GDExtensionClassLibraryPtr p_library, GDExtensionInitialization *r_initialization) {
	GDExtensionBinding::InitObject init_obj(p_get_proc_address, p_library, r_initialization);
	init_obj.register_initializer(initialize_petrichor);
	init_obj.register_terminator(uninitialize_petrichor);
	init_obj.set_minimum_library_initialization_level(MODULE_INITIALIZATION_LEVEL_SCENE);
	if (!init_obj.init()) {
		return false;
	}
	// The engine's values have the sizes of its precision, which its version
	// names (core/version.h:62-79; ed1daf0): a library of the other precision
	// would write past them, before it could tell. Refused, the library is
	// closed and the engine goes on (core/extension/gdextension.cpp:813-819).
#ifdef REAL_T_IS_DOUBLE
	const bool library_double = true;
#else
	const bool library_double = false;
#endif
	if ((std::strstr(gdextension_interface::godot_version.string, ".double.") != nullptr) != library_double) {
		ERR_PRINT(library_double ? "This Petrichor library is built with precision=double, and this Godot is not. Use the library of a Petrichor release." : "This Godot is built with precision=double, and this Petrichor library is not. Build Petrichor with precision=double for it, as the getting-started guide tells.");
		return false;
	}
	return true;
}
}
