#include "adapter/pet_language.h"

#include "adapter/pet_script.h"
#include "adapter/runtime.h"
#include "adapter/statics.h"
#include "compiler/syntax/token.h"

#ifdef TOOLS_ENABLED
#include "adapter/editor/editor_project.h"
#include "adapter/editor/script_header.h"

#include <godot_cpp/classes/file_access.hpp>
#endif

#include <algorithm>
#include <iterator>

using namespace godot;

namespace petrichor {

PetLanguage *PetLanguage::singleton = nullptr;

// The scene tree is gone, and the engine is still there (main/main.cpp:5312-5349; 6b1d992).
void PetLanguage::_finish() {
	Runtime &runtime = Runtime::get();
	runtime.drain(true);
	do {
		clear_statics(runtime.project()); // While their scripts are there, whose code can run with it.
	} while (PetInstance::drain_members());
	PetScript::finish();
	runtime.drain(true); // A game of artifacts alone has no script of the project to finish.
}

PackedStringArray PetLanguage::_get_reserved_words() const {
#define PETRICHOR_WORD(m_name, m_text) m_text,
#define PETRICHOR_OTHER(m_name, m_text)
	return PackedStringArray({ PETRICHOR_SYNTAX_TOKENS(PETRICHOR_OTHER, PETRICHOR_WORD, PETRICHOR_OTHER)
			// Those that are keywords only in some places, and the values that have a word of
			// their own.
			"async",
			"implements",
			"interface",
			"match",
			"preload",
			"pub",
			"struct",
			"void",
			"when",
			"INF",
			"NAN",
			"None",
			"PI",
			"TAU" });
#undef PETRICHOR_WORD
#undef PETRICHOR_OTHER
}

bool PetLanguage::_is_control_flow_keyword(const String &p_keyword) const {
	static const char *const WORDS[] = { "break", "continue", "elif", "else", "for", "if", "match", "pass", "return", "when", "while" };
	return std::any_of(std::begin(WORDS), std::end(WORDS), [&](const char *p_word) { return p_keyword == p_word; });
}

/* Templates */

// The one built-in template, for every class, as GDScript's empty one
// (modules/gdscript/editor/script_templates/Object/empty.gd; ed1daf0). The dialog that
// creates a script takes the one named Empty when templates are off, and the dialog that
// creates a plugin gives none (editor/script/script_create_dialog.cpp:722-736,
// editor/plugins/plugin_config_dialog.cpp:94-99).
static const char *const EMPTY_TEMPLATE = "extends _BASE_\n";

// The words of GDScript's templates (modules/gdscript/gdscript_editor.cpp:113-116), with
// tabs as the formatter writes them.
Ref<Script> PetLanguage::_make_template(const String &p_template, const String &p_class_name, const String &p_base_class_name) const {
	Ref<PetScript> script;
	script.instantiate();
	script->_set_source_code((p_template.is_empty() ? String(EMPTY_TEMPLATE) : p_template)
					.replace("_BASE_", p_base_class_name)
					.replace("_CLASS_SNAKE_CASE_", p_class_name.to_snake_case())
					.replace("_CLASS_", p_class_name.to_pascal_case())
					.replace("_TS_", "\t"));
	return script;
}

TypedArray<Dictionary> PetLanguage::_get_built_in_templates(const StringName &p_object) const {
	TypedArray<Dictionary> templates;
	if (p_object == StringName("Object")) {
		Dictionary empty;
		empty["inherit"] = "Object";
		empty["name"] = "Empty";
		empty["description"] = "Empty template suitable for all Objects";
		empty["content"] = EMPTY_TEMPLATE;
		empty["id"] = 0;
		empty["origin"] = 0; // ScriptLanguage::TEMPLATE_BUILT_IN (core/object/script_language.h).
		templates.push_back(empty);
	}
	return templates;
}

/* The script editor */

Dictionary PetLanguage::_validate(const String &p_script, const String &p_path, bool, bool p_errors, bool, bool) const {
#ifdef TOOLS_ENABLED
	if (EditorProject *project = EditorProject::get()) {
		return p_errors ? project->validate(p_path, p_script) : project->validate_text(p_path, p_script);
	}
#endif
	Dictionary result;
	result["valid"] = true;
	result["errors"] = Array();
	result["warnings"] = Array();
	result["functions"] = PackedStringArray();
	result["safe_lines"] = PackedInt32Array();
	return result;
}

// The line of a method of the class, from 1, as GDScript finds one
// (modules/gdscript/gdscript_editor.cpp:225-245; ed1daf0). The dialog that connects a
// signal adds the method only where none is found, and the script editor then puts the
// caret below that line (editor/scene/connections_dialog.cpp:1018-1043,
// editor/script/script_text_editor.cpp:437-462).
int32_t PetLanguage::_find_function(const String &p_function, const String &p_code) const {
#ifdef TOOLS_ENABLED
	return line_of_function(p_code, p_function);
#else
	return -1;
#endif
}

// The method that the dialog connects a signal to. It is public, since the engine calls it
// for another object. Each argument comes as "name: Type", the types written as this
// language writes them (editor/scene/connections_dialog.cpp:594-656, 1045-1090; ed1daf0).
String PetLanguage::_make_function(const String &, const String &p_function_name, const PackedStringArray &p_function_args) const {
	PackedStringArray params;
	for (const String &arg : p_function_args) {
		const int64_t colon = arg.find(":");
		params.push_back(colon < 0 ? arg.strip_edges() : arg.substr(0, colon).strip_edges() + ": " + arg.substr(colon + 1).strip_edges());
	}
	return "pub func " + p_function_name + "(" + String(", ").join(params) + ") -> void:\n\tpass\n";
}

// Godot threads and worker pool threads leave the script languages before
// exit (6b1d992, core/os/thread.cpp:66, core/object/worker_thread_pool.cpp:602).
void PetLanguage::_thread_exit() {
	Runtime::get().drain(true);
}

void PetLanguage::_frame() {
	Runtime::get().drain();
#ifdef TOOLS_ENABLED
	EditorProject::frame();
#endif
}

// Only the editor asks. A game reads the list that it saved.
Dictionary PetLanguage::_get_global_class_name(const String &p_path) const {
	Dictionary result;
#ifdef TOOLS_ENABLED
	const ScriptHeader header = read_header(p_path, FileAccess::get_file_as_string(p_path));
	if (!header.class_name.is_empty()) {
		result["name"] = header.class_name;
		result["base_type"] = header.base;
		result["icon_path"] = header.icon_path;
		result["is_abstract"] = header.is_abstract;
		result["is_tool"] = header.is_tool;
	}
#endif
	return result;
}

Dictionary PetLanguage::_complete_code(const String &, const String &, Object *) const {
	Dictionary result;
	result["result"] = OK;
	result["options"] = Array();
	result["force"] = false;
	result["call_hint"] = String();
	return result;
}

Dictionary PetLanguage::_lookup_code(const String &, const String &, const String &, Object *) const {
	Dictionary result;
	result["result"] = ERR_UNAVAILABLE;
	result["type"] = 0; // The engine reads it also without a result.
	return result;
}

} // namespace petrichor
