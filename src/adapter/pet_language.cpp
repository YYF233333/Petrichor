#include "adapter/pet_language.h"

#include "adapter/pet_script.h"
#include "compiler/lexer.h"
#include "runtime/debugger.h"
#include "runtime/task.h"
#include "runtime/text.h"
#include "runtime/vm.h"

#ifdef TOOLS_ENABLED
#include "adapter/editor/script_compiler.h"

#include <godot_cpp/classes/engine.hpp>

#include <map>
#endif

#include <godot_cpp/classes/file_access.hpp>
#include <godot_cpp/core/error_macros.hpp>

using namespace godot;

namespace petrichor {

PetLanguage *PetLanguage::singleton = nullptr;

PetLanguage::PetLanguage() {
	ERR_FAIL_COND(singleton != nullptr);
	singleton = this;
}

PetLanguage::~PetLanguage() {
	if (singleton == this) {
		singleton = nullptr;
	}
}

String PetLanguage::_get_name() const {
	return "Petrichor";
}

void PetLanguage::_init() {
	debugger::set_language(this);
}

String PetLanguage::_get_type() const {
	return PetScript::get_class_static();
}

String PetLanguage::_get_extension() const {
	return "pet";
}

void PetLanguage::_finish() {
	debugger::set_language(nullptr);
	// Links look their classes up again, as the scripts let go of the old
	// images they kept for them.
	next_link_generation();
	// A static variable or a constant may hold the script again, through an
	// object or a container of its class, and keeps what it preloads. GDScript
	// clears every script still loaded at exit, its constants and static
	// variables with it (modules/gdscript/gdscript.cpp:1343, 1453, 1471,
	// 2239-2265; ed1daf0).
	for (const Ref<PetScript> &script : PetScript::loaded()) {
		script->clear_values();
	}
	std::lock_guard<std::mutex> lock(kept_mutex);
	kept_scripts.clear();
}

void PetLanguage::keep_loaded(const Ref<Script> &p_script) {
	std::lock_guard<std::mutex> lock(kept_mutex);
	if (std::find(kept_scripts.begin(), kept_scripts.end(), p_script) != kept_scripts.end()) {
		return;
	}
	kept_scripts.push_back(p_script);
}

/* Editor */

PackedStringArray PetLanguage::_get_reserved_words() const {
#define PETRICHOR_KEYWORD(m_name, m_text) m_text,
#define PETRICHOR_NOT_KEYWORD(m_name, m_text)
	return PackedStringArray({
			PETRICHOR_TOKENS(PETRICHOR_NOT_KEYWORD, PETRICHOR_KEYWORD, PETRICHOR_NOT_KEYWORD)
			// The other keywords of GDScript and those this language adds (spec
			// §2.2), and built-in constants.
			"match",
			"namespace",
			"preload",
			"trait",
			"void",
			"when",
			"yield",
			"pub",
			"struct",
			"interface",
			"implements",
			"async",
			"None",
			"PI",
			"TAU",
			"INF",
			"NAN",
	});
#undef PETRICHOR_KEYWORD
#undef PETRICHOR_NOT_KEYWORD
}

bool PetLanguage::_is_control_flow_keyword(const String &p_keyword) const {
	static const char *const words[] = {
		"break",
		"continue",
		"elif",
		"else",
		"for",
		"if",
		"match",
		"pass",
		"return",
		"when",
		"while",
	};
	for (const char *word : words) {
		if (p_keyword == word) {
			return true;
		}
	}
	return false;
}

PackedStringArray PetLanguage::_get_comment_delimiters() const {
	return PackedStringArray({ "#" });
}

PackedStringArray PetLanguage::_get_doc_comment_delimiters() const {
	return PackedStringArray({ "##" });
}

PackedStringArray PetLanguage::_get_string_delimiters() const {
	return PackedStringArray({ "\" \"", "' '", "\"\"\" \"\"\"", "''' '''" });
}

// The one built-in template, for every class, as GDScript's empty one
// (modules/gdscript/editor/script_templates/Object/empty.gd; ed1daf0). The
// dialog that creates a script takes the one named Empty when templates are
// off, and the dialog that creates a plugin gives none
// (editor/script/script_create_dialog.cpp:722-736,
// editor/plugins/plugin_config_dialog.cpp:94-99).
static const char *const EMPTY_TEMPLATE = "extends _BASE_\n";

// The words of GDScript's templates (modules/gdscript/gdscript_editor.cpp:113-116),
// indenting with tabs as the formatter does.
Ref<Script> PetLanguage::_make_template(const String &p_template, const String &p_class_name, const String &p_base_class_name) const {
	const String source = (p_template.is_empty() ? String(EMPTY_TEMPLATE) : p_template)
								  .replace("_BASE_", p_base_class_name)
								  .replace("_CLASS_SNAKE_CASE_", p_class_name.to_snake_case())
								  .replace("_CLASS_", p_class_name.to_pascal_case())
								  .replace("_TS_", "\t");
	Ref<PetScript> script;
	script.instantiate();
#ifdef TOOLS_ENABLED
	script->set_loaded(source, compile_script(String(), source, nullptr, false));
#else
	script->set_loaded(source, nullptr);
#endif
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

bool PetLanguage::_is_using_templates() {
	return true;
}

#ifdef TOOLS_ENABLED
// The named functions of the class and of its inner classes by line, an inner
// class's after its name, as GDScript lists them for the script editor's method
// list (modules/gdscript/gdscript_editor.cpp:134-144; ed1daf0).
static void list_functions(const bytecode::Module &p_module, const std::string &p_prefix, std::map<uint32_t, std::string> &r_functions) {
	for (const bytecode::Function &function : p_module.functions) {
		if (!function.is_inherited && !function.is_lambda && function.name[0] != '@') {
			r_functions[function.line] = p_prefix + function.name;
		}
	}
	for (const bytecode::Module &inner : p_module.inner_classes) {
		list_functions(inner, p_prefix + inner.name + ".", r_functions);
	}
}
#endif

Dictionary PetLanguage::_validate(const String &p_script, const String &p_path, bool p_validate_functions, bool p_validate_errors, bool p_validate_warnings, bool p_validate_safe_lines) const {
	Dictionary result;
	Array errors;
	Array warnings;
	PackedStringArray functions;
#ifdef TOOLS_ENABLED
	std::vector<compiler::Diagnostic> diagnostics;
	std::vector<compiler::Diagnostic> warning_diagnostics;
	const std::shared_ptr<const ClassImage> image = compile_script(p_path, p_script, &diagnostics, false, compiler::CheckMode::Program, &warning_diagnostics);
	// Only for a valid script, as GDScript (modules/gdscript/gdscript_editor.cpp:168-201; ed1daf0).
	if (image) {
		std::map<uint32_t, std::string> lines;
		list_functions(image->module, std::string(), lines);
		for (const auto &[line, name] : lines) {
			functions.push_back(to_godot(name + ":" + std::to_string(line)));
		}
	}
	// Those of the scenes are listed, but the script stays valid (architecture §6.4).
	result["valid"] = diagnostics.empty();
	const std::vector<compiler::Diagnostic> placed = analysis().placed_errors(to_utf8(p_path));
	diagnostics.insert(diagnostics.end(), placed.begin(), placed.end());
	for (const compiler::Diagnostic &diagnostic : diagnostics) {
		Dictionary error;
		error["path"] = p_path;
		error["line"] = diagnostic.line;
		error["column"] = diagnostic.column;
		error["message"] = to_godot(diagnostic.message);
		errors.push_back(error);
	}
	// Hints too, the engine having no other place for them; the editor's
	// [Ignore] puts the name into a @warning_ignore above the line
	// (editor/script/script_text_editor.cpp:380-404).
	for (const compiler::Diagnostic &diagnostic : warning_diagnostics) {
		Dictionary warning;
		warning["start_line"] = diagnostic.line;
		warning["end_line"] = diagnostic.line;
		warning["leftmost_column"] = diagnostic.column;
		warning["rightmost_column"] = diagnostic.column;
		warning["code"] = 0;
		warning["string_code"] = to_godot(diagnostic.warning);
		warning["message"] = to_godot(diagnostic.message);
		warnings.push_back(warning);
	}
#else
	result["valid"] = true;
#endif
	result["errors"] = errors;
	result["warnings"] = warnings;
	result["functions"] = functions;
	result["safe_lines"] = PackedInt32Array();
	return result;
}

String PetLanguage::_validate_path(const String &p_path) const {
	return String();
}

bool PetLanguage::_supports_builtin_mode() const {
	return false;
}

bool PetLanguage::_supports_documentation() const {
	return true;
}

bool PetLanguage::_can_inherit_from_file() const {
	return true;
}

// The line of a method of the class, from 1, as GDScript finds one
// (modules/gdscript/gdscript_editor.cpp:225-245; ed1daf0). The dialog that
// connects a signal adds the method only where none is found, and the script
// editor then puts the caret below that line
// (editor/scene/connections_dialog.cpp:1018-1043,
// editor/script/script_text_editor.cpp:437-462).
int32_t PetLanguage::_find_function(const String &p_function, const String &p_code) const {
#ifdef TOOLS_ENABLED
	std::vector<compiler::Diagnostic> errors;
	const std::shared_ptr<const compiler::SourceFile> file = compiler::tokenize(to_utf8(p_code), errors);
	const std::string name = to_utf8(p_function);
	int depth = 0;
	for (size_t i = 0; i + 1 < file->tokens.size(); i++) {
		const compiler::TokenKind kind = file->tokens[i].kind;
		if (kind == compiler::TokenKind::Indent) {
			depth++;
		} else if (kind == compiler::TokenKind::Dedent) {
			depth--;
		} else if (depth == 0 && kind == compiler::TokenKind::Func && file->tokens[i + 1].kind == compiler::TokenKind::Identifier && file->tokens[i + 1].text == name) {
			return file->line(uint32_t(i + 1));
		}
	}
#endif
	return -1;
}

// The method that the dialog connects a signal to, which must be pub (spec
// §10.5). Each argument comes as "name: Type", the types written as this
// language writes them (editor/scene/connections_dialog.cpp:594-656, 1045-1090).
String PetLanguage::_make_function(const String &p_class_name, const String &p_function_name, const PackedStringArray &p_function_args) const {
	PackedStringArray params;
	for (const String &arg : p_function_args) {
		const int64_t colon = arg.find(":");
		params.push_back(colon < 0 ? arg.strip_edges() : arg.substr(0, colon).strip_edges() + ": " + arg.substr(colon + 1).strip_edges());
	}
	return "pub func " + p_function_name + "(" + String(", ").join(params) + ") -> void:\n\tpass\n";
}

bool PetLanguage::_can_make_function() const {
	return true;
}

Error PetLanguage::_open_in_external_editor(const Ref<Script> &p_script, int32_t p_line, int32_t p_column) {
	return ERR_UNAVAILABLE;
}

bool PetLanguage::_overrides_external_editor() {
	return false;
}

Dictionary PetLanguage::_complete_code(const String &p_code, const String &p_path, Object *p_owner) const {
	Array options;
	String call_hint;
	bool force = false;
#ifdef TOOLS_ENABLED
	// By compiler::CompletionKind.
	static const CodeCompletionKind KINDS[] = {
		CODE_COMPLETION_KIND_CLASS,
		CODE_COMPLETION_KIND_FUNCTION,
		CODE_COMPLETION_KIND_SIGNAL,
		CODE_COMPLETION_KIND_VARIABLE,
		CODE_COMPLETION_KIND_MEMBER,
		CODE_COMPLETION_KIND_ENUM,
		CODE_COMPLETION_KIND_CONSTANT,
		CODE_COMPLETION_KIND_NODE_PATH,
		CODE_COMPLETION_KIND_FILE_PATH,
		CODE_COMPLETION_KIND_PLAIN_TEXT,
#if GODOT_VERSION_MINOR >= 7
		CODE_COMPLETION_KIND_KEYWORD,
#else
		// GDScript's keywords before Godot 4.7.
		CODE_COMPLETION_KIND_PLAIN_TEXT,
#endif
	};
	const compiler::Completion found = completion(p_path, to_utf8(p_code));
	call_hint = to_godot(found.call_hint);
	force = found.force;
	for (const compiler::CompletionItem &item : found.items) {
		Dictionary option;
		option["kind"] = KINDS[int(item.kind)];
		const String name = to_godot(item.name);
		const String insert = to_godot(item.insert);
		// As GDScript shows a function, and an override as it goes in
		// (modules/gdscript/gdscript_editor.cpp:1376-1384, 3709-3711).
		option["display"] = item.kind != compiler::CompletionKind::Function ? name : (insert.ends_with("(") ? name + String::utf8("(…)") : insert);
		option["insert_text"] = insert;
		option["font_color"] = Color();
		option["icon"] = Variant();
		option["default_value"] = Variant();
		option["location"] = completion_location(item);
		options.push_back(option);
	}
#endif
	Dictionary result;
	result["result"] = OK;
	result["options"] = options;
	result["force"] = force;
	result["call_hint"] = call_hint;
	return result;
}

Dictionary PetLanguage::_lookup_code(const String &p_code, const String &p_symbol, const String &p_path, Object *p_owner) const {
	Dictionary result;
	result["result"] = ERR_UNAVAILABLE;
	result["type"] = LOOKUP_RESULT_SCRIPT_LOCATION;
#ifdef TOOLS_ENABLED
	// The editor marks the name with U+FFFF (scene/gui/code_edit.cpp:2702).
	const int64_t mark = p_code.find(String::chr(0xFFFF));
	if (mark < 0) {
		return result;
	}
	const std::string before = to_utf8(p_code.substr(0, mark));
	const std::optional<compiler::Lookup> found = lookup_name(p_path, before + to_utf8(p_code.substr(mark + 1)), uint32_t(before.size()));
	if (!found) {
		return result;
	}
	// By compiler::SymbolKind.
	static const LookupResultType TYPES[] = {
		LOOKUP_RESULT_CLASS,
		LOOKUP_RESULT_CLASS_CONSTANT,
		LOOKUP_RESULT_CLASS_PROPERTY,
		LOOKUP_RESULT_CLASS_METHOD,
		LOOKUP_RESULT_CLASS_SIGNAL,
		LOOKUP_RESULT_CLASS_ENUM,
		LOOKUP_RESULT_LOCAL_VARIABLE,
		LOOKUP_RESULT_LOCAL_CONSTANT,
	};
	result["result"] = OK;
	result["type"] = TYPES[int(found->kind)];
	result["class_name"] = to_godot(found->class_name);
	result["class_member"] = to_godot(found->member);
	result["doc_type"] = to_godot(found->type);
	result["description"] = to_godot(found->comment.description);
	result["is_deprecated"] = found->comment.deprecated.has_value();
	result["deprecated_message"] = to_godot(found->comment.deprecated.value_or(std::string()));
	result["is_experimental"] = found->comment.experimental.has_value();
	result["experimental_message"] = to_godot(found->comment.experimental.value_or(std::string()));
	if (!found->path.empty()) {
		const String path = to_godot(found->path);
		result["script"] = load_resource(path);
		result["script_path"] = path;
		result["location"] = found->line;
	}
#endif
	return result;
}

String PetLanguage::_auto_indent_code(const String &p_code, int32_t p_from_line, int32_t p_to_line) const {
	return p_code;
}

// The engine registers the autoloads so (spec §7.3), the game in
// main/main.cpp:4509, 4557 and the editor in
// editor/settings/editor_autoload_settings.cpp:385, 579, 869 (ed1daf0).
void PetLanguage::_add_global_constant(const StringName &p_name, const Variant &p_value) {
	register_autoload(p_name, p_value);
}

void PetLanguage::_add_named_global_constant(const StringName &p_name, const Variant &p_value) {
	register_autoload(p_name, p_value);
}

void PetLanguage::_remove_named_global_constant(const StringName &p_name) {
	register_autoload(p_name, Variant());
}

/* Threads */

void PetLanguage::_thread_enter() {
}

void PetLanguage::_thread_exit() {
}

/* Debugger */

// A value encoded as far as walks go; one nested deeper is no error of the
// program being inspected (spec §3.6).
static Variant shown(const TypeImage &p_type, const uint8_t *p_slot) {
	const Variant value = encode(p_type, p_slot);
	walked_too_deep();
	return value;
}

// Level 0 is the innermost frame of this language on the current thread.
static const StackFrame *frame_at(int32_t p_level) {
	const std::vector<StackFrame> &stack = vm::stack();
	if (p_level < 0 || size_t(p_level) >= stack.size()) {
		return nullptr;
	}
	return &stack[stack.size() - 1 - size_t(p_level)];
}

// A static function has no instance (spec §4.8), and one the engine freed is
// gone for the debugger (§3.3).
static const InstanceStorage *frame_instance(const StackFrame *p_frame) {
	if (!p_frame || p_frame->function->is_static || !p_frame->storage || p_frame->storage->freed) {
		return nullptr;
	}
	return p_frame->storage;
}

String PetLanguage::_debug_get_error() const {
	return debugger::last_error();
}

int32_t PetLanguage::_debug_get_stack_level_count() const {
	return int32_t(vm::stack().size());
}

int32_t PetLanguage::_debug_get_stack_level_line(int32_t p_level) const {
	const StackFrame *frame = frame_at(p_level);
	return frame ? frame->line : -1;
}

String PetLanguage::_debug_get_stack_level_function(int32_t p_level) const {
	const StackFrame *frame = frame_at(p_level);
	return frame ? to_godot(frame->function->name) : String();
}

String PetLanguage::_debug_get_stack_level_source(int32_t p_level) const {
	const StackFrame *frame = frame_at(p_level);
	return frame ? String(frame->image->source) : String();
}

// The members of the frame's instance, as they are.
static void list_members(const StackFrame *p_frame, PackedStringArray &r_names, Array &r_values) {
	const InstanceStorage *instance = frame_instance(p_frame);
	if (!instance) {
		return;
	}
	const ClassImage &image = *(p_frame->self_image ? p_frame->self_image : p_frame->image);
	for (const bytecode::Member &member : image.module.members) {
		r_names.push_back(to_godot(member.name));
		r_values.push_back(shown(image.types[member.type], instance->members + member.offset));
	}
}

// The editor's evaluator gives an expression the frame's locals and the
// globals by name, and runs it on the frame's object, which reads any other
// name through get(), so a pub member only (core/debugger/remote_debugger.cpp:
// 549-620; ed1daf0). The debugger sees every member (spec §10.5): so the
// locals asked for right after the frame's instance, as only the evaluator
// asks, have the members after them. The stack's panel asks for the members
// in between (:496-529), and no other caller asks for the instance.
static thread_local int32_t evaluated_level = -1;

Dictionary PetLanguage::_debug_get_stack_level_locals(int32_t p_level, int32_t p_max_subitems, int32_t p_max_depth) {
	Dictionary result;
	const StackFrame *frame = frame_at(p_level);
	const bool evaluated = evaluated_level == p_level;
	evaluated_level = -1;
	if (!frame) {
		return result;
	}
	PackedStringArray names;
	Array values;
	const uint32_t line = uint32_t(frame->line);
	for (const bytecode::Slot &slot : frame->function->slots) {
		const TypeImage &type = frame->image->types[slot.type];
		const bool in_scope = slot.last_line == 0 || (slot.first_line <= line && line <= slot.last_line);
		if (!slot.name.empty() && in_scope && !is_dead(type, frame->frame + slot.offset)) {
			names.push_back(to_godot(slot.name));
			values.push_back(shown(type, frame->frame + slot.offset));
		}
	}
	if (evaluated) {
		list_members(frame, names, values);
	}
	result["locals"] = names;
	result["values"] = values;
	return result;
}

Dictionary PetLanguage::_debug_get_stack_level_members(int32_t p_level, int32_t p_max_subitems, int32_t p_max_depth) {
	evaluated_level = -1;
	PackedStringArray names;
	Array values;
	list_members(frame_at(p_level), names, values);
	Dictionary result;
	result["members"] = names;
	result["values"] = values;
	return result;
}

// The engine evaluates the editor's expressions on its owner, and leaves the
// break without one (core/debugger/remote_debugger.cpp:549-556, 611; ed1daf0),
// as in GDScript's static functions (modules/gdscript/gdscript_editor.cpp:379-387).
void *PetLanguage::_debug_get_stack_level_instance(int32_t p_level) {
	const InstanceStorage *instance = frame_instance(frame_at(p_level));
	evaluated_level = instance ? p_level : -1;
	return instance ? instance->script_instance : nullptr;
}

Dictionary PetLanguage::_debug_get_globals(int32_t p_max_subitems, int32_t p_max_depth) {
	return Dictionary();
}

String PetLanguage::_debug_parse_stack_level_expression(int32_t p_level, const String &p_expression, int32_t p_max_subitems, int32_t p_max_depth) {
	return String();
}

TypedArray<Dictionary> PetLanguage::_debug_get_current_stack_info() {
	TypedArray<Dictionary> result;
	for (int32_t level = 0; level < _debug_get_stack_level_count(); level++) {
		Dictionary info;
		info["file"] = _debug_get_stack_level_source(level);
		info["func"] = _debug_get_stack_level_function(level);
		info["line"] = _debug_get_stack_level_line(level);
		result.push_back(info);
	}
	return result;
}

/* Reloading */

void PetLanguage::_reload_all_scripts() {
}

// In a game, live reload from the editor (spec §12.4). In the editor, a loaded
// script whose file changed, as after a pull, without a tab or with one
// (editor/editor_node.cpp:1291-1323, core/object/script_language.cpp:200-207;
// ed1daf0). It first takes the workspace's text: the file's, unless a tab or
// the LSP client holds unsaved text. GDScript reads its file
// (modules/gdscript/gdscript.cpp:2556-2559).
static void reload_script(const Ref<PetScript> &p_script) {
#ifdef TOOLS_ENABLED
	if (Engine::get_singleton()->is_editor_hint() && p_script->get_path().begins_with("res://")) {
		if (const std::optional<std::string> text = workspace().script_source(to_utf8(p_script->get_path()))) {
			p_script->set_source_code(to_godot(*text));
		}
	}
#endif
	p_script->reload(true);
}

void PetLanguage::_reload_scripts(const Array &p_scripts, bool p_soft_reload) {
	for (int64_t i = 0; i < p_scripts.size(); i++) {
		const Ref<PetScript> script = p_scripts[i];
		if (script.is_valid()) {
			reload_script(script);
		}
	}
}

void PetLanguage::_reload_tool_script(const Ref<Script> &p_script, bool p_soft_reload) {
	const Ref<PetScript> script = p_script;
	if (script.is_valid()) {
		reload_script(script);
	}
}

/* Loader */

PackedStringArray PetLanguage::_get_recognized_extensions() const {
	return PackedStringArray({ "pet" });
}

TypedArray<Dictionary> PetLanguage::_get_public_functions() const {
	return TypedArray<Dictionary>();
}

Dictionary PetLanguage::_get_public_constants() const {
	return Dictionary();
}

TypedArray<Dictionary> PetLanguage::_get_public_annotations() const {
	return TypedArray<Dictionary>();
}

/* Profiling */

void PetLanguage::_profiling_start() {
}

void PetLanguage::_profiling_stop() {
}

void PetLanguage::_profiling_set_save_native_calls(bool p_enable) {
}

int32_t PetLanguage::_profiling_get_accumulated_data(ScriptLanguageExtensionProfilingInfo *p_info_array, int32_t p_info_max) {
	return 0;
}

int32_t PetLanguage::_profiling_get_frame_data(ScriptLanguageExtensionProfilingInfo *p_info_array, int32_t p_info_max) {
	return 0;
}

void PetLanguage::_frame() {
	tasks::frame();
}

/* Global classes */

bool PetLanguage::_handles_global_class_type(const String &p_type) const {
	return p_type == PetScript::get_class_static();
}

// Only the editor asks; exported games read the list it saved.
Dictionary PetLanguage::_get_global_class_name(const String &p_path) const {
	Dictionary result;
#ifdef TOOLS_ENABLED
	const String source = FileAccess::get_file_as_string(p_path);
	const PetHeader header = parse_header(source);
	if (header.class_name.is_empty()) {
		return result;
	}
	result["name"] = header.class_name;
	result["base_type"] = script_global_base(p_path, source);
	result["icon_path"] = header_icon_path(header, p_path);
	result["is_abstract"] = header.is_abstract;
	result["is_tool"] = false;
#endif
	return result;
}

} // namespace petrichor
