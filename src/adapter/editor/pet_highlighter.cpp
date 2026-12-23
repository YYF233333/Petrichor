#include "adapter/editor/pet_highlighter.h"

#ifdef TOOLS_ENABLED
#include "adapter/pet_language.h"
#include "adapter/text.h"
#include "compiler/builtin_api.h"
#include "compiler/syntax/parser.h"

#include <godot_cpp/classes/class_db_singleton.hpp>
#include <godot_cpp/classes/editor_interface.hpp>
#include <godot_cpp/classes/editor_settings.hpp>
#include <godot_cpp/classes/project_settings.hpp>
#include <godot_cpp/classes/text_edit.hpp>
#include <godot_cpp/variant/typed_array.hpp>

using namespace godot;

namespace petrichor {

String PetHighlighter::_get_name() const {
	return PetLanguage::get_singleton()->_get_name();
}

// The script editor gives a script the highlighter of its language
// (editor/script/script_editor_plugin.cpp:2319-2345; ed1daf0).
PackedStringArray PetHighlighter::_get_supported_languages() const {
	return PackedStringArray({ _get_name() });
}

Ref<EditorSyntaxHighlighter> PetHighlighter::_create() const {
	Ref<PetHighlighter> created;
	created.instantiate();
	return created;
}

void PetHighlighter::_update_cache() {
	const Ref<EditorSettings> settings = EditorInterface::get_singleton()->get_editor_settings();
	const auto setting = [&](const char *p_name) -> Color {
		return settings->get_setting(String("text_editor/theme/highlighting/") + p_name);
	};
	text = get_text_edit()->get_theme_color("font_color");
	symbol = setting("symbol_color");
	number = setting("number_color");
	string = setting("string_color");
	comment = setting("comment_color");
	doc_comment = setting("doc_comment_color");
	function = setting("function_color");
	member = setting("member_variable_color");
	function_definition = setting("gdscript/function_definition_color");
	global_function = setting("gdscript/global_function_color");
	node_path = setting("gdscript/node_path_color");
	node_reference = setting("gdscript/node_reference_color");
	annotation = setting("gdscript/annotation_color");
	string_name = setting("gdscript/string_name_color");

	// As in GDScript's, a type's color wins over a keyword's, and a global
	// function's over both.
	names.clear();
	const PetLanguage *language = PetLanguage::get_singleton();
	const Color keyword = setting("keyword_color");
	const Color control_flow = setting("control_flow_keyword_color");
	for (const String &word : language->_get_reserved_words()) {
		names[utf8_of(word)] = language->_is_control_flow_keyword(word) ? control_flow : keyword;
	}
	const Color engine_type = setting("engine_type_color");
	for (const String &name : ClassDBSingleton::get_singleton()->get_class_list()) {
		names[utf8_of(name)] = engine_type;
	}
	const Color user_type = setting("user_type_color");
	for (const Variant &entry : Array(ProjectSettings::get_singleton()->get_global_class_list())) {
		names[utf8_of(Dictionary(entry).get("class", String()))] = user_type;
	}
	for (const Variant &property : Array(ProjectSettings::get_singleton()->get_property_list())) {
		const String name = Dictionary(property).get("name", String());
		if (name.begins_with("autoload/")) {
			names[utf8_of(name.trim_prefix("autoload/"))] = user_type;
		}
	}
	// Built-in types and global enums.
	const Color base_type = setting("base_type_color");
	std::vector<std::string> types;
	std::vector<std::string> values;
	compiler::builtin::global_names(types, values);
	for (const std::string &name : types) {
		names[name] = compiler::builtin::find_class(name) ? base_type : engine_type;
	}
	names["Variant"] = base_type;
	names["void"] = base_type;
	names["assert"] = global_function;
	names["preload"] = global_function;
	version = -1;
}

namespace {

using compiler::syntax::TokenKind;

bool is_word(TokenKind p_kind) {
	return p_kind == TokenKind::Identifier || (p_kind >= TokenKind::Await && p_kind <= TokenKind::While);
}

// A value can end with this token, so a `%` after it divides.
bool ends_value(TokenKind p_kind) {
	switch (p_kind) {
		case TokenKind::Identifier:
		case TokenKind::Int:
		case TokenKind::Float:
		case TokenKind::String:
		case TokenKind::StringName:
		case TokenKind::NodePath:
		case TokenKind::False:
		case TokenKind::Null:
		case TokenKind::Self:
		case TokenKind::Super:
		case TokenKind::True:
		case TokenKind::ParenClose:
		case TokenKind::BracketClose:
		case TokenKind::BraceClose:
			return true;
		default:
			return false;
	}
}

} // namespace

void PetHighlighter::highlight() const {
	TextEdit *edit = get_text_edit();
	version = edit->get_version();
	lines.clear();
	for (int32_t i = 0; i < edit->get_line_count(); i++) {
		lines.push_back(edit->get_line_with_ime(i));
	}
	line_colors.assign(size_t(lines.size()), {});
	const auto source = compiler::base::SourceText::make(utf8_of(String("\n").join(lines)));
	if (!source) {
		return; // It is too long.
	}
	const auto file = compiler::syntax::parse(compiler::base::FileId(), source);
	const compiler::syntax::TokenArray &tokens = file->tokens;
	TokenKind previous = TokenKind::Newline;
	uint32_t previous_end = 0;
	// A node reference: `$` or a `%` after no value, and the names, strings and `/` right
	// after it.
	bool node_reference_goes_on = false;
	for (compiler::syntax::TokenIndex i = 0; i < tokens.size(); i++) {
		const compiler::base::Span span = tokens.span(i);
		const TokenKind kind = tokens.kind(i);
		if (span.size() == 0) {
			continue;
		}
		const std::string_view token = tokens.text(i);
		Color color = symbol;
		if (kind == TokenKind::Comment) {
			color = comment;
		} else if (kind == TokenKind::DocComment) {
			color = doc_comment;
		} else if (!compiler::syntax::is_trivia(kind)) {
			const compiler::syntax::TokenIndex next = tokens.next_syntax(i);
			const bool adjacent = previous_end == span.begin;
			const bool word = is_word(kind);
			const bool call = next != compiler::syntax::NO_TOKEN && tokens.kind(next) == TokenKind::ParenOpen;
			const bool unique_name = kind == TokenKind::Percent && !ends_value(previous);
			node_reference_goes_on = node_reference_goes_on && adjacent && (word || kind == TokenKind::String || kind == TokenKind::Slash);
			if (node_reference_goes_on || kind == TokenKind::Dollar || unique_name) {
				node_reference_goes_on = true;
				color = node_reference;
			} else if (kind == TokenKind::Int || kind == TokenKind::Float) {
				color = number;
			} else if (kind == TokenKind::String) {
				color = string;
			} else if (kind == TokenKind::StringName) {
				color = string_name;
			} else if (kind == TokenKind::NodePath) {
				color = node_path;
			} else if (kind == TokenKind::At || (word && previous == TokenKind::At && adjacent)) {
				color = annotation;
			} else if (word && previous == TokenKind::Period) {
				color = call ? function : member;
			} else if (word && previous == TokenKind::Func) {
				color = function_definition;
			} else if (word && previous == TokenKind::Signal) {
				color = member;
			} else if (word && call && compiler::builtin::find_utility(token)) {
				color = global_function;
			} else if (word) {
				const auto found = names.find(std::string(token));
				color = found != names.end() ? found->second : (call ? function : text);
			}
			previous = kind;
			previous_end = span.end;
		}
		const compiler::base::SourcePosition begin = file->lines.position(source->text(), span.begin);
		const compiler::base::SourcePosition end = file->lines.position(source->text(), span.end);
		line_colors[begin.line - 1].push_back({ int(begin.column - 1), color });
		// The lines that a string goes on to.
		for (uint32_t line = begin.line; line < end.line; line++) {
			line_colors[line].push_back({ 0, color });
		}
	}
}

Dictionary PetHighlighter::_get_line_syntax_highlighting(int32_t p_line) const {
	const TextEdit *edit = get_text_edit();
	ERR_FAIL_INDEX_V(p_line, edit->get_line_count(), Dictionary());
	// The engine asks again for the lines from an edited one on
	// (scene/resources/syntax_highlighter.cpp:37-66; ed1daf0). An edit changes
	// the version; the input method's text changes only its line
	// (scene/gui/text_edit.cpp:3472-3492).
	if (int64_t(edit->get_version()) != version || p_line >= lines.size() || edit->get_line_with_ime(p_line) != lines[p_line]) {
		highlight();
	}
	Dictionary colors;
	for (const auto &[column, color] : line_colors[p_line]) {
		Dictionary entry;
		entry["color"] = color;
		colors[column] = entry;
	}
	return colors;
}

} // namespace petrichor
#endif
