#include "adapter/editor/script_header.h"

#ifdef TOOLS_ENABLED
#include "adapter/text.h"
#include "compiler/outline/outline.h"
#include "compiler/syntax/parser.h"

#include <godot_cpp/classes/class_db_singleton.hpp>
#include <godot_cpp/classes/file_access.hpp>
#include <godot_cpp/classes/project_settings.hpp>
#include <godot_cpp/variant/typed_array.hpp>

#include <set>

using namespace godot;

namespace petrichor {

namespace base = compiler::base;
namespace outline = compiler::outline;
namespace syntax = compiler::syntax;

namespace {

// A path that a script writes, from its own folder.
String absolute(const String &p_path, const String &p_within) {
	return p_path.is_relative_path() ? p_within.get_base_dir().path_join(p_path).simplify_path() : p_path;
}

ScriptHeader read(const String &p_path, const String &p_source, std::set<String> &r_seen) {
	ScriptHeader header;
	header.base = "RefCounted";
	base::ProjectTables tables;
	const auto text = base::SourceText::make(utf8_of(p_source));
	if (!text) {
		return header;
	}
	const auto file = syntax::parse(tables.paths.intern(utf8_of(p_path)), text);
	const auto declarations = outline::build_outline(*file, tables);
	const outline::ClassHeader &cls = declarations->file_class();
	if (cls.class_name.is_valid()) {
		header.class_name = godot_string(tables.names.text(cls.class_name));
	}
	header.is_abstract = cls.is_abstract;
	header.is_tool = cls.is_tool;
	if (!cls.icon_path.empty()) {
		header.icon_path = absolute(godot_string(cls.icon_path), p_path);
	}
	if (cls.base.kind == outline::BaseSyntax::Kind::Names && !cls.base.names.empty()) {
		// Of a nested class the engine knows nothing, only of the one it stands in.
		header.base = godot_string(tables.names.text(cls.base.names[0]));
	} else if (cls.base.kind == outline::BaseSyntax::Kind::Path) {
		const String path = absolute(godot_string(cls.base.path), p_path);
		if (r_seen.insert(path).second && path.get_extension() == "pet" && FileAccess::file_exists(path)) {
			const ScriptHeader above = read(path, FileAccess::get_file_as_string(path), r_seen);
			header.base = above.class_name.is_empty() ? above.base : above.class_name;
		}
	}
	return header;
}

} // namespace

ScriptHeader read_header(const String &p_path, const String &p_source) {
	std::set<String> seen{ p_path };
	return read(p_path, p_source, seen);
}

int32_t line_of_function(const String &p_source, const String &p_function) {
	base::ProjectTables tables;
	const auto text = base::SourceText::make(utf8_of(p_source));
	if (!text) {
		return -1;
	}
	const auto file = syntax::parse(tables.paths.intern(""), text);
	const auto declarations = outline::build_outline(*file, tables);
	const std::string name = utf8_of(p_function);
	for (const uint32_t place : declarations->children(0)) {
		const outline::Decl &decl = declarations->decls[place];
		if (decl.kind == base::DeclKind::Func && decl.name.is_valid() && tables.names.text(decl.name) == name) {
			return int32_t(file->lines.position(text->text(), file->tokens.offset(decl.name_token)).line);
		}
	}
	return -1;
}

String native_base(const ScriptHeader &p_header) {
	const Array classes = ProjectSettings::get_singleton()->get_global_class_list();
	String base = p_header.base;
	for (int64_t steps = 0; steps <= classes.size(); steps++) {
		if (ClassDBSingleton::get_singleton()->class_exists(base)) {
			return base;
		}
		for (const Variant &each : classes) {
			const Dictionary entry = each;
			if (entry.get("class", String()) == Variant(base)) {
				base = entry.get("base", String());
				break;
			}
		}
	}
	return "RefCounted";
}

} // namespace petrichor
#endif
