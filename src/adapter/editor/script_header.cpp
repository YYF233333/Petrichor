#include "adapter/editor/script_header.h"

#ifdef TOOLS_ENABLED
#include "adapter/editor/project_files.h"
#include "adapter/load.h"
#include "adapter/text.h"
#include "compiler/outline/outline.h"
#include "compiler/syntax/parser.h"

#include <godot_cpp/classes/class_db_singleton.hpp>
#include <godot_cpp/classes/file_access.hpp>
#include <godot_cpp/classes/project_settings.hpp>
#include <godot_cpp/variant/typed_array.hpp>

#include <map>
#include <mutex>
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
	// Opening a scene connects its signals before the first build (6b1d992, core/object/object.cpp:1600-1619).
	for (uint32_t i : declarations->children(0)) {
		const auto &d = declarations->decls[i];
		if (d.kind != base::DeclKind::Signal || !d.name.is_valid()) {
			continue;
		}
		for (uint32_t j = 0; j < d.annotation_count; j++) {
			const auto &note = declarations->annotations[d.first_annotation + j];
			if (!note.name.is_valid() || tables.names.text(note.name) != "reflect") {
				continue;
			}
			auto &signal = header.signals.emplace_back();
			signal.first = godot_string(tables.names.text(d.name));
			for (uint32_t k = 0; k < d.param_count; k++) {
				const auto name = declarations->params[d.first_param + k].name;
				if (name.is_valid()) {
					signal.second.emplace_back(godot_string(tables.names.text(name)));
				}
			}
			break;
		}
	}
	if (!cls.icon_path.empty()) {
		header.icon_path = absolute(godot_string(cls.icon_path), p_path);
	}
	if (cls.base.kind == outline::BaseSyntax::Kind::Names && cls.base.names.size() == 1) {
		header.base = godot_string(tables.names.text(cls.base.names[0]));
	} else if (cls.base.kind == outline::BaseSyntax::Kind::Path) {
		const String path = absolute(godot_string(cls.base.path), p_path);
		if (r_seen.insert(path).second && path.get_extension() == "pet" && FileAccess::file_exists(path)) {
			const ScriptHeader above = read(path, FileAccess::get_file_as_string(path), r_seen);
			header.base = above.class_name.is_empty() ? above.base : above.class_name;
			header.signals.insert(header.signals.end(), above.signals.begin(), above.signals.end());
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

namespace {

// What a script extends, as the script writes it: a name, or the path of a file.
struct Above {
	FileStat stat;
	String name;
	String path;
};

Above above(const String &p_path) {
	static std::mutex mutex;
	static std::map<std::string, Above> known;
	const std::lock_guard<std::mutex> lock(mutex);
	Above &found = known[utf8_of(p_path)];
	const FileStat now = file_stat(utf8_of(p_path)).value_or(FileStat());
	if (found.stat != now) {
		found = { now, "RefCounted", String() };
		base::ProjectTables tables;
		if (const auto text = base::SourceText::make(utf8_of(FileAccess::get_file_as_string(p_path)))) {
			const auto file = syntax::parse(tables.paths.intern(utf8_of(p_path)), text);
			const auto declarations = outline::build_outline(*file, tables);
			const outline::BaseSyntax &written = declarations->file_class().base;
			if (written.kind == outline::BaseSyntax::Kind::Names) {
				// The project list has Outer, whose base need not be that of Outer.Inner.
				found.name = written.names.size() == 1 ? godot_string(tables.names.text(written.names[0])) : String();
			} else if (written.kind == outline::BaseSyntax::Kind::Path) {
				found.name = String();
				found.path = absolute(godot_string(written.path), p_path);
			}
		}
	}
	return found;
}

} // namespace

Dictionary global_class(const Array &p_classes, const String &p_name) {
	for (const Variant &each : p_classes) {
		const Dictionary entry = each;
		// The class is a StringName. Variant equality first checks the types (6b1d992,
		// core/object/script_language.cpp:550-555; godot-cpp 7d69bf2, src/variant/variant.cpp:556-559).
		const String name = entry.get("class", String());
		if (name == p_name) {
			return entry;
		}
	}
	return {};
}

bool inherits_script(const String &p_path, const Ref<Script> &p_other) {
	const Array classes = ProjectSettings::get_singleton()->get_global_class_list();
	std::set<String> seen;
	for (String at = p_path; p_other.is_valid() && seen.insert(at).second;) {
		if (at == p_other->get_path()) {
			return true;
		}
		if (at.get_extension() != "pet") {
			const Ref<Script> script = load_resource(at);
			for (Ref<Script> next = script; next.is_valid(); next = next->get_base_script()) {
				if (next == p_other) {
					return true;
				}
			}
			return script.is_null();
		}
		const Above next = above(at);
		if (!next.name.is_empty() && ClassDBSingleton::get_singleton()->class_exists(next.name)) {
			return false;
		}
		at = next.name.is_empty() ? next.path : global_class(classes, next.name).get("path", String()).operator String();
		if (at.is_empty() || !FileAccess::file_exists(at)) {
			return true;
		}
	}
	return p_other.is_valid();
}

String native_base(ScriptHeader &r_header) {
	const Array classes = ProjectSettings::get_singleton()->get_global_class_list();
	String base = r_header.base;
	std::set<String> seen;
	for (int64_t steps = 0; steps <= classes.size(); steps++) {
		if (ClassDBSingleton::get_singleton()->class_exists(base)) {
			return base;
		}
		const Dictionary entry = global_class(classes, base);
		if (entry.is_empty()) {
			break;
		}
		const String path = entry.get("path", String());
		if (path.get_extension() == "pet" && seen.insert(path).second && FileAccess::file_exists(path)) {
			const ScriptHeader above = read(path, FileAccess::get_file_as_string(path), seen);
			r_header.signals.insert(r_header.signals.end(), above.signals.begin(), above.signals.end());
		}
		base = entry.get("base", String());
	}
	return "RefCounted";
}

} // namespace petrichor
#endif
