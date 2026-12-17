#include "base/support.h"
#include "compiler/names/global_names.h"
#include "compiler/outline/outline.h"
#include "compiler/snapshot/snapshot.h"
#include "compiler/types/type.h"
#include "doctest.h"

#include <algorithm>
#include <cinttypes>
#include <cstddef>
#include <cstdio>
#include <optional>
#include <random>
#include <set>
#include <string>
#include <vector>

// S3, the global name table (compiler/names/global_names.h). Most inputs are
// written by hand as FileClasses and snapshots; file_classes() and the
// positions of the messages are tested on parsed outlines.

// Ends the test case when the check fails. REQUIRE does not: the tests are
// built without exceptions (SConstruct), so it goes on past a failure.
#define CHECK_OR_RETURN(...) \
	do { \
		CHECK(__VA_ARGS__); \
		if (!(__VA_ARGS__)) { \
			return; \
		} \
	} while (false)

namespace {

namespace base = petrichor::compiler::base;
namespace names = petrichor::compiler::names;
namespace outline = petrichor::compiler::outline;
namespace snapshot = petrichor::compiler::snapshot;
namespace types = petrichor::compiler::types;
using petrichor::tests::Tables;

// A file of this language as its outline would give it.
struct Script {
	std::string path;
	std::string class_name; // empty: none
	std::string extends; // empty: none; in quotes: a path; otherwise dotted names
	// Inner classes in source order, as "A" or "A/B" (B inside A), each with
	// its extends.
	std::vector<std::pair<std::string, std::string>> inners;
	bool unsaved = false;

	Script(std::string p_path, std::string p_class_name = "", std::string p_extends = "", std::vector<std::pair<std::string, std::string>> p_inners = {}, bool p_unsaved = false) :
			path(std::move(p_path)), class_name(std::move(p_class_name)), extends(std::move(p_extends)), inners(std::move(p_inners)), unsaved(p_unsaved) {}

	bool operator==(const Script &p_other) const {
		return path == p_other.path && class_name == p_other.class_name && extends == p_other.extends && inners == p_other.inners && unsaved == p_other.unsaved;
	}
};

// A GDScript file, in the engine's global class table if it has a class_name.
struct Foreign {
	std::string path;
	std::string class_name;
};

struct AutoloadSpec {
	std::string name;
	std::string path;
	bool singleton = true; // `*`
};

std::shared_ptr<const snapshot::EngineApiTable> engine_table() {
	std::vector<snapshot::EngineClass> classes;
	for (const char *name : { "Input", "Node", "Node2D", "Node3D", "Object", "RefCounted", "Resource", "Timer" }) {
		snapshot::EngineClass cls;
		cls.name = name;
		cls.parent = std::string(name) == "Object" ? "" : "Object";
		cls.is_singleton = std::string(name) == "Input";
		classes.push_back(cls);
	}
	return std::make_shared<const snapshot::EngineApiTable>(std::move(classes));
}

std::string hex(const base::Fingerprint &p_fingerprint) {
	char text[40];
	std::snprintf(text, sizeof(text), "%016" PRIx64 "%016" PRIx64, p_fingerprint.high, p_fingerprint.low);
	return text;
}

std::vector<std::string> split(const std::string &p_text, char p_separator) {
	std::vector<std::string> parts;
	for (size_t start = 0;;) {
		const size_t end = p_text.find(p_separator, start);
		parts.push_back(p_text.substr(start, end == std::string::npos ? std::string::npos : end - start));
		if (end == std::string::npos) {
			return parts;
		}
		start = end + 1;
	}
}

// A project: its files, the engine's tables and the settings, from which
// the snapshot and each file's FileClasses are made.
struct World {
	Tables t;
	std::shared_ptr<const snapshot::EngineApiTable> engine = engine_table();
	std::vector<Script> scripts;
	std::vector<Foreign> foreign;
	std::vector<std::string> scenes;
	std::vector<AutoloadSpec> autoloads;
	// Rows of this language in the engine's global class table: (name, path).
	std::vector<std::pair<std::string, std::string>> stale;

	base::FileId file(const std::string &p_path) { return t.file(p_path); }
	base::NameId name(const std::string &p_name) { return t.name(p_name); }
	std::string text(base::NameId p_name) const { return std::string(t.tables.names.text(p_name)); }
	std::string text(base::FileId p_file) const { return std::string(t.tables.paths.text(p_file)); }

	// The class at `p_inner` ("" for the file's, "A/B") of the file.
	base::DeclId decl(const std::string &p_path, const std::string &p_inner = "") {
		base::DeclId id = { file(p_path), t.tables.decl_paths.root() };
		if (!p_inner.empty()) {
			for (const std::string &part : split(p_inner, '/')) {
				id.path = t.tables.decl_paths.intern({ id.path, name(part), base::DeclKind::InnerClass, 0 });
			}
		}
		return id;
	}
	types::ClassRef cls(const std::string &p_path, const std::string &p_inner = "") { return types::ClassRef::of_script(decl(p_path, p_inner)); }
	types::ClassRef engine_class(const std::string &p_name) { return types::ClassRef::of_engine(name(p_name)); }

	outline::BaseSyntax base_syntax(const std::string &p_extends) {
		outline::BaseSyntax syntax;
		if (p_extends.empty()) {
			return syntax;
		}
		if (p_extends[0] == '"') {
			syntax.kind = outline::BaseSyntax::Kind::Path;
			syntax.path = p_extends.substr(1, p_extends.size() - 2);
			return syntax;
		}
		syntax.kind = outline::BaseSyntax::Kind::Names;
		for (const std::string &part : split(p_extends, '.')) {
			syntax.names.push_back(name(part));
		}
		return syntax;
	}

	// Locations are made up: the class_name at 11, as after "class_name ",
	// and the inner classes' names 100 bytes apart, in source order.
	std::shared_ptr<const names::FileClasses> classes(const Script &p_script) {
		std::shared_ptr<names::FileClasses> result = std::make_shared<names::FileClasses>();
		result->file = file(p_script.path);
		result->text = base::fingerprint_of(p_script.path + "\n" + p_script.class_name + "\n" + p_script.extends);
		result->shape = result->text;
		if (!p_script.class_name.empty()) {
			result->class_name = name(p_script.class_name);
			result->class_name_location = { result->file, result->text, { 11, uint32_t(11 + p_script.class_name.size()) } };
		}
		result->bases.push_back({ decl(p_script.path), base_syntax(p_script.extends) });
		uint32_t at = 100;
		for (const auto &[inner, extends] : p_script.inners) {
			const base::DeclId id = decl(p_script.path, inner);
			const std::string leaf = inner.substr(inner.rfind('/') + 1);
			result->inner_classes.push_back({ id, name(leaf), { result->file, result->text, { at, at + uint32_t(leaf.size()) } } });
			result->bases.push_back({ id, base_syntax(extends) });
			at += 100;
		}
		return result;
	}

	std::vector<std::shared_ptr<const names::FileClasses>> all() {
		std::vector<std::shared_ptr<const names::FileClasses>> result;
		for (const Script &script : scripts) {
			result.push_back(classes(script));
		}
		return result;
	}

	std::shared_ptr<const snapshot::Snapshot> snapshot_of(uint64_t p_revision = 1) {
		snapshot::SnapshotBuilder builder(t.tables.paths, p_revision, snapshot::Snapshot::View::Editor, engine);
		const auto add = [&](const std::string &p_path, snapshot::FileKind p_kind, bool p_unsaved) {
			snapshot::FileEntry entry;
			entry.path = file(p_path);
			entry.kind = p_kind;
			entry.text = base::SourceText::make(p_path);
			entry.unsaved = p_unsaved;
			builder.set_file(std::move(entry));
		};
		for (const Script &script : scripts) {
			add(script.path, snapshot::FileKind::Script, script.unsaved);
		}
		for (const Foreign &each : foreign) {
			add(each.path, snapshot::FileKind::GDScript, false);
		}
		for (const std::string &scene : scenes) {
			add(scene, snapshot::FileKind::TextScene, false);
		}
		std::vector<snapshot::GlobalClass> rows;
		const auto row = [&](const std::string &p_name, const std::string &p_path, const std::string &p_language) {
			snapshot::GlobalClass entry;
			entry.name = name(p_name);
			entry.path = file(p_path);
			entry.language = p_language;
			entry.base = "Node";
			rows.push_back(entry);
		};
		for (const Foreign &each : foreign) {
			if (!each.class_name.empty()) {
				row(each.class_name, each.path, "GDScript");
			}
		}
		for (const auto &[stale_name, stale_path] : stale) {
			row(stale_name, stale_path, "Petrichor");
		}
		builder.set_global_classes(std::move(rows));
		snapshot::ProjectSettings settings;
		for (const AutoloadSpec &spec : autoloads) {
			snapshot::Autoload autoload;
			autoload.name = name(spec.name);
			autoload.path = file(spec.path);
			autoload.singleton = spec.singleton;
			autoload.is_scene = spec.path.size() > 5 && spec.path.compare(spec.path.size() - 5, 5, ".tscn") == 0;
			settings.autoloads.push_back(autoload);
		}
		builder.set_settings(std::move(settings));
		return builder.build();
	}

	// With `p_instead` in place of the hand-made FileClasses of their files.
	std::shared_ptr<const names::GlobalNames> build(const std::vector<std::shared_ptr<const names::FileClasses>> &p_instead = {}) {
		std::vector<std::shared_ptr<const names::FileClasses>> files = all();
		for (const std::shared_ptr<const names::FileClasses> &replacement : p_instead) {
			for (std::shared_ptr<const names::FileClasses> &each : files) {
				if (each->file == replacement->file) {
					each = replacement;
				}
			}
		}
		return names::GlobalNames::build(*snapshot_of(), files, t.tables);
	}

	// The messages of the file's diagnostics, a line each.
	std::string messages(const names::GlobalNames &p_table, const std::string &p_path) {
		std::string lines;
		for (const base::Diagnostic &diagnostic : p_table.diagnostics(file(p_path))) {
			lines += diagnostic.message + "\n";
		}
		return lines;
	}

	std::set<std::string> name_pool() {
		std::set<std::string> pool = { "Input", "Missing", "Nil", "Node", "Result", "Timer", "Variant", "int" };
		const auto add_extends = [&](const std::string &p_extends) {
			if (!p_extends.empty() && p_extends[0] != '"') {
				for (const std::string &part : split(p_extends, '.')) {
					pool.insert(part);
				}
			}
		};
		for (const Script &script : scripts) {
			if (!script.class_name.empty()) {
				pool.insert(script.class_name);
			}
			add_extends(script.extends);
			for (const auto &[inner, extends] : script.inners) {
				pool.insert(inner.substr(inner.rfind('/') + 1));
				add_extends(extends);
			}
		}
		for (const Foreign &each : foreign) {
			if (!each.class_name.empty()) {
				pool.insert(each.class_name);
			}
		}
		for (const AutoloadSpec &spec : autoloads) {
			pool.insert(spec.name);
		}
		for (const auto &each : stale) {
			pool.insert(each.first);
		}
		return pool;
	}

	std::string class_text(const types::ClassRef &p_class) {
		return p_class.origin == types::ClassRef::Origin::Engine ? "engine " + text(p_class.engine) : base::decl_text(t.tables, p_class.script);
	}

	// Everything the table answers about this world, by text alone, so that
	// two tables are compared whatever their ids.
	std::string describe(const names::GlobalNames &p_table) {
		std::string out;
		for (const std::string &each : name_pool()) {
			out += each + ":";
			for (const names::GlobalName &meaning : p_table.lookup(name(each))) {
				out += " " + std::to_string(int(meaning.kind));
				if (meaning.kind == names::GlobalName::Kind::Class) {
					out += "(" + class_text(meaning.cls) + (meaning.own_language ? ", own)" : ", other)");
				} else if (meaning.kind == names::GlobalName::Kind::EngineClass) {
					out += "(" + class_text(meaning.cls) + ")";
				} else if (meaning.kind == names::GlobalName::Kind::Autoload) {
					out += "(" + std::to_string(meaning.autoload) + ")";
				}
			}
			out += " " + hex(p_table.name_fingerprint(name(each))) + "\n";
		}
		std::set<std::string> paths;
		for (const Script &script : scripts) {
			paths.insert(script.path);
		}
		for (const Foreign &each : foreign) {
			paths.insert(each.path);
		}
		for (const std::string &scene : scenes) {
			paths.insert(scene);
		}
		for (const AutoloadSpec &spec : autoloads) {
			paths.insert(spec.path);
		}
		for (const std::string &path : paths) {
			const base::NameId class_name = p_table.class_name_of(file(path));
			const std::optional<types::ClassRef> by_path = p_table.class_of_path(file(path));
			out += path + ": class_name " + (class_name.is_valid() ? text(class_name) : "-") + ", class " + (by_path ? class_text(*by_path) : "-") + "\n";
			for (const base::Diagnostic &diagnostic : p_table.diagnostics(file(path))) {
				out += "  " + std::to_string(diagnostic.location.span.begin) + " " + diagnostic.message;
				for (const base::Related &related : diagnostic.related) {
					out += " [" + text(related.location.file) + " " + std::to_string(related.location.span.begin) + " " + related.message + "]";
				}
				out += "\n";
			}
		}
		std::vector<types::ClassRef> classes;
		for (const Script &script : scripts) {
			classes.push_back(cls(script.path));
			for (const auto &inner : script.inners) {
				classes.push_back(cls(script.path, inner.first));
			}
		}
		for (const Foreign &each : foreign) {
			classes.push_back(cls(each.path));
		}
		for (const char *each : { "Node", "Object", "RefCounted", "Resource", "Timer" }) {
			classes.push_back(engine_class(each));
		}
		std::set<std::string> lines;
		for (const types::ClassRef &each : classes) {
			std::string line = class_text(each);
			if (each.origin == types::ClassRef::Origin::Script) {
				const names::BaseRef resolved = p_table.base_of(each.script);
				line += " base " + std::to_string(int(resolved.kind)) + "/" + std::to_string(int(resolved.route)) + "/" + std::to_string(int(resolved.written));
				if (resolved.kind == names::BaseRef::Kind::Class) {
					line += " " + class_text(resolved.cls);
				}
			}
			line += "; subclasses";
			for (const base::DeclId &subclass : p_table.direct_subclasses(each)) {
				line += " " + base::decl_text(t.tables, subclass);
			}
			line += "; files";
			for (const base::FileId &subclass_file : p_table.subclass_files(each)) {
				line += " " + text(subclass_file);
			}
			lines.insert(line);
		}
		for (const std::string &line : lines) {
			out += line + "\n";
		}
		for (uint32_t i = 0; i < autoloads.size(); i++) {
			const names::AutoloadTarget target = p_table.autoload_target(i);
			out += "autoload " + std::to_string(i) + ": " + std::to_string(int(target.kind));
			if (target.kind == names::AutoloadTarget::Kind::Script) {
				out += " " + class_text(target.cls);
			} else if (target.kind == names::AutoloadTarget::Kind::SceneRoot) {
				out += " " + text(target.scene);
			}
			out += "\n";
		}
		return out;
	}
};

// The project of the old test of class names (test_classes.cpp:16-120, the
// parts that test reads).
void classes_project(World &r_world) {
	r_world.scripts = { { "res://weapon.pet", "Weapon", "Resource" }, { "res://audio.pet", "", "Node" } };
	r_world.foreign = { { "res://legacy.gd", "Legacy" } };
	r_world.autoloads = { { "Audio", "res://audio.pet" } };
	// The old test listed the file itself under this name; a row of this
	// language is replaced by the outlines now, so it is no other class.
	r_world.stale = { { "Here", "res://test.pet" } };
}

// A bit of everything: conflicts among three files and with another
// language, inner classes, bases of every route, a cycle, autoloads of each
// target, a stale row.
void sample(World &r_world) {
	r_world.scripts = {
		{ "res://a.pet", "Shared", "Node", { { "Inner", "Shared" }, { "Inner/Deep", "Inner" }, { "Timer", "" } } },
		{ "res://b.pet", "Shared", "\"a.pet\"" },
		{ "res://c.pet", "Shared", "Shared.Inner" },
		{ "res://d.pet", "Legacy", "Legacy" },
		{ "res://e.pet", "", "\"res://d.pet\"", { { "Result", "Timer" } } },
		{ "res://one.pet", "One", "Two" },
		{ "res://two.pet", "Two", "One" },
		{ "res://u.pet", "Audio", "Missing", {}, true },
	};
	r_world.foreign = { { "res://legacy.gd", "Legacy" }, { "res://plain.gd", "" } };
	r_world.scenes = { "res://main.tscn" };
	r_world.autoloads = { { "Audio", "res://e.pet" }, { "Hud", "res://main.tscn" }, { "Quiet", "res://a.pet", false }, { "Gone", "res://gone.pet" } };
	r_world.stale = { { "Stale", "res://a.pet" } };
}

} // namespace

// Spec §4.1; the messages and their order are the old compiler's
// (checker_names.cpp:199-236), whose test this ports with its inputs and
// expectations (test_classes.cpp:142-158).
TEST_CASE("a class_name is no name of the engine, the language, an autoload or another class") {
	const auto named = [](const std::string &p_name) {
		World world;
		classes_project(world);
		world.scripts.push_back({ "res://test.pet", p_name, "Node" });
		return world.messages(*world.build(), "res://test.pet");
	};
	CHECK(named("Timer") == "\"Timer\" is the name of an engine class.\n");
	CHECK(named("Vector2") == "\"Vector2\" is the name of a built-in type.\n");
	CHECK(named("Result") == "\"Result\" is the name of a standard type of this language; rename the class.\n");
	CHECK(named("CancelReason") == "\"CancelReason\" is the name of a standard type of this language; rename the class.\n");
	CHECK(named("Audio") == "\"Audio\" is the name of an autoload.\n");
	CHECK(named("Weapon") == "\"Weapon\" is already the class_name of res://weapon.pet.\n");
	CHECK(named("Legacy") == "\"Legacy\" is already the class_name of res://legacy.gd.\n");
	CHECK(named("Here").empty());
	// Variant is a built-in type of the language (spec §3; types::BuiltinType
	// and Variant, global_names.h).
	CHECK(named("Variant") == "\"Variant\" is the name of a built-in type.\n");

	// An inner class is no global name: it may hide a standard type or an
	// autoload as the nearer name (spec §11.1).
	World nearer;
	classes_project(nearer);
	nearer.scripts.push_back({ "res://test.pet", "", "Node", { { "Result", "" }, { "Audio", "" } } });
	CHECK(nearer.messages(*nearer.build(), "res://test.pet").empty());
	World other;
	classes_project(other);
	other.scripts.push_back({ "res://test.pet", "", "Node", { { "Weapon", "" } } });
	CHECK(other.messages(*other.build(), "res://test.pet") == "\"Weapon\" is already the class_name of res://weapon.pet.\n");
}

// The same through the parser and the outline, with the positions the old
// tests pin (test_classes.cpp:146, 151, 157; test_inner_classes.cpp:231).
TEST_CASE("a class name's conflict is reported at the name") {
	const auto lines_of = [](const std::string &p_text) {
		World world;
		classes_project(world);
		world.scripts.push_back({ "res://test.pet" });
		const std::shared_ptr<const petrichor::compiler::syntax::ParsedFile> parsed = petrichor::tests::parse_text(world.t, p_text);
		const std::shared_ptr<const outline::Outline> outlined = outline::build_outline(*parsed, world.t.tables);
		const std::shared_ptr<const names::GlobalNames> table = world.build({ names::file_classes(*parsed, *outlined, world.t.tables) });
		std::string lines;
		for (const base::Diagnostic &diagnostic : table->diagnostics(world.file("res://test.pet"))) {
			const base::SourcePosition at = parsed->lines.position(parsed->text().text(), diagnostic.location.span.begin);
			lines += std::to_string(at.line) + ":" + std::to_string(at.column) + ": " + diagnostic.message + "\n";
		}
		return lines;
	};
	CHECK(lines_of("class_name Timer\nextends Node\n") == "1:12: \"Timer\" is the name of an engine class.\n");
	CHECK(lines_of("class_name Weapon\nextends Node\n") == "1:12: \"Weapon\" is already the class_name of res://weapon.pet.\n");
	CHECK(lines_of("extends Node\nclass Weapon:\n\tpass\n") == "2:7: \"Weapon\" is already the class_name of res://weapon.pet.\n");
	CHECK(lines_of("extends Node\nclass Node3D:\n\tpass\n") == "2:7: \"Node3D\" is the name of an engine class.\n");
}

// Spec §4.1 makes two classes of one name an error without saying where; it
// is reported in each file, since no order of registering may decide it.
// Old error: the old compiler compared a class_name with the one file the
// engine's global class table lists for it (checker_names.cpp:228-231), so
// the listed file compiled without one.
TEST_CASE("two files of this language with one class_name both report it, each naming the other") {
	World world;
	world.scripts = { { "res://b.pet", "Shared" }, { "res://a.pet", "Shared" } };
	const std::shared_ptr<const names::GlobalNames> table = world.build();
	CHECK(world.messages(*table, "res://a.pet") == "\"Shared\" is already the class_name of res://b.pet.\n");
	CHECK(world.messages(*table, "res://b.pet") == "\"Shared\" is already the class_name of res://a.pet.\n");
	const std::vector<base::Diagnostic> &in_a = table->diagnostics(world.file("res://a.pet"));
	CHECK_OR_RETURN(in_a.size() == 1);
	CHECK(in_a[0].severity == base::Severity::Error);
	CHECK(in_a[0].location.file == world.file("res://a.pet"));
	CHECK(in_a[0].location.span == base::Span{ 11, 17 });
	CHECK_OR_RETURN(in_a[0].related.size() == 1);
	CHECK(in_a[0].related[0].location.file == world.file("res://b.pet"));

	// Three: one error each, naming the first other by path; the others are
	// related places.
	World three;
	three.scripts = { { "res://c.pet", "Shared" }, { "res://b.pet", "Shared" }, { "res://a.pet", "Shared" } };
	const std::shared_ptr<const names::GlobalNames> table3 = three.build();
	CHECK(three.messages(*table3, "res://a.pet") == "\"Shared\" is already the class_name of res://b.pet.\n");
	CHECK(three.messages(*table3, "res://b.pet") == "\"Shared\" is already the class_name of res://a.pet.\n");
	CHECK(three.messages(*table3, "res://c.pet") == "\"Shared\" is already the class_name of res://a.pet.\n");
	const std::vector<base::Diagnostic> &in_c = table3->diagnostics(three.file("res://c.pet"));
	CHECK_OR_RETURN(in_c.size() == 1);
	CHECK_OR_RETURN(in_c[0].related.size() == 2);
	CHECK(in_c[0].related[0].location.file == three.file("res://a.pet"));
	CHECK(in_c[0].related[1].location.file == three.file("res://b.pet"));
}

// Old error: two unsaved files never met. Each looked its name up in the
// engine's table (checker_names.cpp:228), which lists neither, as an
// unsaved class_name was seen only in its own file (script_classes.cpp:396-401).
TEST_CASE("two unsaved files with one class_name both report it") {
	World world;
	world.scripts = { { "res://a.pet", "Draft", "", {}, true }, { "res://b.pet", "Draft", "", {}, true } };
	const std::shared_ptr<const names::GlobalNames> table = world.build();
	CHECK(world.messages(*table, "res://a.pet") == "\"Draft\" is already the class_name of res://b.pet.\n");
	CHECK(world.messages(*table, "res://b.pet") == "\"Draft\" is already the class_name of res://a.pet.\n");
}

// Spec §4.1 lists other languages' classes among the names a class_name may
// not take; their files are not this compiler's to report in.
TEST_CASE("a class_name of another language's class is reported in this language's file only") {
	World world;
	world.scripts = { { "res://mine.pet", "Legacy" } };
	world.foreign = { { "res://legacy.gd", "Legacy" } };
	const std::shared_ptr<const names::GlobalNames> table = world.build();
	CHECK(world.messages(*table, "res://mine.pet") == "\"Legacy\" is already the class_name of res://legacy.gd.\n");
	CHECK(table->diagnostics(world.file("res://legacy.gd")).empty());
}

// The old rule for inner classes (checker_names.cpp:213-220, 276-278): not a
// built-in type, an engine class or another file's class_name, at any depth;
// a standard type's or an autoload's name is allowed (test_classes.cpp:154-156),
// and the file's own class_name is S4's "already declared" (test_classes.cpp:165).
TEST_CASE("an inner class's name is checked against built-in types, engine classes and other files' class_names") {
	World world;
	world.scripts = {
		{ "res://weapon.pet", "Weapon" },
		{ "res://test.pet", "Own", "Node", { { "Vector2", "" }, { "Timer", "" }, { "Weapon", "" }, { "Own", "" }, { "Result", "" }, { "Audio", "" }, { "Deep", "" }, { "Deep/Weapon", "" } } },
	};
	world.autoloads = { { "Audio", "res://weapon.pet" } };
	const std::shared_ptr<const names::GlobalNames> table = world.build();
	CHECK(world.messages(*table, "res://test.pet") ==
			"\"Vector2\" is the name of a built-in type.\n"
			"\"Timer\" is the name of an engine class.\n"
			"\"Weapon\" is already the class_name of res://weapon.pet.\n"
			"\"Weapon\" is already the class_name of res://weapon.pet.\n");
	// The class_name side has no inner class to name: it reports nothing.
	CHECK(world.messages(*table, "res://weapon.pet").empty());
}

// The engine's table follows saved files and the last scan; this language's
// classes come from the outlines of the view (global_names.h; old: an
// unsaved class_name was seen only in its own file, script_classes.cpp:396-401).
TEST_CASE("this language's rows of the engine's class table are ignored, and an unsaved class_name is seen everywhere") {
	World world;
	world.scripts = { { "res://a.pet", "Renamed" }, { "res://b.pet", "Old" }, { "res://u.pet", "Fresh", "", {}, true }, { "res://v.pet", "", "Fresh" } };
	world.stale = { { "Old", "res://a.pet" }, { "Ghost", "res://gone.pet" } };
	const std::shared_ptr<const names::GlobalNames> table = world.build();
	const std::vector<names::GlobalName> &old_name = table->lookup(world.name("Old"));
	CHECK_OR_RETURN(old_name.size() == 1);
	CHECK(old_name[0].kind == names::GlobalName::Kind::Class);
	CHECK(old_name[0].own_language);
	CHECK(old_name[0].cls == world.cls("res://b.pet"));
	CHECK(world.messages(*table, "res://b.pet").empty());
	CHECK(table->lookup(world.name("Ghost")).empty());
	CHECK(table->class_name_of(world.file("res://a.pet")) == world.name("Renamed"));

	const std::vector<names::GlobalName> &fresh = table->lookup(world.name("Fresh"));
	CHECK_OR_RETURN(fresh.size() == 1);
	CHECK(fresh[0].cls == world.cls("res://u.pet"));
	const names::BaseRef extended = table->base_of(world.decl("res://v.pet"));
	CHECK(extended.kind == names::BaseRef::Kind::Class);
	CHECK(extended.route == names::BaseRef::Route::GlobalName);
	CHECK(extended.cls == world.cls("res://u.pet"));
}

// Spec §11.1: an autoload name is a global identifier; only `*` makes an
// autoload an engine singleton, and only those did the old compiler count
// (scene_index.cpp:866-877).
TEST_CASE("only an autoload with * is a global name") {
	World world;
	world.scripts = { { "res://star.pet" }, { "res://plain.pet" }, { "res://a.pet", "Star" }, { "res://b.pet", "Plain" } };
	world.autoloads = { { "Star", "res://star.pet", true }, { "Plain", "res://plain.pet", false } };
	const std::shared_ptr<const names::GlobalNames> table = world.build();
	const std::vector<names::GlobalName> &star = table->lookup(world.name("Star"));
	CHECK_OR_RETURN(star.size() == 2);
	CHECK(star[0].kind == names::GlobalName::Kind::Class);
	CHECK(star[1].kind == names::GlobalName::Kind::Autoload);
	CHECK(star[1].autoload == 0u);
	CHECK(world.messages(*table, "res://a.pet") == "\"Star\" is the name of an autoload.\n");
	const std::vector<names::GlobalName> &plain = table->lookup(world.name("Plain"));
	CHECK_OR_RETURN(plain.size() == 1);
	CHECK(plain[0].kind == names::GlobalName::Kind::Class);
	CHECK(world.messages(*table, "res://b.pet").empty());
}

// Spec §11.1: an autoload's name in a type names the class of its script.
// Old error: the type of a GDScript autoload was named after the autoload
// (checker.cpp:1002) and types compared by name (types.h:142), so with
// autoload Export of the script whose class_name is ExportManager,
// `func f(a: Array[Export]) -> Array[ExportManager]: return a` failed with
// "Cannot return a value of type Array[ExportManager] as Array[ExportManager].",
// and so did the reverse.
TEST_CASE("one class has one identity by class_name, autoload, preload and as a base") {
	World world;
	world.foreign = { { "res://export_manager.gd", "ExportManager" } };
	world.scripts = {
		{ "res://manager.pet", "Manager", "Node" },
		{ "res://by_name.pet", "", "ExportManager" },
		{ "res://by_path.pet", "", "\"export_manager.gd\"" },
		{ "res://mine_by_name.pet", "", "Manager" },
		{ "res://mine_by_path.pet", "", "\"res://manager.pet\"" },
	};
	world.autoloads = { { "Export", "res://export_manager.gd" }, { "Mgr", "res://manager.pet" } };
	const std::shared_ptr<const names::GlobalNames> table = world.build();
	types::TypeTable type_table(world.t.tables);
	const auto one_identity = [&](const std::string &p_class_name, const std::string &p_autoload, uint32_t p_index, const std::string &p_path, const std::string &p_by_name, const std::string &p_by_path) {
		const std::vector<names::GlobalName> &named = table->lookup(world.name(p_class_name));
		CHECK_OR_RETURN(named.size() == 1);
		CHECK_OR_RETURN(named[0].kind == names::GlobalName::Kind::Class);
		const std::vector<names::GlobalName> &autoload = table->lookup(world.name(p_autoload));
		CHECK_OR_RETURN(autoload.size() == 1);
		CHECK(autoload[0].kind == names::GlobalName::Kind::Autoload);
		CHECK(autoload[0].autoload == p_index);
		const names::AutoloadTarget target = table->autoload_target(p_index);
		CHECK_OR_RETURN(target.kind == names::AutoloadTarget::Kind::Script);
		const std::optional<types::ClassRef> preloaded = table->class_of_path(world.file(p_path));
		CHECK_OR_RETURN(preloaded.has_value());
		const names::BaseRef by_name = table->base_of(world.decl(p_by_name));
		const names::BaseRef by_path = table->base_of(world.decl(p_by_path));
		CHECK_OR_RETURN(by_name.kind == names::BaseRef::Kind::Class);
		CHECK_OR_RETURN(by_path.kind == names::BaseRef::Kind::Class);
		const types::TypeId array = type_table.array(type_table.class_type(named[0].cls));
		for (const types::ClassRef &route : { named[0].cls, target.cls, *preloaded, by_name.cls, by_path.cls }) {
			CHECK(route == world.cls(p_path));
			CHECK(type_table.array(type_table.class_type(route)) == array);
		}
	};
	one_identity("ExportManager", "Export", 0, "res://export_manager.gd", "res://by_name.pet", "res://by_path.pet");
	one_identity("Manager", "Mgr", 1, "res://manager.pet", "res://mine_by_name.pet", "res://mine_by_path.pet");
}

// The old order (script_classes.cpp:379-421): a path, made absolute against
// the file's directory; a name without a dot that is an engine class; the
// first part as an inner class of the classes around, nearest first; as the
// file's own class_name; as a global class name; each further part an inner
// class of the one before, named whether or not it is declared.
TEST_CASE("a base resolves by the old order") {
	World world;
	const std::string test = "res://dir/test.pet";
	world.scripts = {
		{ "res://weapon.pet", "Weapon" },
		{ test, "Own", "Weapon", { { "X", "" }, { "Own", "" }, { "Timer", "" }, { "B", "" }, { "B/X", "" }, { "B/C", "X" }, { "B/G", "Own" }, { "D", "X" }, { "E", "Timer" }, { "F", "Weapon" }, { "H", "Weapon.Blade" }, { "I", "X.Y" }, { "J", "Legacy" }, { "K", "\"../lib/base.pet\"" }, { "L", "\"./sib.pet\"" }, { "M", "\"res://a/../abs.pet\"" }, { "N", "Missing" }, { "O", "Node.Inner" }, { "P", "Timer.Inner" } } },
		{ "res://own.pet", "Mine", "Mine", { { "Q", "Mine" } } },
		{ "res://other_mine.pet", "Mine" },
	};
	world.foreign = { { "res://legacy.gd", "Legacy" } };
	const std::shared_ptr<const names::GlobalNames> table = world.build();
	using Route = names::BaseRef::Route;
	const auto base_is = [&](const std::string &p_path, const std::string &p_inner, Route p_route, const types::ClassRef &p_class) {
		INFO(p_path, " ", p_inner);
		const names::BaseRef resolved = table->base_of(world.decl(p_path, p_inner));
		CHECK(resolved.kind == names::BaseRef::Kind::Class);
		CHECK(resolved.route == p_route);
		CHECK(resolved.cls == p_class);
	};
	base_is(test, "", Route::GlobalName, world.cls("res://weapon.pet"));
	base_is(test, "B/C", Route::InnerAround, world.cls(test, "B/X"));
	base_is(test, "B/G", Route::InnerAround, world.cls(test, "Own"));
	base_is(test, "D", Route::InnerAround, world.cls(test, "X"));
	base_is(test, "E", Route::EngineName, world.engine_class("Timer"));
	base_is(test, "F", Route::GlobalName, world.cls("res://weapon.pet"));
	base_is(test, "H", Route::GlobalName, world.cls("res://weapon.pet", "Blade"));
	base_is(test, "I", Route::InnerAround, world.cls(test, "X/Y"));
	base_is(test, "J", Route::GlobalName, world.cls("res://legacy.gd"));
	base_is(test, "K", Route::Path, world.cls("res://lib/base.pet"));
	base_is(test, "L", Route::Path, world.cls("res://dir/sib.pet"));
	base_is(test, "M", Route::Path, world.cls("res://abs.pet"));
	base_is(test, "P", Route::InnerAround, world.cls(test, "Timer/Inner"));
	base_is("res://own.pet", "Q", Route::OwnClassName, world.cls("res://own.pet"));
	base_is("res://own.pet", "", Route::OwnClassName, world.cls("res://own.pet"));
	CHECK(table->base_of(world.decl(test, "N")).kind == names::BaseRef::Kind::Unresolved);
	CHECK(table->base_of(world.decl(test, "O")).kind == names::BaseRef::Kind::Unresolved);
	CHECK(table->base_of(world.decl(test, "X")).kind == names::BaseRef::Kind::Default);
	CHECK(table->base_of(world.decl(test, "K")).written == outline::BaseSyntax::Kind::Path);
	CHECK(table->base_of(world.decl(test, "D")).written == outline::BaseSyntax::Kind::Names);
}

TEST_CASE("subclasses are found through other files, and an inheritance cycle ends the walk") {
	World world;
	world.scripts = {
		{ "res://a.pet", "A", "Node" },
		{ "res://b.pet", "B", "A", { { "Inner", "B" } } },
		{ "res://c.pet", "", "B" },
		{ "res://d.pet", "D", "E" },
		{ "res://e.pet", "E", "D" },
		{ "res://f.pet", "", "\"f.pet\"" },
	};
	const std::shared_ptr<const names::GlobalNames> table = world.build();
	const auto subclasses = [&](const types::ClassRef &p_class) {
		std::string out;
		for (const base::DeclId &subclass : table->direct_subclasses(p_class)) {
			out += base::decl_text(world.t.tables, subclass) + " ";
		}
		return out;
	};
	const auto files = [&](const types::ClassRef &p_class) {
		std::string out;
		for (const base::FileId &file : table->subclass_files(p_class)) {
			out += world.text(file) + " ";
		}
		return out;
	};
	CHECK(subclasses(world.engine_class("Node")) == base::decl_text(world.t.tables, world.decl("res://a.pet")) + " ");
	CHECK(subclasses(world.cls("res://b.pet")) == base::decl_text(world.t.tables, world.decl("res://b.pet", "Inner")) + " " + base::decl_text(world.t.tables, world.decl("res://c.pet")) + " ");
	CHECK(files(world.cls("res://a.pet")) == "res://b.pet res://c.pet ");
	CHECK(files(world.cls("res://d.pet")) == "res://d.pet res://e.pet ");
	CHECK(files(world.cls("res://f.pet")) == "res://f.pet ");
	CHECK(files(world.cls("res://c.pet")).empty());
}

// Target architecture §9 row 10: ids follow thread scheduling, so nothing
// the table gives may follow them or the order files came in.
TEST_CASE("the global name table follows no order of files and no ids") {
	World first;
	sample(first);
	World second;
	for (int i = 0; i < 40; i++) {
		second.name("decoy" + std::to_string(i));
		second.file("res://decoy" + std::to_string(i) + ".pet");
	}
	sample(second);
	const std::set<std::string> pool = second.name_pool();
	for (auto each = pool.rbegin(); each != pool.rend(); ++each) {
		second.name(*each);
	}
	for (auto script = second.scripts.rbegin(); script != second.scripts.rend(); ++script) {
		for (auto inner = script->inners.rbegin(); inner != script->inners.rend(); ++inner) {
			second.decl(script->path, inner->first);
		}
	}
	std::vector<std::shared_ptr<const names::FileClasses>> reversed = second.all();
	std::reverse(reversed.begin(), reversed.end());
	const std::shared_ptr<const names::GlobalNames> table = names::GlobalNames::build(*first.snapshot_of(), first.all(), first.t.tables);
	const std::string expected = first.describe(*table);
	CHECK(second.describe(*names::GlobalNames::build(*second.snapshot_of(), reversed, second.t.tables)) == expected);
	std::mt19937 random(7);
	for (int round = 0; round < 8; round++) {
		std::vector<std::shared_ptr<const names::FileClasses>> shuffled = first.all();
		std::shuffle(shuffled.begin(), shuffled.end(), random);
		CHECK(first.describe(*names::GlobalNames::build(*first.snapshot_of(), shuffled, first.t.tables)) == expected);
	}
}

// update() is defined as equal to build() over the same inputs
// (global_names.h).
TEST_CASE("update() gives what build() gives, over random edits") {
	World world;
	std::mt19937 random(20261218);
	const std::vector<std::string> paths = { "res://f0.pet", "res://f1.pet", "res://f2.pet", "res://f3.pet", "res://f4.pet", "res://f5.pet" };
	const std::vector<std::string> class_names = { "", "A", "B", "C", "Node", "Result", "Audio", "Legacy", "X" };
	const std::vector<std::string> base_names = { "A", "B", "C", "Node", "Timer", "Legacy", "X" };
	const std::vector<std::string> inner_names = { "X", "Y", "A" };
	const auto pick = [&](const std::vector<std::string> &p_from) { return p_from[random() % p_from.size()]; };
	const auto any_extends = [&]() -> std::string {
		switch (random() % 6) {
			case 0:
				return "";
			case 1:
				return pick(base_names);
			case 2:
				return pick(base_names) + "." + pick(inner_names);
			case 3:
				return "\"" + pick(paths) + "\"";
			case 4:
				return "\"" + pick(paths).substr(6) + "\"";
			default:
				return pick(inner_names);
		}
	};
	world.foreign = { { "res://legacy.gd", "Legacy" } };
	world.autoloads = { { "Audio", "res://f0.pet" } };
	world.scripts = { { "res://f0.pet", "A" }, { "res://f1.pet", "B", "A" } };
	std::shared_ptr<const names::GlobalNames> table = world.build();
	for (int step = 0; step < 300; step++) {
		const std::vector<Script> before = world.scripts;
		Script &script = world.scripts[random() % world.scripts.size()];
		switch (random() % 8) {
			case 0:
				script.class_name = pick(class_names);
				break;
			case 1:
				script.extends = any_extends();
				break;
			case 2: {
				const std::string parent = script.inners.empty() || random() % 2 ? std::string() : script.inners[random() % script.inners.size()].first + "/";
				const std::string inner = parent + pick(inner_names);
				if (std::none_of(script.inners.begin(), script.inners.end(), [&](const auto &p_each) { return p_each.first == inner; })) {
					script.inners.push_back({ inner, any_extends() });
				}
			} break;
			case 3:
				if (!script.inners.empty()) {
					const std::string gone = script.inners[random() % script.inners.size()].first;
					script.inners.erase(std::remove_if(script.inners.begin(), script.inners.end(), [&](const auto &p_each) { return p_each.first == gone || p_each.first.rfind(gone + "/", 0) == 0; }), script.inners.end());
				}
				break;
			case 4:
				if (world.scripts.size() > 1) {
					world.scripts.erase(world.scripts.begin() + std::ptrdiff_t(random() % world.scripts.size()));
				}
				break;
			case 5: {
				const std::string path = pick(paths);
				if (std::none_of(world.scripts.begin(), world.scripts.end(), [&](const Script &p_each) { return p_each.path == path; })) {
					world.scripts.push_back({ path, pick(class_names), any_extends() });
				}
			} break;
			case 6:
				world.foreign[0].class_name = world.foreign[0].class_name == "Legacy" ? "A" : "Legacy";
				break;
			default:
				world.autoloads[0].singleton = !world.autoloads[0].singleton;
				world.autoloads[0].path = pick(paths);
				break;
		}
		std::vector<std::shared_ptr<const names::FileClasses>> changed;
		std::vector<base::FileId> removed;
		for (const Script &now : world.scripts) {
			const auto was = std::find_if(before.begin(), before.end(), [&](const Script &p_each) { return p_each.path == now.path; });
			if (was == before.end() || !(*was == now)) {
				changed.push_back(world.classes(now));
			}
		}
		for (const Script &was : before) {
			if (std::none_of(world.scripts.begin(), world.scripts.end(), [&](const Script &p_each) { return p_each.path == was.path; })) {
				removed.push_back(world.file(was.path));
			}
		}
		const std::shared_ptr<const snapshot::Snapshot> now = world.snapshot_of(uint64_t(step) + 2);
		table = table->update(*now, changed, removed, world.t.tables);
		const std::string updated = world.describe(*table);
		const std::string built = world.describe(*names::GlobalNames::build(*now, world.all(), world.t.tables));
		INFO("step ", step);
		CHECK_OR_RETURN(updated == built);
	}
}

// What S4 and S6 record of a name they looked up (target architecture §8.2
// step 4): a change to one file's class_name must reach the readers of the
// two names and no others.
TEST_CASE("changing a class_name changes the fingerprints of the old and the new name only") {
	World world;
	sample(world);
	const std::shared_ptr<const names::GlobalNames> before = world.build();
	std::set<std::string> pool = world.name_pool();
	pool.insert("Renamed");
	std::vector<base::Fingerprint> prints;
	for (const std::string &each : pool) {
		prints.push_back(before->name_fingerprint(world.name(each)));
	}
	Script &renamed = *std::find_if(world.scripts.begin(), world.scripts.end(), [](const Script &p_each) { return p_each.path == "res://d.pet"; });
	CHECK_OR_RETURN(renamed.class_name == "Legacy");
	renamed.class_name = "Renamed";
	const std::shared_ptr<const names::GlobalNames> after = before->update(*world.snapshot_of(2), { world.classes(renamed) }, {}, world.t.tables);
	size_t i = 0;
	for (const std::string &each : pool) {
		INFO(each);
		const bool changed = after->name_fingerprint(world.name(each)) != prints[i];
		CHECK(changed == (each == "Legacy" || each == "Renamed"));
		i++;
	}
}

TEST_CASE("file_classes() takes the class_name, every inner class and every extends of an outline") {
	World world;
	const std::string text = "class_name Weapon extends Resource\n\nclass Blade extends \"blade.pet\":\n\tclass Edge extends Blade:\n\t\tpass\n\nclass Hilt:\n\tpass\n";
	const std::shared_ptr<const petrichor::compiler::syntax::ParsedFile> parsed = petrichor::tests::parse_text(world.t, text, "res://weapon.pet");
	const std::shared_ptr<const outline::Outline> outlined = outline::build_outline(*parsed, world.t.tables);
	const std::shared_ptr<const names::FileClasses> classes = names::file_classes(*parsed, *outlined, world.t.tables);
	CHECK(classes->file == world.file("res://weapon.pet"));
	CHECK(classes->text == parsed->text().fingerprint());
	CHECK(classes->class_name == world.name("Weapon"));
	CHECK(classes->class_name_location.span == base::Span{ 11, 17 });
	CHECK(classes->class_name_location.text == parsed->text().fingerprint());

	CHECK_OR_RETURN(classes->inner_classes.size() == 3);
	const std::pair<const char *, const char *> inners[] = { { "Blade", "class Blade" }, { "Blade/Edge", "class Edge" }, { "Hilt", "class Hilt" } };
	for (size_t i = 0; i < 3; i++) {
		const names::FileClasses::Inner &inner = classes->inner_classes[i];
		const std::string leaf = std::string(inners[i].second).substr(6);
		const uint32_t at = uint32_t(text.find(inners[i].second) + 6);
		CHECK(inner.decl == world.decl("res://weapon.pet", inners[i].first));
		CHECK(inner.name == world.name(leaf));
		CHECK(inner.location.span == base::Span{ at, at + uint32_t(leaf.size()) });
	}

	CHECK_OR_RETURN(classes->bases.size() == 4);
	CHECK(classes->bases[0].cls == world.decl("res://weapon.pet"));
	CHECK(classes->bases[0].written.kind == outline::BaseSyntax::Kind::Names);
	CHECK(classes->bases[0].written.names == std::vector<base::NameId>{ world.name("Resource") });
	CHECK(classes->bases[1].cls == world.decl("res://weapon.pet", "Blade"));
	CHECK(classes->bases[1].written.kind == outline::BaseSyntax::Kind::Path);
	CHECK(classes->bases[1].written.path == "blade.pet");
	CHECK(classes->bases[2].cls == world.decl("res://weapon.pet", "Blade/Edge"));
	CHECK(classes->bases[2].written.names == std::vector<base::NameId>{ world.name("Blade") });
	CHECK(classes->bases[3].cls == world.decl("res://weapon.pet", "Hilt"));
	CHECK(classes->bases[3].written.kind == outline::BaseSyntax::Kind::None);

	// And through the table: the nearer inner class before anything global.
	world.scripts = { { "res://weapon.pet" } };
	const std::shared_ptr<const names::GlobalNames> table = world.build({ classes });
	CHECK(table->base_of(world.decl("res://weapon.pet", "Blade")).cls == world.cls("res://blade.pet"));
	CHECK(table->base_of(world.decl("res://weapon.pet", "Blade/Edge")).cls == world.cls("res://weapon.pet", "Blade"));
	CHECK(table->base_of(world.decl("res://weapon.pet")).cls == world.engine_class("Resource"));
}
