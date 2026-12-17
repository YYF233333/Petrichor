#include "compiler/names/global_names.h"

#include <algorithm>
#include <string>
#include <string_view>
#include <unordered_set>
#include <utility>

namespace petrichor::compiler::names {

namespace {

using base::DeclId;
using base::DeclIdHash;
using base::DeclPathId;
using base::FileId;
using base::NameId;
using types::ClassRef;

// How the engine's global class table names this language
// (src/adapter/pet_language.cpp:41-43). Its rows follow saved files and the
// last scan; the outlines given to the table replace them.
constexpr std::string_view OWN_LANGUAGE = "Petrichor";

constexpr const char *STANDARD_TYPES[] = { "Result", "Task", "Settled", "CancelReason", "ConversionError" };

struct NameHash {
	size_t operator()(NameId p_name) const { return p_name.index(); }
};

struct FileHash {
	size_t operator()(FileId p_file) const { return p_file.index(); }
};

struct ClassRefHash {
	size_t operator()(const ClassRef &p_class) const {
		return p_class.origin == ClassRef::Origin::Script ? DeclIdHash()(p_class.script) : ~size_t(p_class.engine.index());
	}
};

bool is_script(snapshot::FileKind p_kind) {
	return p_kind == snapshot::FileKind::Script || p_kind == snapshot::FileKind::GDScript || p_kind == snapshot::FileKind::CSharp || p_kind == snapshot::FileKind::OtherScript;
}

bool starts_with(std::string_view p_text, std::string_view p_prefix) {
	return p_text.substr(0, p_prefix.size()) == p_prefix;
}

std::string_view path_text(const base::ProjectTables &p_tables, FileId p_file) {
	return p_file.is_valid() ? p_tables.paths.text(p_file) : std::string_view();
}

// "res://a/./b/../c" as "res://a/c", as the engine's String::simplify_path()
// leaves it; the old compiler's simplify_path() (ast.h:899-926).
std::string simplify_path(std::string_view p_path) {
	const std::string_view scheme = "res://";
	const bool rooted = starts_with(p_path, scheme);
	const std::string_view rest = rooted ? p_path.substr(scheme.size()) : p_path;
	std::vector<std::string_view> parts;
	for (size_t start = 0; start <= rest.size();) {
		size_t end = rest.find('/', start);
		if (end == std::string_view::npos) {
			end = rest.size();
		}
		const std::string_view part = rest.substr(start, end - start);
		if (part == "..") {
			if (!parts.empty()) {
				parts.pop_back();
			}
		} else if (!part.empty() && part != ".") {
			parts.push_back(part);
		}
		start = end + 1;
	}
	std::string result = rooted ? std::string(scheme) : std::string();
	for (size_t i = 0; i < parts.size(); i++) {
		if (i > 0) {
			result += '/';
		}
		result += parts[i];
	}
	return result;
}

// The meanings that the engine's class table and the language fix: engine
// classes, built-in and standard types. Every table made against the same
// engine table shares one.
struct Fixed {
	const base::ProjectTables *tables = nullptr;
	base::Fingerprint engine;
	std::unordered_map<NameId, std::vector<GlobalName>, NameHash> names;
};

std::shared_ptr<const Fixed> make_fixed(const snapshot::EngineApiTable &p_engine, base::ProjectTables &p_tables) {
	std::shared_ptr<Fixed> fixed = std::make_shared<Fixed>();
	fixed->tables = &p_tables;
	fixed->engine = p_engine.fingerprint();
	const auto add = [&](std::string_view p_name, GlobalName::Kind p_kind) {
		const NameId name = p_tables.names.intern(p_name);
		GlobalName meaning;
		meaning.kind = p_kind;
		if (p_kind == GlobalName::Kind::EngineClass) {
			meaning.cls = ClassRef::of_engine(name);
		}
		fixed->names[name].push_back(meaning);
	};
	for (const snapshot::EngineClass &cls : p_engine.classes()) {
		add(cls.name, GlobalName::Kind::EngineClass);
	}
	// Numbered as Variant::Type, which has OBJECT between RID and Callable.
	for (uint8_t type = uint8_t(types::BuiltinType::Bool); type <= uint8_t(types::BuiltinType::PackedVector4Array); type++) {
		if (type != uint8_t(types::BuiltinType::RID) + 1) {
			add(types::builtin_name(types::BuiltinType(type)), GlobalName::Kind::BuiltinType);
		}
	}
	add("Variant", GlobalName::Kind::BuiltinType);
	for (const char *name : STANDARD_TYPES) {
		add(name, GlobalName::Kind::StandardType);
	}
	for (auto &entry : fixed->names) {
		std::sort(entry.second.begin(), entry.second.end(), [](const GlobalName &p_a, const GlobalName &p_b) { return p_a.kind < p_b.kind; });
	}
	return fixed;
}

void add_class(base::FingerprintBuilder &r_builder, const base::ProjectTables &p_tables, const ClassRef &p_class) {
	r_builder.add_u8(uint8_t(p_class.origin));
	if (p_class.origin == ClassRef::Origin::Script) {
		r_builder.add_string(base::decl_text(p_tables, p_class.script));
	} else {
		r_builder.add_string(p_class.engine.is_valid() ? p_tables.names.text(p_class.engine) : std::string_view());
	}
}

template <typename T>
size_t vector_bytes(const std::vector<T> &p_vector) {
	return p_vector.capacity() * sizeof(T);
}

template <typename Map>
size_t map_bytes(const Map &p_map) {
	return p_map.bucket_count() * sizeof(void *) + p_map.size() * (sizeof(typename Map::value_type) + 2 * sizeof(void *));
}

} // namespace

types::ClassRef script_class(const base::ProjectTables &p_tables, base::FileId p_script) {
	return ClassRef::of_script({ p_script, p_tables.decl_paths.root() });
}

types::ClassRef inner_class(base::ProjectTables &p_tables, base::DeclId p_outer, base::NameId p_inner) {
	return ClassRef::of_script({ p_outer.file, p_tables.decl_paths.intern({ p_outer.path, p_inner, base::DeclKind::InnerClass, 0 }) });
}

std::shared_ptr<const FileClasses> file_classes(const syntax::ParsedFile &p_file, const outline::Outline &p_outline, base::ProjectTables & /*p_tables*/) {
	std::shared_ptr<FileClasses> result = std::make_shared<FileClasses>();
	result->file = p_outline.file;
	result->text = p_outline.text;
	result->shape = p_outline.shape;
	const auto location = [&](syntax::TokenIndex p_token) {
		base::Location at;
		at.file = p_outline.file;
		at.text = p_outline.text;
		if (p_token < p_file.tokens.size()) {
			at.span = p_file.tokens.span(p_token);
		}
		return at;
	};
	const outline::ClassHeader &header = p_outline.file_class();
	result->class_name = header.class_name;
	if (header.class_name.is_valid()) {
		result->class_name_location = location(header.class_name_token);
	}
	for (const outline::Decl &decl : p_outline.decls) {
		if (decl.kind != base::DeclKind::FileClass && decl.kind != base::DeclKind::InnerClass) {
			continue;
		}
		if (decl.kind == base::DeclKind::InnerClass) {
			result->inner_classes.push_back({ decl.id, decl.name, location(decl.name_token) });
		}
		if (decl.class_header != outline::NONE) {
			result->bases.push_back({ decl.id, p_outline.classes[decl.class_header].base });
		}
	}
	return result;
}

struct GlobalNames::Data {
	const base::ProjectTables *tables = nullptr;
	std::shared_ptr<const Fixed> fixed;
	std::unordered_map<FileId, std::shared_ptr<const FileClasses>, FileHash> files;
	// The names with a meaning from the project (a class_name, an autoload),
	// with the fixed meanings of the same name merged in; the other names are
	// only in `fixed`.
	std::unordered_map<NameId, std::vector<GlobalName>, NameHash> names;
	std::vector<snapshot::Autoload> autoloads; // the snapshot's, by index
	std::vector<AutoloadTarget> targets; // of `autoloads`
	std::unordered_set<FileId, FileHash> scripts; // what class_of_path() finds
	std::unordered_map<FileId, NameId, FileHash> foreign_class_names;
	std::unordered_map<DeclId, BaseRef, DeclIdHash> bases;
	std::unordered_map<ClassRef, std::vector<DeclId>, ClassRefHash> subclasses; // each sorted by decl_text()
	std::unordered_map<FileId, std::vector<base::Diagnostic>, FileHash> diagnostics;

	const std::vector<GlobalName> *meanings(NameId p_name) const {
		if (const auto found = names.find(p_name); found != names.end()) {
			return &found->second;
		}
		const auto found = fixed->names.find(p_name);
		return found == fixed->names.end() ? nullptr : &found->second;
	}
	bool has(NameId p_name, GlobalName::Kind p_kind) const {
		const std::vector<GlobalName> *found = meanings(p_name);
		return found && std::any_of(found->begin(), found->end(), [&](const GlobalName &p_meaning) { return p_meaning.kind == p_kind; });
	}

	// Everything is made from the files and the snapshot in one pass, so
	// update() is build() over the files it ends with and equals it by
	// construction; it shares the files' contributions and the fixed
	// meanings.
	static std::shared_ptr<const GlobalNames> make(std::shared_ptr<Data> p_data, const snapshot::Snapshot &p_snapshot, base::ProjectTables &p_tables, const std::shared_ptr<const Fixed> &p_fixed);
	void add_names(const snapshot::Snapshot &p_snapshot);
	void add_bases(base::ProjectTables &p_tables);
	BaseRef resolve(base::ProjectTables &p_tables, const FileClasses &p_file, const std::unordered_map<uint64_t, DeclId> &p_inner, const FileClasses::Base &p_base) const;
	void add_diagnostics();
	std::vector<base::Diagnostic> conflicts(const FileClasses &p_file) const;
};

std::shared_ptr<const GlobalNames> GlobalNames::Data::make(std::shared_ptr<Data> p_data, const snapshot::Snapshot &p_snapshot, base::ProjectTables &p_tables, const std::shared_ptr<const Fixed> &p_fixed) {
	const snapshot::EngineApiTable &engine = p_snapshot.engine();
	p_data->tables = &p_tables;
	const bool same_engine = p_fixed && p_fixed->tables == &p_tables && p_fixed->engine == engine.fingerprint();
	p_data->fixed = same_engine ? p_fixed : make_fixed(engine, p_tables);
	p_data->add_names(p_snapshot);
	p_data->add_bases(p_tables);
	p_data->add_diagnostics();
	std::shared_ptr<GlobalNames> table(new GlobalNames());
	table->data_ = std::move(p_data);
	return table;
}

void GlobalNames::Data::add_names(const snapshot::Snapshot &p_snapshot) {
	const auto meanings_of = [&](NameId p_name) -> std::vector<GlobalName> & {
		const auto [at, added] = names.try_emplace(p_name);
		if (added) {
			if (const auto found = fixed->names.find(p_name); found != fixed->names.end()) {
				at->second = found->second;
			}
		}
		return at->second;
	};
	for (const auto &[file, classes] : files) {
		if (classes->class_name.is_valid()) {
			GlobalName meaning;
			meaning.cls = script_class(*tables, file);
			meaning.own_language = true;
			meanings_of(classes->class_name).push_back(meaning);
		}
	}
	for (const snapshot::GlobalClass &row : p_snapshot.global_classes()) {
		if (row.language == OWN_LANGUAGE || !row.name.is_valid() || !row.path.is_valid()) {
			continue;
		}
		GlobalName meaning;
		meaning.cls = script_class(*tables, row.path);
		meanings_of(row.name).push_back(meaning);
		const auto [at, added] = foreign_class_names.try_emplace(row.path, row.name);
		if (!added && tables->names.text(row.name) < tables->names.text(at->second)) {
			at->second = row.name;
		}
	}
	autoloads = p_snapshot.settings().autoloads;
	for (uint32_t i = 0; i < autoloads.size(); i++) {
		const snapshot::Autoload &autoload = autoloads[i];
		const snapshot::FileEntry *entry = autoload.path.is_valid() ? p_snapshot.file(autoload.path) : nullptr;
		AutoloadTarget target;
		if (entry && entry->state != snapshot::FileState::Missing) {
			target.kind = autoload.is_scene ? AutoloadTarget::Kind::SceneRoot : AutoloadTarget::Kind::Script;
			if (autoload.is_scene) {
				target.scene = autoload.path;
			} else {
				target.cls = script_class(*tables, autoload.path);
			}
		}
		targets.push_back(target);
		// Only a singleton is a global identifier (spec §11.1; old
		// scene_index.cpp:866-877).
		if (autoload.singleton && autoload.name.is_valid()) {
			GlobalName meaning;
			meaning.kind = GlobalName::Kind::Autoload;
			meaning.autoload = i;
			meanings_of(autoload.name).push_back(meaning);
		}
	}
	const auto path_of = [&](const GlobalName &p_meaning) {
		if (p_meaning.kind == GlobalName::Kind::Class) {
			return path_text(*tables, p_meaning.cls.script.file);
		}
		return p_meaning.kind == GlobalName::Kind::Autoload ? path_text(*tables, autoloads[p_meaning.autoload].path) : std::string_view();
	};
	for (auto &entry : names) {
		std::sort(entry.second.begin(), entry.second.end(), [&](const GlobalName &p_a, const GlobalName &p_b) {
			if (p_a.kind != p_b.kind) {
				return p_a.kind < p_b.kind;
			}
			const std::string_view a = path_of(p_a);
			const std::string_view b = path_of(p_b);
			if (a != b) {
				return a < b;
			}
			return p_a.own_language != p_b.own_language ? p_b.own_language : p_a.autoload < p_b.autoload;
		});
	}
	for (const FileId path : p_snapshot.files()) {
		const snapshot::FileEntry *entry = p_snapshot.file(path);
		if (entry && is_script(entry->kind) && entry->state != snapshot::FileState::Missing) {
			scripts.insert(path);
		}
	}
}

void GlobalNames::Data::add_bases(base::ProjectTables &p_tables) {
	for (const auto &[file, classes] : files) {
		// The first inner class of each name directly in each class of the
		// file, by (the class's path, the name): what the old
		// ClassDecl::find_class() found (ast.h:1003-1010).
		std::unordered_map<uint64_t, DeclId> inner;
		for (const FileClasses::Inner &each : classes->inner_classes) {
			if (each.name.is_valid()) {
				const DeclPathId parent = tables->decl_paths.step(each.decl.path).parent;
				inner.try_emplace(uint64_t(parent.index()) << 32 | each.name.index(), each.decl);
			}
		}
		for (const FileClasses::Base &written : classes->bases) {
			bases.try_emplace(written.cls, resolve(p_tables, *classes, inner, written));
		}
	}
	for (const auto &[cls, resolved] : bases) {
		if (resolved.kind == BaseRef::Kind::Class) {
			subclasses[resolved.cls].push_back(cls);
		}
	}
	for (auto &entry : subclasses) {
		std::vector<std::pair<std::string, DeclId>> keyed;
		for (const DeclId &cls : entry.second) {
			keyed.emplace_back(base::decl_text(*tables, cls), cls);
		}
		std::sort(keyed.begin(), keyed.end(), [](const auto &p_a, const auto &p_b) { return p_a.first < p_b.first; });
		for (size_t i = 0; i < keyed.size(); i++) {
			entry.second[i] = keyed[i].second;
		}
	}
}

// The old rule (script_classes.cpp:379-421). A path names a class whether or
// not the file is there, as before: S4 reports a missing one.
BaseRef GlobalNames::Data::resolve(base::ProjectTables &p_tables, const FileClasses &p_file, const std::unordered_map<uint64_t, DeclId> &p_inner, const FileClasses::Base &p_base) const {
	const outline::BaseSyntax &written = p_base.written;
	BaseRef ref;
	ref.written = written.kind;
	if (written.kind == outline::BaseSyntax::Kind::None) {
		return ref;
	}
	ref.kind = BaseRef::Kind::Unresolved;
	if (written.kind == outline::BaseSyntax::Kind::Path) {
		std::string path = written.path;
		if (!starts_with(path, "res://")) {
			const std::string_view from = path_text(p_tables, p_file.file);
			path = std::string(from.substr(0, from.find_last_of('/') + 1)) + path;
		}
		ref.kind = BaseRef::Kind::Class;
		ref.route = BaseRef::Route::Path;
		ref.cls = script_class(p_tables, p_tables.paths.intern(simplify_path(path)));
		return ref;
	}
	if (written.names.empty() || std::any_of(written.names.begin(), written.names.end(), [](NameId p_name) { return !p_name.is_valid(); })) {
		return ref;
	}
	const NameId head = written.names[0];
	if (written.names.size() == 1 && has(head, GlobalName::Kind::EngineClass)) {
		ref.kind = BaseRef::Kind::Class;
		ref.route = BaseRef::Route::EngineName;
		ref.cls = ClassRef::of_engine(head);
		return ref;
	}
	// The inner classes of the classes around it, nearest first.
	for (DeclPathId around = p_tables.decl_paths.step(p_base.cls.path).parent; around.is_valid() && ref.route == BaseRef::Route::None; around = p_tables.decl_paths.step(around).parent) {
		if (const auto found = p_inner.find(uint64_t(around.index()) << 32 | head.index()); found != p_inner.end()) {
			ref.route = BaseRef::Route::InnerAround;
			ref.cls = ClassRef::of_script(found->second);
		}
	}
	// The file's own class, also before the project lists it.
	if (ref.route == BaseRef::Route::None && p_file.class_name == head) {
		ref.route = BaseRef::Route::OwnClassName;
		ref.cls = script_class(p_tables, p_file.file);
	}
	if (ref.route == BaseRef::Route::None) {
		if (const std::vector<GlobalName> *found = meanings(head)) {
			// Sorted by path text: of two classes of one name, an error
			// reported on both, the first, whatever order they came in.
			for (const GlobalName &meaning : *found) {
				if (meaning.kind == GlobalName::Kind::Class) {
					ref.route = BaseRef::Route::GlobalName;
					ref.cls = meaning.cls;
					break;
				}
			}
		}
	}
	if (ref.route == BaseRef::Route::None) {
		return ref;
	}
	ref.kind = BaseRef::Kind::Class;
	for (size_t i = 1; i < written.names.size(); i++) {
		ref.cls = inner_class(p_tables, ref.cls.script, written.names[i]);
	}
	return ref;
}

void GlobalNames::Data::add_diagnostics() {
	for (const auto &[file, classes] : files) {
		std::vector<base::Diagnostic> found = conflicts(*classes);
		if (!found.empty()) {
			base::sort_for_output(tables->paths, found);
			diagnostics.emplace(file, std::move(found));
		}
	}
}

// The old checks of class names, in their order (checker_names.cpp:199-236),
// one error a declaration at most.
std::vector<base::Diagnostic> GlobalNames::Data::conflicts(const FileClasses &p_file) const {
	std::vector<base::Diagnostic> found;
	const auto check = [&](NameId p_name, const base::Location &p_at, bool p_class_name) {
		const std::vector<GlobalName> *meanings_of = meanings(p_name);
		if (!meanings_of) {
			return;
		}
		bool builtin = false, engine = false, standard = false, autoload = false;
		std::vector<const GlobalName *> others; // sorted by path text
		for (const GlobalName &meaning : *meanings_of) {
			switch (meaning.kind) {
				case GlobalName::Kind::Class:
					if (meaning.cls.script.file != p_file.file) {
						others.push_back(&meaning);
					}
					break;
				case GlobalName::Kind::EngineClass:
					engine = true;
					break;
				case GlobalName::Kind::BuiltinType:
					builtin = true;
					break;
				case GlobalName::Kind::StandardType:
					standard = true;
					break;
				case GlobalName::Kind::Autoload:
					autoload = true;
					break;
			}
		}
		const std::string name = std::string(tables->names.text(p_name));
		base::Diagnostic diagnostic;
		diagnostic.location = p_at;
		if (builtin) {
			diagnostic.message = "is the name of a built-in type.";
		} else if (engine) {
			diagnostic.message = "is the name of an engine class.";
		} else if (p_class_name && standard) {
			diagnostic.message = "is the name of a standard type of this language; rename the class.";
		} else if (!others.empty()) {
			diagnostic.message = "is already the class_name of " + std::string(path_text(*tables, others[0]->cls.script.file)) + ".";
			for (const GlobalName *other : others) {
				const FileId at = other->cls.script.file;
				if (const auto declared = files.find(at); other->own_language && declared != files.end()) {
					diagnostic.related.push_back({ declared->second->class_name_location, "\"" + name + "\" is also the class_name of " + std::string(path_text(*tables, at)) + "." });
				}
			}
		} else if (p_class_name && autoload) {
			diagnostic.message = "is the name of an autoload.";
		} else {
			return;
		}
		diagnostic.message = "\"" + name + "\" " + diagnostic.message;
		found.push_back(std::move(diagnostic));
	};
	if (p_file.class_name.is_valid()) {
		check(p_file.class_name, p_file.class_name_location, true);
	}
	for (const FileClasses::Inner &inner : p_file.inner_classes) {
		if (inner.name.is_valid()) {
			check(inner.name, inner.location, false);
		}
	}
	return found;
}

std::shared_ptr<const GlobalNames> GlobalNames::build(const snapshot::Snapshot &p_snapshot, std::vector<std::shared_ptr<const FileClasses>> p_files, base::ProjectTables &p_tables) {
	std::shared_ptr<Data> data = std::make_shared<Data>();
	for (std::shared_ptr<const FileClasses> &file : p_files) {
		if (file) {
			data->files[file->file] = std::move(file);
		}
	}
	return Data::make(std::move(data), p_snapshot, p_tables, nullptr);
}

std::shared_ptr<const GlobalNames> GlobalNames::update(const snapshot::Snapshot &p_snapshot, std::vector<std::shared_ptr<const FileClasses>> p_changed, const std::vector<base::FileId> &p_removed, base::ProjectTables &p_tables) const {
	std::shared_ptr<Data> data = std::make_shared<Data>();
	data->files = data_->files;
	for (std::shared_ptr<const FileClasses> &file : p_changed) {
		if (file) {
			data->files[file->file] = std::move(file);
		}
	}
	for (const FileId file : p_removed) {
		data->files.erase(file);
	}
	return Data::make(std::move(data), p_snapshot, p_tables, data_->fixed);
}

const std::vector<GlobalName> &GlobalNames::lookup(base::NameId p_name) const {
	static const std::vector<GlobalName> none;
	const std::vector<GlobalName> *found = data_->meanings(p_name);
	return found ? *found : none;
}

base::Fingerprint GlobalNames::name_fingerprint(base::NameId p_name) const {
	const base::ProjectTables &tables = *data_->tables;
	base::FingerprintBuilder builder;
	builder.add_string(p_name.is_valid() ? tables.names.text(p_name) : std::string_view());
	const std::vector<GlobalName> &meanings = lookup(p_name);
	builder.add_u32(uint32_t(meanings.size()));
	for (const GlobalName &meaning : meanings) {
		builder.add_u8(uint8_t(meaning.kind));
		switch (meaning.kind) {
			case GlobalName::Kind::Class:
				builder.add_u8(meaning.own_language);
				add_class(builder, tables, meaning.cls);
				break;
			case GlobalName::Kind::EngineClass:
				add_class(builder, tables, meaning.cls);
				break;
			case GlobalName::Kind::BuiltinType:
			case GlobalName::Kind::StandardType:
				break;
			case GlobalName::Kind::Autoload: {
				const AutoloadTarget &target = data_->targets[meaning.autoload];
				builder.add_string(path_text(tables, data_->autoloads[meaning.autoload].path));
				builder.add_u8(uint8_t(target.kind));
				if (target.kind == AutoloadTarget::Kind::Script) {
					add_class(builder, tables, target.cls);
				}
			} break;
		}
	}
	return builder.finish();
}

AutoloadTarget GlobalNames::autoload_target(uint32_t p_autoload) const {
	return p_autoload < data_->targets.size() ? data_->targets[p_autoload] : AutoloadTarget();
}

std::optional<types::ClassRef> GlobalNames::class_of_path(base::FileId p_path) const {
	if (!data_->scripts.count(p_path)) {
		return std::nullopt;
	}
	return script_class(*data_->tables, p_path);
}

base::NameId GlobalNames::class_name_of(base::FileId p_file) const {
	if (const auto found = data_->files.find(p_file); found != data_->files.end()) {
		return found->second->class_name;
	}
	const auto found = data_->foreign_class_names.find(p_file);
	return found == data_->foreign_class_names.end() ? NameId() : found->second;
}

BaseRef GlobalNames::base_of(base::DeclId p_class) const {
	const auto found = data_->bases.find(p_class);
	return found == data_->bases.end() ? BaseRef() : found->second;
}

const std::vector<base::DeclId> &GlobalNames::direct_subclasses(const types::ClassRef &p_class) const {
	static const std::vector<DeclId> none;
	const auto found = data_->subclasses.find(p_class);
	return found == data_->subclasses.end() ? none : found->second;
}

std::vector<base::FileId> GlobalNames::subclass_files(const types::ClassRef &p_class) const {
	std::vector<FileId> files;
	std::unordered_set<DeclId, DeclIdHash> seen;
	std::vector<ClassRef> work = { p_class };
	while (!work.empty()) {
		const ClassRef cls = work.back();
		work.pop_back();
		for (const DeclId &subclass : direct_subclasses(cls)) {
			if (seen.insert(subclass).second) {
				files.push_back(subclass.file);
				work.push_back(ClassRef::of_script(subclass));
			}
		}
	}
	const base::ProjectTables &tables = *data_->tables;
	std::sort(files.begin(), files.end(), [&](FileId p_a, FileId p_b) { return tables.paths.text(p_a) < tables.paths.text(p_b); });
	files.erase(std::unique(files.begin(), files.end()), files.end());
	return files;
}

const std::vector<base::Diagnostic> &GlobalNames::diagnostics(base::FileId p_file) const {
	static const std::vector<base::Diagnostic> none;
	const auto found = data_->diagnostics.find(p_file);
	return found == data_->diagnostics.end() ? none : found->second;
}

size_t GlobalNames::heap_bytes() const {
	const Data &data = *data_;
	size_t bytes = sizeof(Data) + map_bytes(data.files) + map_bytes(data.names) + vector_bytes(data.autoloads) + vector_bytes(data.targets) + map_bytes(data.scripts) + map_bytes(data.foreign_class_names) + map_bytes(data.bases) + map_bytes(data.subclasses) + map_bytes(data.diagnostics);
	for (const auto &entry : data.names) {
		bytes += vector_bytes(entry.second);
	}
	for (const auto &entry : data.subclasses) {
		bytes += vector_bytes(entry.second);
	}
	for (const auto &entry : data.diagnostics) {
		bytes += vector_bytes(entry.second);
		for (const base::Diagnostic &diagnostic : entry.second) {
			bytes += diagnostic.message.capacity() + vector_bytes(diagnostic.related);
			for (const base::Related &related : diagnostic.related) {
				bytes += related.message.capacity();
			}
		}
	}
	return bytes;
}

} // namespace petrichor::compiler::names
