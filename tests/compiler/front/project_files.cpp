#include "front/project_files.h"

#include "compiler/syntax/tree_wire.h"
#include "front/engine_table.h"
#include "front/gdscript_members.h"

#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <sstream>

namespace petrichor::tests {

namespace base = compiler::base;
namespace engine = compiler::engine;
namespace front = compiler::front;
namespace names = compiler::names;
namespace outline = compiler::outline;
namespace project = compiler::project;
namespace snapshot = compiler::snapshot;
namespace syntax = compiler::syntax;
using snapshot::FileKind;

namespace {

class NoItems final : public front::Items {
public:
	const wire::Bytes *find(const wire::Item &) const override { return nullptr; }
};

// What the engine and its importers make of a file.
const std::map<std::string, std::pair<FileKind, const char *>> KINDS = {
	{ ".pet", { FileKind::Script, "PetScript" } },
	{ ".gd", { FileKind::GDScript, "GDScript" } },
	{ ".cs", { FileKind::CSharp, "CSharpScript" } },
	{ ".tscn", { FileKind::TextScene, "PackedScene" } },
	{ ".scn", { FileKind::BinaryScene, "PackedScene" } },
	{ ".glb", { FileKind::BinaryScene, "PackedScene" } },
	{ ".tres", { FileKind::TextResource, "Resource" } },
	{ ".res", { FileKind::BinaryResource, "Resource" } },
	{ ".png", { FileKind::Other, "CompressedTexture2D" } },
	{ ".svg", { FileKind::Other, "CompressedTexture2D" } },
	{ ".webp", { FileKind::Other, "CompressedTexture2D" } },
	{ ".wav", { FileKind::Other, "AudioStreamWAV" } },
	{ ".ogg", { FileKind::Other, "AudioStreamOggVorbis" } },
	{ ".mp3", { FileKind::Other, "AudioStreamMP3" } },
	{ ".ttf", { FileKind::Other, "FontFile" } },
	{ ".gdshader", { FileKind::Other, "Shader" } },
};

std::string extension_of(const std::string &p_path) {
	const size_t dot = p_path.rfind('.');
	return dot == std::string::npos ? std::string() : p_path.substr(dot);
}

// The value of `type` in the header of a `.tres` file.
std::string type_in(const std::string &p_text) {
	const size_t at = p_text.find(" type=\"");
	return at == std::string::npos || at > p_text.find('\n') ? "Resource" : p_text.substr(at + 7, p_text.find('"', at + 7) - at - 7);
}

// The two sections of project.godot that the front end asks about.
snapshot::ProjectSettings settings_of(const std::string &p_text, const std::map<std::string, std::string> &p_uids, base::ProjectTables &r_tables) {
	const auto file = [&](const std::string &p_path) {
		const auto uid = p_uids.find(p_path);
		return r_tables.paths.intern(uid == p_uids.end() ? p_path : uid->second);
	};
	snapshot::ProjectSettings settings;
	std::string section;
	for (size_t at = 0; at < p_text.size();) {
		const size_t end = std::min(p_text.find('\n', at), p_text.size());
		const std::string line = p_text.substr(at, end - at);
		at = end + 1;
		const size_t equals = line.find("=\"");
		if (!line.empty() && line[0] == '[') {
			section = line.substr(1, line.find(']') - 1);
		} else if (equals != std::string::npos) {
			const std::string key = line.substr(0, equals);
			std::string value = line.substr(equals + 2, line.rfind('"') - equals - 2);
			if (section == "application" && key == "run/main_scene") {
				settings.main_scene = file(value);
			} else if (section == "autoload") {
				const bool singleton = value[0] == '*';
				value = value.substr(singleton);
				settings.autoloads.push_back({ r_tables.names.intern(key), file(value), singleton, extension_of(value) == ".tscn" });
			}
		}
	}
	return settings;
}

std::set<std::string> strings_in(const syntax::ParsedFile &p_file) {
	std::set<std::string> found;
	for (syntax::TokenIndex token = 0; token < p_file.tokens.size(); token++) {
		if (p_file.tokens.kind(token) == syntax::TokenKind::String) {
			found.insert(syntax::string_value(p_file.tokens, token));
		}
	}
	return found;
}

} // namespace

FileBytes files_in(const std::filesystem::path &p_folder) {
	FileBytes files;
	for (const auto &entry : std::filesystem::recursive_directory_iterator(p_folder)) {
		if (!entry.is_regular_file()) {
			continue;
		}
		const std::string path = entry.path().lexically_relative(p_folder).generic_string();
		const auto kind = KINDS.find(extension_of(path));
		wire::Bytes bytes;
		if (path == "project.godot" || extension_of(path) == ".uid" || (kind != KINDS.end() && (kind->second.first == FileKind::Script || kind->second.first == FileKind::GDScript || kind->second.first == FileKind::TextScene || kind->second.first == FileKind::TextResource))) {
			bytes = file_bytes(entry.path());
		}
		files.emplace(path, std::string(bytes.begin(), bytes.end()));
	}
	return files;
}

std::vector<RealProject> real_projects() {
	const char *named = std::getenv("PETRICHOR_FRONT_PROJECTS");
	std::vector<RealProject> projects;
	std::istringstream list(named ? named : "");
	for (std::string entry; std::getline(list, entry, ';');) {
		const size_t equals = entry.find('=');
		const std::filesystem::path scripts = entry.substr(0, equals);
		RealProject project{ scripts.filename().string(), files_in(scripts) };
		if (equals != std::string::npos) {
			const std::filesystem::path original = entry.substr(equals + 1);
			if (!std::filesystem::exists(original / "project.godot")) {
				std::fprintf(stderr, "without %s: nobody has fetched %s (git submodule update --init)\n", project.name.c_str(), original.string().c_str());
				continue;
			}
			std::set<std::string> converted;
			for (const auto &file : project.files) {
				if (extension_of(file.first) == ".pet") {
					converted.insert(file.first.substr(0, file.first.size() - 4));
				}
			}
			for (auto &[path, bytes] : files_in(original)) {
				if (extension_of(path) == ".gd" && converted.count(path.substr(0, path.size() - 3))) {
					continue;
				}
				for (const std::string &script : converted) {
					const std::string old = "res://" + script + ".gd\"";
					for (size_t at = bytes.find(old); at != std::string::npos; at = bytes.find(old, at)) {
						bytes.replace(at + old.size() - 4, 3, ".pet");
					}
				}
				project.files[path] = std::move(bytes);
			}
		}
		projects.push_back(std::move(project));
	}
	return projects;
}

namespace {

// By their texts, as `uid://…`.
std::map<std::string, std::string> uids_in(const FileBytes &p_files) {
	std::map<std::string, std::string> uids;
	for (const auto &[path, bytes] : p_files) {
		const std::string extension = extension_of(path);
		if (extension == ".uid") {
			uids[bytes.substr(0, bytes.find_first_of("\r\n"))] = "res://" + path.substr(0, path.size() - 4);
		} else if (extension == ".tscn" || extension == ".tres") {
			const std::string header = bytes.substr(0, bytes.find('\n'));
			const size_t at = header.find(" uid=\"");
			if (at != std::string::npos) {
				uids[header.substr(at + 6, header.find('"', at + 6) - at - 6)] = "res://" + path;
			}
		}
	}
	return uids;
}

// The classes of the GDScript files, as the engine's file system has them from their first
// lines (engine 6b1d992 modules/gdscript/gdscript.cpp, get_global_class_name).
void add_gdscripts(const FileBytes &p_files, base::ProjectTables &r_tables, snapshot::SnapshotBuilder &r_builder) {
	struct Header {
		std::string name;
		std::string base = "RefCounted";
	};
	std::map<std::string, Header> headers;
	std::map<std::string, std::string> named; // The file of each class_name.
	for (const auto &[path, bytes] : p_files) {
		if (extension_of(path) != ".gd") {
			continue;
		}
		Header &header = headers["res://" + path];
		std::istringstream lines(bytes);
		for (std::string line; std::getline(lines, line);) {
			std::istringstream words(line);
			for (std::string word; words >> word && (word == "class_name" || word == "extends");) {
				words >> (word == "extends" ? header.base : header.name);
			}
		}
		if (!header.name.empty()) {
			named[header.name] = "res://" + path;
		}
	}
	// Of what stands after `extends`, or empty.
	const auto script_of = [&](const std::string &p_within, const std::string &p_base) {
		if (p_base.front() != '"') {
			const auto found = named.find(p_base);
			return found == named.end() ? std::string() : found->second;
		}
		const std::string path = p_base.substr(1, p_base.find('"', 1) - 1);
		const std::string whole = path.rfind("res://", 0) == 0 ? path : p_within.substr(0, p_within.rfind('/') + 1) + path;
		return headers.count(whole) ? whole : std::string();
	};
	std::vector<snapshot::GlobalClass> classes;
	for (const auto &[path, header] : headers) {
		snapshot::ScriptClassInfo info;
		info.path = r_tables.paths.intern(path);
		std::string at = path;
		for (size_t steps = 0; steps <= headers.size(); steps++) {
			const std::string &base = headers.at(at).base;
			const std::string above = script_of(at, base);
			if (above.empty()) {
				info.native_base = base;
				break;
			}
			if (at == path) {
				info.base_script = r_tables.paths.intern(above);
			}
			at = above;
		}
		if (!header.name.empty()) {
			info.global_name = r_tables.names.intern(header.name);
			snapshot::GlobalClass cls;
			cls.name = info.global_name;
			cls.path = info.path;
			cls.language = "GDScript";
			cls.base = header.base;
			classes.push_back(std::move(cls));
		}
		r_builder.set_script_class(std::move(info));
	}
	r_builder.set_global_classes(std::move(classes));
}

} // namespace

std::shared_ptr<const snapshot::Snapshot> snapshot_of(const FileBytes &p_files, base::ProjectTables &r_tables, ProjectOptions p_options, size_t *r_assumed) {
	snapshot::SnapshotBuilder builder(r_tables.paths, 1, snapshot::Snapshot::View::Disk, engine_table());
	const auto add_file = [&](const std::string &p_path, FileKind p_kind, const std::string &p_type, std::shared_ptr<const base::SourceText> p_text) {
		snapshot::FileEntry file;
		file.path = r_tables.paths.intern(p_path);
		file.kind = p_kind;
		file.text = std::move(p_text);
		builder.set_resource(file.path, { p_type, "" });
		if (!file.text && (p_kind == FileKind::TextScene || p_kind == FileKind::BinaryScene || p_kind == FileKind::TextResource || p_kind == FileKind::BinaryResource)) {
			// Without an engine nothing reads a binary file, or one that is only taken to be there.
			const auto model = std::make_shared<compiler::scene::SceneModel>();
			model->key.path = file.path;
			model->content = file.fingerprint();
			model->origin = compiler::scene::Origin::Engine;
			model->diagnostics.push_back({ base::Severity::Error, { file.path, file.fingerprint(), {} }, "Not read.", "", "", {} });
			builder.set_scene_model(model);
		}
		builder.set_file(std::move(file));
	};
	const std::map<std::string, std::string> uids = uids_in(p_files);
	for (const auto &[uid, path] : uids) {
		builder.set_uid(uid, r_tables.paths.intern(path));
	}
	add_gdscripts(p_files, r_tables, builder);
	std::set<std::string> named;
	for (const auto &[name, bytes] : p_files) {
		const std::string path = "res://" + name;
		if (name == "project.godot") {
			builder.set_settings(settings_of(bytes, uids, r_tables));
		}
		const auto kind = KINDS.find(extension_of(path));
		if (kind == KINDS.end()) {
			continue;
		}
		const auto [file_kind, type] = kind->second;
		if (file_kind == FileKind::Script || file_kind == FileKind::GDScript) {
			const std::shared_ptr<const base::SourceText> text = base::SourceText::make(bytes);
			add_file(path, file_kind, type, text);
			if (p_options.assume_files && file_kind == FileKind::Script) {
				named.merge(strings_in(*syntax::parse(r_tables.paths.intern(path), text)));
			}
		} else if (file_kind == FileKind::TextScene || file_kind == FileKind::TextResource) {
			add_file(path, file_kind, file_kind == FileKind::TextResource ? type_in(bytes) : type, base::SourceText::make(bytes));
		} else {
			add_file(path, file_kind, type, nullptr);
		}
	}
	for (const std::string &path : named) {
		const auto kind = KINDS.find(extension_of(path));
		const bool script = kind != KINDS.end() && (kind->second.first == FileKind::Script || kind->second.first == FileKind::GDScript || kind->second.first == FileKind::CSharp);
		if (path.rfind("res://", 0) == 0 && kind != KINDS.end() && !script && !p_files.count(path.substr(6))) {
			add_file(path, kind->second.first, kind->second.second, nullptr);
			*r_assumed += r_assumed ? 1 : 0;
		}
	}
	return builder.build();
}

ProjectFiles::ProjectFiles(const std::filesystem::path &p_folder, ProjectOptions p_options, const Transcript *p_numbers) :
		tables_(std::make_shared<base::ProjectTables>()) {
	numbered_ = !p_numbers || number(*p_numbers, *tables_);
	const FileBytes files = files_in(p_folder);
	state_ = std::make_unique<project::State>(project::State::Shared{ tables_.get(), &inputs_ }, snapshot_of(files, *tables_, p_options, &assumed_), nullptr);
	read_members(files);
}

ProjectFiles::ProjectFiles(const FileBytes &p_files, const ProjectFiles *p_before, ProjectOptions p_options) :
		tables_(p_before ? p_before->tables_ : std::make_shared<base::ProjectTables>()),
		state_(std::make_unique<project::State>(project::State::Shared{ tables_.get(), &inputs_ }, snapshot_of(p_files, *tables_, p_options, &assumed_), p_before ? p_before->state_.get() : nullptr)) {
	read_members(p_files);
}

void ProjectFiles::read_members(const FileBytes &p_files) {
	const auto kind_of = [&](const std::string &p_name) {
		const auto found = facts().parts().names->global(tables_->names.intern(p_name).index());
		const std::vector<wire::Global> &meanings = std::get<0>(found);
		const wire::Global::Host *host = meanings.empty() ? nullptr : meanings[0].if_is<wire::Global::Host>();
		return host && host->c.if_is<wire::ClassRef::Engine>() ? NameKind::Engine : (host || (!meanings.empty() && meanings[0].if_is<wire::Global::Decl>()) ? NameKind::Script : NameKind::None);
	};
	for (const base::FileId file : state().snapshot().files()) {
		if (compiler::engine::is_foreign_script(state().snapshot().file(file)->kind)) {
			const std::string path(tables_->paths.text(file).substr(6));
			const auto text = p_files.find(path);
			auto members = std::make_shared<snapshot::ForeignMembers>(extension_of(path) == ".gd" && text != p_files.end() ? read_gdscript(text->second, kind_of) : snapshot::ForeignMembers());
			members->script = file;
			members->source = facts().parts().host->foreign_version();
			inputs_.put_foreign_members(std::move(members));
		}
	}
}

const snapshot::ForeignMembers &ProjectFiles::members(base::FileId p_script) const {
	return *inputs_.foreign_members(p_script, facts().parts().host->foreign_version());
}

// The path in a call such as `get_node("A")` that begins at the token.
static std::optional<std::string> path_argument(const syntax::ParsedFile &p_file, syntax::TokenIndex p_token) {
	const syntax::TokenArray &tokens = p_file.tokens;
	const auto next = [&](syntax::TokenIndex p_from) {
		while (p_from < tokens.size() && syntax::is_trivia(tokens.kind(p_from))) {
			p_from++;
		}
		return p_from;
	};
	const syntax::TokenIndex name = next(p_token);
	const syntax::TokenIndex open = next(name + 1);
	const syntax::TokenIndex path = next(open + 1);
	if (path >= tokens.size() || tokens.kind(path) != syntax::TokenKind::String || tokens.text(open) != "(") {
		return std::nullopt;
	}
	const std::string_view text = tokens.text(name);
	const bool finds = text == "get_node" || text == "get_node_or_null" || text == "has_node";
	return finds ? std::optional<std::string>(syntax::string_value(tokens, path)) : std::nullopt;
}

// The paths in a script that can lead to a node, and whether it is certain that they are
// paths: after `$` and as an argument that names a node, but not in other strings. Also one
// after the other as in `$A.get_node("B")`.
static std::map<std::string, bool> node_paths(const syntax::ParsedFile &p_file) {
	std::map<std::string, bool> found;
	const std::set<std::string> strings = strings_in(p_file);
	for (const std::string &text : strings) {
		found.emplace(text, false);
	}
	for (syntax::TokenIndex token = 0; token < p_file.tokens.size(); token++) {
		if (!syntax::is_trivia(p_file.tokens.kind(token))) {
			if (const std::optional<std::string> path = path_argument(p_file, token)) {
				found[*path] = true;
			}
		}
	}
	for (syntax::NodeIndex node = 0; node < p_file.tree.size(); node++) {
		if (p_file.tree.kind(node) != syntax::NodeKind::GetNode) {
			continue;
		}
		if (const std::optional<std::string> path = syntax::path_of(p_file.tree, p_file.tokens, node)) {
			found[*path] = true;
			for (const std::string &text : strings) {
				found.emplace(*path + "/" + text, false);
			}
			const syntax::TokenIndex after = p_file.tree.end_token(node);
			if (after < p_file.tokens.size() && p_file.tokens.text(after) == ".") {
				if (const std::optional<std::string> more = path_argument(p_file, after + 1)) {
					found[*path + "/" + *more] = true;
				}
			}
		}
	}
	return found;
}

Transcript ProjectFiles::transcript(const front::Items *p_items) const {
	using F = wire::Fact;
	using I = wire::Item;
	Transcript transcript;
	std::vector<F> questions;
	decls().questions(questions);
	facts().parts().names->questions(questions);
	facts().parts().host->questions(questions);
	for (const uint32_t file : facts().parts().scenes->files()) {
		questions.push_back({ F::Saved{ file } });
	}
	for (const outline::Script &script : decls().scripts()) {
		for (const std::string &text : strings_in(*script.tree)) {
			questions.push_back({ F::Resource{ script.outline->file.index(), text } });
			questions.push_back({ F::Resource{ std::nullopt, text } });
		}
	}
	std::map<std::string, bool> paths;
	if (p_items) {
		for (const outline::Script &script : decls().scripts()) {
			for (const auto &[path, certain] : node_paths(*script.tree)) {
				paths[path] = paths[path] || certain;
			}
		}
		for (const outline::Script &script : decls().scripts()) {
			// From a class that stands on no node, no string leads to one.
			const wire::ClassRef cls{ wire::ClassRef::Script{ { script.outline->file.index(), 0 } } };
			wire::Bytes bytes;
			wire::Nodes nodes;
			const bool stands = !facts().answer({ F::Nodes{ cls, "." } }, *p_items, bytes) && wire::decode(bytes, nodes) && !nodes.hits.empty();
			for (const auto &[path, certain] : paths) {
				if (stands || certain) {
					questions.push_back({ F::Nodes{ cls, path } });
				}
			}
		}
	}
	const wire::Bytes missing = wire::encode(wire::Resource{ wire::Resource::Missing{} });
	const wire::Bytes no_nodes = wire::encode(wire::Nodes{});
	const NoItems none;
	const front::Items &items = p_items ? *p_items : none;
	std::set<wire::Bytes> seen;
	for (const F &question : questions) {
		Answered answered{ question, {} };
		// Without scripts of other languages nothing has to be fetched.
		facts().answer(question, items, answered.answer);
		bool nothing = question.kind() == F::Kind::Resource && answered.answer == missing;
		if (const F::Nodes *of = question.if_is<F::Nodes>()) {
			// Of a string that leads to no node, nothing says that it is a path.
			wire::Nodes nodes;
			nothing = answered.answer == no_nodes || (!paths.at(of->path) && wire::decode(answered.answer, nodes) && nodes.hits.empty());
		}
		if (!nothing && seen.insert(wire::encode(question)).second) {
			transcript.facts.push_back(std::move(answered));
		}
	}

	const wire::DeclId prelude{ decls().scripts()[0].outline->file.index(), 0 };
	const auto find = [&](wire::DeclId p_in, const char *p_name) { return decls().named(p_in, tables_->names.intern(p_name).index()).at(0); };
	const wire::DeclId message = find(find(prelude, "ConversionError"), "message");
	transcript.items.push_back({ I{ I::Type{ message, wire::Part{ wire::Part::Value{} } } }, wire::encode(std::optional<wire::View>(wire::View{ wire::View::Builtin{ wire::Builtin::String } })) });
	int64_t number = 0;
	for (const wire::DeclId reason : decls().members(find(prelude, "CancelReason"))) {
		transcript.items.push_back({ I{ I::Const{ reason } }, wire::encode(wire::ConstAns{ wire::ConstAns::Value{ wire::ConstVal{ wire::ConstVal::Int{ number++ } } } }) });
	}

	transcript.files.emplace_back(prelude.file, "");
	for (const base::FileId file : state_->snapshot().files()) {
		transcript.files.emplace_back(file.index(), tables_->paths.text(file));
	}
	for (const outline::Script &script : decls().scripts()) {
		std::vector<wire::DeclId> ids;
		for (const auto &[id, place] : decls().declarations(script.outline->file.index())) {
			ids.push_back(id);
		}
		transcript.decls.emplace_back(script.outline->file.index(), std::move(ids));
	}
	// Last, as an answer can give a name its number.
	for (uint32_t i = 0; i < tables_->names.size(); i++) {
		transcript.names.emplace_back(i, tables_->names.text(tables_->names.at(i)));
	}
	return transcript;
}

} // namespace petrichor::tests
