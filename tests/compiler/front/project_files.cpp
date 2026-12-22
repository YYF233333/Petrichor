#include "front/project_files.h"

#include "front/engine_table.h"

#include <algorithm>
#include <map>
#include <set>

namespace petrichor::tests {

namespace base = compiler::base;
namespace engine = compiler::engine;
namespace front = compiler::front;
namespace names = compiler::names;
namespace outline = compiler::outline;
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
snapshot::ProjectSettings settings_of(const std::string &p_text, base::ProjectTables &r_tables) {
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
				settings.main_scene = r_tables.paths.intern(value);
			} else if (section == "autoload") {
				const bool singleton = value[0] == '*';
				value = value.substr(singleton);
				settings.autoloads.push_back({ r_tables.names.intern(key), r_tables.paths.intern(value), singleton, extension_of(value) == ".tscn" });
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
		if (path == "project.godot" || (kind != KINDS.end() && (kind->second.first == FileKind::Script || kind->second.first == FileKind::TextScene || kind->second.first == FileKind::TextResource))) {
			bytes = file_bytes(entry.path());
		}
		files.emplace(path, std::string(bytes.begin(), bytes.end()));
	}
	return files;
}

ProjectFiles::ProjectFiles(const std::filesystem::path &p_folder, ProjectOptions p_options, const Transcript *p_numbers) :
		tables_(std::make_shared<base::ProjectTables>()) {
	numbered_ = !p_numbers || number(*p_numbers, *tables_);
	read(files_in(p_folder), p_options, nullptr);
}

ProjectFiles::ProjectFiles(const FileBytes &p_files, const ProjectFiles *p_before) :
		tables_(p_before ? p_before->tables_ : std::make_shared<base::ProjectTables>()) {
	read(p_files, {}, p_before ? p_before->facts_->parts().host.get() : nullptr);
}

// The files come in the order of their paths, so in one order everywhere.
void ProjectFiles::read(const FileBytes &p_files, ProjectOptions p_options, const engine::HostFacts *p_before) {
	base::ProjectTables &tables = *tables_;
	snapshot::SnapshotBuilder builder(tables.paths, 1, snapshot::Snapshot::View::Disk, engine_table());
	std::vector<outline::Script> scripts;
	const auto add_script = [&](base::FileId p_file, std::shared_ptr<const base::SourceText> p_text) {
		outline::Script script;
		script.tree = syntax::parse(p_file, std::move(p_text));
		script.names = std::make_shared<const syntax::TokenNames>(script.tree->tokens, tables.names);
		script.outline = outline::build_outline(*script.tree, tables);
		scripts.push_back(std::move(script));
	};
	const auto add_file = [&](const std::string &p_path, FileKind p_kind, const std::string &p_type, std::shared_ptr<const base::SourceText> p_text) {
		snapshot::FileEntry file;
		file.path = tables.paths.intern(p_path);
		file.kind = p_kind;
		file.text = std::move(p_text);
		builder.set_resource(file.path, { p_type, "" });
		builder.set_file(std::move(file));
	};
	add_script(tables.paths.intern(""), base::SourceText::make(std::string(outline::PRELUDE)));
	std::set<std::string> named;
	for (const auto &[name, bytes] : p_files) {
		const std::string path = "res://" + name;
		if (name == "project.godot") {
			builder.set_settings(settings_of(bytes, tables));
		}
		const auto kind = KINDS.find(extension_of(path));
		if (kind == KINDS.end()) {
			continue;
		}
		const auto [file_kind, type] = kind->second;
		if (file_kind == FileKind::Script) {
			const std::shared_ptr<const base::SourceText> text = base::SourceText::make(bytes);
			add_file(path, file_kind, type, text);
			add_script(tables.paths.intern(path), text);
			named.merge(strings_in(*scripts.back().tree));
		} else if (file_kind == FileKind::TextScene || file_kind == FileKind::TextResource) {
			add_file(path, file_kind, file_kind == FileKind::TextResource ? type_in(bytes) : type, base::SourceText::make(bytes));
		} else {
			add_file(path, file_kind, type, nullptr);
		}
	}
	for (const std::string &path : named) {
		const auto kind = KINDS.find(extension_of(path));
		const bool script = kind != KINDS.end() && (kind->second.first == FileKind::Script || kind->second.first == FileKind::GDScript || kind->second.first == FileKind::CSharp);
		if (p_options.assume_files && path.rfind("res://", 0) == 0 && kind != KINDS.end() && !script && !p_files.count(path.substr(6))) {
			add_file(path, kind->second.first, kind->second.second, nullptr);
			assumed_++;
		}
	}
	snapshot_ = builder.build();
	// Without an engine nothing reads a binary file, or one that is only taken to be there.
	for (const base::FileId id : snapshot_->files()) {
		const snapshot::FileEntry &file = *snapshot_->file(id);
		const bool binary = file.kind == FileKind::BinaryScene || file.kind == FileKind::BinaryResource;
		if (binary || (!file.text && (file.kind == FileKind::TextScene || file.kind == FileKind::TextResource))) {
			const auto model = std::make_shared<compiler::scene::SceneModel>();
			model->key.path = id;
			model->content = file.fingerprint();
			model->origin = compiler::scene::Origin::Engine;
			model->diagnostics.push_back({ base::Severity::Error, { id, file.fingerprint(), {} }, "Not read.", "", "", {} });
			inputs_.put_scene_model(model);
		}
	}

	front::ProjectFacts::Parts parts;
	parts.tables = &tables;
	parts.decls = std::make_shared<const outline::DeclFacts>(tables, std::move(scripts), nullptr, 1);
	parts.host = std::make_shared<const engine::HostFacts>(tables, snapshot_, inputs_, p_before, 1);
	parts.scenes = std::make_shared<const compiler::scene::SceneFacts>(tables, snapshot_, inputs_, nullptr, 1);
	parts.names = std::make_shared<const names::NameFacts>(tables, snapshot_, *parts.decls, *parts.host, *parts.scenes, nullptr, 1);
	facts_ = std::make_unique<front::ProjectFacts>(std::move(parts), 1);
}

Transcript ProjectFiles::transcript() const {
	using F = wire::Fact;
	using I = wire::Item;
	Transcript transcript;
	std::vector<F> questions;
	decls().questions(questions);
	facts_->parts().names->questions(questions);
	facts_->parts().host->questions(questions);
	for (const uint32_t file : facts_->parts().scenes->files()) {
		questions.push_back({ F::Saved{ file } });
	}
	for (const outline::Script &script : decls().scripts()) {
		for (const std::string &text : strings_in(*script.tree)) {
			questions.push_back({ F::Resource{ script.outline->file.index(), text } });
			questions.push_back({ F::Resource{ std::nullopt, text } });
		}
	}
	const wire::Bytes missing = wire::encode(wire::Resource{ wire::Resource::Missing{} });
	std::set<wire::Bytes> seen;
	for (const F &question : questions) {
		Answered answered{ question, {} };
		// Without scripts of other languages nothing has to be fetched.
		facts_->answer(question, NoItems(), answered.answer);
		const bool nothing = question.kind() == F::Kind::Resource && answered.answer == missing;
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
	for (const base::FileId file : snapshot_->files()) {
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
