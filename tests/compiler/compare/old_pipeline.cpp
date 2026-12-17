#include "adapter/editor/snapshot_facts.h"
#include "compare/old_render.h"
#include "compare/pipeline.h"
#include "compare/replay.h"
#include "compiler/analysis.h"
#include "compiler/compiler.h"
#include "compiler/workspace.h"

#include <algorithm>
#include <cctype>
#include <charconv>
#include <functional>
#include <optional>

namespace petrichor::compare {

namespace {

constexpr RecordKind OLD_KINDS[] = { RecordKind::Summary, RecordKind::Diagnostic, RecordKind::Reference, RecordKind::NodePath, RecordKind::Module, RecordKind::Verify };

std::string hex(uint64_t p_value) {
	char digits[16];
	const char *end = std::to_chars(digits, digits + sizeof(digits), p_value, 16).ptr;
	return "0x" + std::string(digits, size_t(end - digits));
}

// Where pet check prints a diagnostic (pet_editor_plugin.cpp:1943-1954): its
// line when it has one, then its column when it has one.
std::string printed_start(int64_t p_line, int64_t p_column) {
	if (p_line <= 0) {
		return "-";
	}
	return p_column > 0 ? std::to_string(p_line) + ":" + std::to_string(p_column) : std::to_string(p_line);
}

const char *severity_name(compiler::Severity p_severity) {
	switch (p_severity) {
		case compiler::Severity::Error:
			return "error";
		case compiler::Severity::Warning:
			return "warning";
		case compiler::Severity::Hint:
			return "hint";
	}
	return "";
}

const char *decl_kind_name(compiler::DeclId::Kind p_kind) {
	using Kind = compiler::DeclId::Kind;
	switch (p_kind) {
		case Kind::Script:
			return "Script";
		case Kind::Foreign:
			return "Foreign";
		case Kind::Engine:
			return "Engine";
		case Kind::Language:
			return "Language";
		case Kind::Local:
			return "Local";
		case Kind::Node:
			return "Node";
		case Kind::Autoload:
			return "Autoload";
		case Kind::Unresolved:
			return "Unresolved";
	}
	return "";
}

const char *symbol_kind_name(compiler::SymbolKind p_kind) {
	using Kind = compiler::SymbolKind;
	switch (p_kind) {
		case Kind::Class:
			return "Class";
		case Kind::Constant:
			return "Constant";
		case Kind::Property:
			return "Property";
		case Kind::Method:
			return "Method";
		case Kind::Signal:
			return "Signal";
		case Kind::Enum:
			return "Enum";
		case Kind::Local:
			return "Local";
		case Kind::LocalConstant:
			return "LocalConstant";
	}
	return "";
}

// As Godot's String::get_extension() then to_lower() take it
// (core/string/ustring.cpp:5049-5056; 6b1d992). Lowering ASCII is enough to
// tell "tscn" and "scn".
std::string lower_extension(const std::string &p_path) {
	const size_t dot = p_path.rfind('.');
	const size_t slash = p_path.find_last_of("/\\");
	if (dot == std::string::npos || (slash != std::string::npos && dot < slash)) {
		return std::string();
	}
	std::string extension = p_path.substr(dot + 1);
	std::transform(extension.begin(), extension.end(), extension.begin(), [](char p_char) { return char(std::tolower(static_cast<unsigned char>(p_char))); });
	return extension;
}

std::string file_of(const std::string &p_class) {
	return p_class.substr(0, p_class.find("::"));
}

// The nodes of a NodePathWalk as tests/compare/format.md §6 writes them.
std::string walked(const compiler::NodePathWalk::Node &p_node) {
	std::string text = p_node.path;
	for (const auto &[scene, path] : p_node.scenes) {
		text += ";" + scene + "@" + path;
	}
	return text;
}

// A local by the line and column of its declaration, in the text of its
// file: `p_text`, that of `p_path`, or the one `p_project` gives.
std::string target(const compiler::DeclId &p_id, const std::string &p_path, const std::string *p_text, const compiler::ProjectApi &p_project) {
	std::string name = p_id.name;
	if (p_id.kind == compiler::DeclId::Kind::Local) {
		std::optional<std::string> other;
		std::string_view text;
		if (p_text && p_id.scope == p_path) {
			text = *p_text;
		} else if ((other = p_project.script_source(p_id.scope))) {
			text = *other;
		}
		name = position(text, p_id.local_offset());
	}
	return std::string(decl_kind_name(p_id.kind)) + "|" + p_id.scope + "|" + name;
}

// `p_text` is the source of the script compiled, null for a scene's check,
// whose references are all in the scene.
void add_references(const std::string &p_file, const std::string &p_via, const compiler::CompileResult &p_result, const std::string *p_text, const compiler::ProjectApi &p_project, std::vector<Record> &r_records) {
	for (const compiler::Reference &reference : p_result.references) {
		ReferenceFields fields;
		if (p_text && reference.scene.empty()) {
			fields.start = position(*p_text, reference.begin);
			fields.end = position(*p_text, reference.end);
		}
		fields.via = p_via;
		fields.target = target(reference.target, p_file, p_text, p_project);
		if (reference.declares) {
			fields.declares = symbol_kind_name(*reference.declares);
		}
		if (reference.overrides) {
			fields.overrides = target(*reference.overrides, p_file, p_text, p_project);
		}
		fields.type = reference.type;
		fields.scene = reference.scene;
		fields.node = reference.node;
		fields.resource = reference.resource;
		fields.property = reference.property;
		const compiler::SceneConnection &connection = reference.connection;
		if (!connection.signal.empty() || !connection.source.empty() || !connection.target.empty() || !connection.method.empty()) {
			fields.connection = connection.signal + "|" + connection.source + "|" + connection.target + "|" + connection.method;
		}
		const compiler::SceneNamedMember &named = reference.named;
		if (!named.from.empty() || !named.animation.empty() || !named.node.empty() || !named.name.empty()) {
			fields.named = named.from + "|" + named.animation + "|" + named.node + "|" + named.name + "|" + (named.method ? "method" : "property");
		}
		for (const int index : reference.value_path) {
			fields.value_path += (fields.value_path.empty() ? "" : ",") + std::to_string(index);
		}
		r_records.push_back(reference_record(p_file, fields));
	}
}

// pet check as the editor runs it, build_project(false, true)
// (src/adapter/editor/script_compiler.cpp:201-246), over the replayed project.
class OldRun {
public:
	OldRun(const ReplayProject &p_project, const ReplayEngine &p_engine, Observations &r_observations) :
			project(p_project), workspace(p_project), analysis(p_engine, workspace), observations(r_observations) {}

	void run(const SnapshotDir &p_snapshot, uint64_t p_seed);

private:
	const ReplayProject &project;
	compiler::Workspace workspace;
	compiler::Analysis analysis;
	Observations &observations;
	// compile_script()'s `extending`: the scripts whose bases are being
	// compiled (script_compiler.cpp:129-141).
	std::vector<std::string> extending;

	bool image(const std::string &p_path, const std::string &p_source);
	bool loads(const std::string &p_path, const compiler::CompileResult &p_result, std::string &r_load_error);
	bool compiled(const std::string &p_from, const std::string &p_class);
	void link(const std::string &p_path, const bytecode::Module &p_module);
};

// compile_script() in the build's pass: whether it gives an image.
bool OldRun::image(const std::string &p_path, const std::string &p_source) {
	const std::shared_ptr<const compiler::CompileResult> result = analysis.compile(p_path, p_source);
	std::string ignored;
	return result->errors.empty() && loads(p_path, *result, ignored);
}

// What compile_script() does with a result without errors
// (script_compiler.cpp:118-152), but for what ClassImage::load() reports
// itself, which needs the runtime.
bool OldRun::loads(const std::string &p_path, const compiler::CompileResult &p_result, std::string &r_load_error) {
	std::string problem;
	if (!bytecode::verify(p_result.module, problem)) {
		r_load_error = "internal compiler error: " + problem;
		return false;
	}
	const std::string &base = p_result.module.base_script;
	if (!base.empty() && !compiled(p_path, base)) {
		r_load_error = "Base script " + base + " could not be compiled.";
		return false;
	}
	link(p_path, p_result.module);
	return true;
}

// compile_script()'s loader of a class of another file
// (script_compiler.cpp:130-141), which compiles that file in the same pass.
// Its message for files that extend each other is replaced by the caller's,
// or is one of ClassImage::load().
bool OldRun::compiled(const std::string &p_from, const std::string &p_class) {
	const std::string file = file_of(p_class);
	if (std::find(extending.begin(), extending.end(), file) != extending.end()) {
		return false;
	}
	extending.push_back(p_from);
	const bool made = image(file, project.script_source(file).value_or(std::string()));
	extending.pop_back();
	return made;
}

// The bases of the inner classes in other files, compiled in the order
// ClassImage::load() links the classes (src/runtime/class_image.cpp:447-510),
// up to the first it cannot have.
void OldRun::link(const std::string &p_path, const bytecode::Module &p_module) {
	std::vector<std::pair<std::string, const bytecode::Module *>> classes;
	const std::function<void(const std::string &, const bytecode::Module &)> collect = [&](const std::string &p_class, const bytecode::Module &p_class_module) {
		classes.emplace_back(p_class, &p_class_module);
		for (const bytecode::Module &inner : p_class_module.inner_classes) {
			collect(p_class + "::" + inner.name, inner);
		}
	};
	collect(p_path, p_module);
	enum class State {
		Waiting,
		Linking,
		Linked,
	};
	std::vector<State> states(classes.size(), State::Waiting);
	const std::function<bool(size_t)> linked = [&](size_t p_index) {
		if (states[p_index] != State::Waiting) {
			return states[p_index] == State::Linked;
		}
		states[p_index] = State::Linking;
		const std::string &base = classes[p_index].second->base_script;
		if (p_index > 0 && !base.empty()) {
			if (file_of(base) == p_path) {
				const auto found = std::find_if(classes.begin(), classes.end(), [&](const auto &p_class) { return p_class.first == base; });
				if (found == classes.end() || !linked(size_t(found - classes.begin()))) {
					return false;
				}
			} else if (!compiled(p_path, base)) {
				return false;
			}
		}
		states[p_index] = State::Linked;
		return true;
	};
	for (size_t i = 0; i < classes.size() && linked(i); i++) {
	}
}

void OldRun::run(const SnapshotDir &p_snapshot, uint64_t p_seed) {
	const compiler::Analysis::Pass pass(analysis, &project);
	std::vector<Record> &records = observations.records;
	int64_t failed = 0;
	const std::vector<std::string> scripts = p_seed ? shuffled(p_snapshot.manifest().pet_order, p_seed) : p_snapshot.manifest().pet_order;
	for (const std::string &path : scripts) {
		const std::string source = project.script_source(path).value_or(std::string());
		const std::shared_ptr<const compiler::CompileResult> result = analysis.compile(path, source);
		std::string load_error;
		const bool loaded = result->errors.empty() && loads(path, *result, load_error);
		std::vector<compiler::Diagnostic> found = result->errors;
		if (!loaded && found.empty()) {
			found.emplace_back().message = load_error;
		}
		failed += !found.empty();
		found.insert(found.end(), result->warnings.begin(), result->warnings.end());
		for (const compiler::Diagnostic &each : found) {
			records.push_back(diagnostic_record(path, diagnostic_fields(each)));
		}
		add_compiled_records(path, source, *result, project, records);
	}
	const std::vector<std::string> scenes = p_seed ? shuffled(project.scene_paths(), p_seed + 1) : project.scene_paths();
	const std::vector<std::shared_ptr<const compiler::CompileResult>> results = analysis.check_scenes(scenes);
	int64_t scene_files = 0;
	for (size_t i = 0; i < scenes.size(); i++) {
		failed += !results[i]->errors.empty();
		for (const compiler::Diagnostic &error : results[i]->errors) {
			records.push_back(diagnostic_record(error.file, diagnostic_fields(error)));
		}
		add_scene_records(scenes[i], *results[i], project, records);
		const std::string extension = lower_extension(scenes[i]);
		scene_files += extension == "tscn" || extension == "scn";
	}
	records.push_back(summary_record(int64_t(scripts.size()), scene_files, int64_t(scenes.size()) - scene_files, failed));
}

class OldPipeline final : public Pipeline {
public:
	std::string name() const override { return "old"; }
	bool run(const SnapshotDir &p_snapshot, const RunOptions &p_options, Observations &r_observations) override;
};

bool OldPipeline::run(const SnapshotDir &p_snapshot, const RunOptions &p_options, Observations &r_observations) {
	r_observations.pipeline = name();
	r_observations.snapshot = p_snapshot.dir();
	r_observations.build = p_snapshot.manifest().build;
	r_observations.seed = p_options.seed;
	r_observations.kinds.clear();
	for (const RecordKind kind : OLD_KINDS) {
		if (p_options.kinds.empty() || p_options.kinds.count(kind)) {
			r_observations.kinds.insert(kind);
		}
	}
	std::vector<std::string> &notes = r_observations.notes;
	if (p_snapshot.manifest().compiler_id != compiler::compiler_id()) {
		notes.push_back("not run: the snapshot was exported by the compiler " + hex(p_snapshot.manifest().compiler_id) + ", and this is " + hex(compiler::compiler_id()) + ".");
		return false;
	}
	const auto project_facts = std::make_shared<snapshot_io::ProjectFacts>();
	const auto engine_facts = std::make_shared<snapshot_io::EngineFacts>();
	snapshot_io::JsonErrors errors;
	const bool project_decoded = p_snapshot.project_facts(*project_facts, errors);
	const bool engine_decoded = p_snapshot.engine_facts(*engine_facts, errors);
	if (!project_decoded || !engine_decoded || !errors.empty()) {
		const size_t shown = std::min<size_t>(errors.messages.size(), 20);
		for (size_t i = 0; i < shown; i++) {
			notes.push_back("not run: " + errors.messages[i]);
		}
		notes.push_back(shown < errors.messages.size() ? "not run: " + std::to_string(errors.messages.size() - shown) + " more errors in the facts." : std::string("not run: the facts do not decode."));
		return false;
	}
	const ReplayProject project(project_facts);
	const ReplayEngine engine(engine_facts);
	const size_t first = r_observations.records.size();
	OldRun(project, engine, r_observations).run(p_snapshot, p_options.seed);
	std::vector<Record> &records = r_observations.records;
	records.erase(std::remove_if(records.begin() + std::ptrdiff_t(first), records.end(), [&](const Record &p_record) { return !r_observations.kinds.count(p_record.kind); }), records.end());
	notes.push_back("not reproduced: what ClassImage::load() reports itself, as when linking, computing constants or loading the base of an inner class fails, which needs the runtime.");
	const Misses misses = project.misses();
	for (const auto &[method, count] : misses.counts) {
		std::string examples;
		const auto listed = misses.examples.find(method);
		for (const std::string &key : listed == misses.examples.end() ? std::vector<std::string>() : listed->second) {
			examples += (examples.empty() ? "" : ", ") + key;
		}
		notes.push_back("replay missed " + method + " " + std::to_string(count) + " time(s): " + examples);
	}
	return true;
}

uint64_t splitmix64(uint64_t &r_state) {
	uint64_t z = (r_state += 0x9E3779B97F4A7C15ull);
	z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ull;
	z = (z ^ (z >> 27)) * 0x94D049BB133111EBull;
	return z ^ (z >> 31);
}

} // namespace

DiagnosticFields diagnostic_fields(const compiler::Diagnostic &p_diagnostic) {
	DiagnosticFields fields;
	fields.start = printed_start(p_diagnostic.line, p_diagnostic.column);
	fields.severity = severity_name(p_diagnostic.severity);
	fields.message = p_diagnostic.message;
	fields.warning = p_diagnostic.warning;
	return fields;
}

void add_compiled_records(const std::string &p_path, const std::string &p_source, const compiler::CompileResult &p_result, const compiler::ProjectApi &p_project, std::vector<Record> &r_records) {
	add_references(p_path, "compile", p_result, &p_source, p_project, r_records);
	for (const compiler::NodePathWalk &walk : p_result.node_paths) {
		NodePathFields fields;
		fields.start = position(p_source, walk.begin);
		fields.end = position(p_source, walk.end);
		fields.text = walk.text;
		fields.scene = walk.scene;
		fields.from = walked(walk.from);
		fields.to = walked(walk.to);
		r_records.push_back(node_path_record(p_path, fields));
	}
	if (p_result.errors.empty()) {
		add_module_records(p_path, p_result.module, r_records);
		r_records.push_back(verify_record(p_path, p_result.module));
	}
}

void add_scene_records(const std::string &p_path, const compiler::CompileResult &p_result, const compiler::ProjectApi &p_project, std::vector<Record> &r_records) {
	add_references(p_path, "scene:" + p_path, p_result, nullptr, p_project, r_records);
}

std::unique_ptr<Pipeline> make_old_pipeline() {
	return std::make_unique<OldPipeline>();
}

bool godot_observations(const SnapshotDir &p_snapshot, Observations &r_observations, std::string &r_error) {
	snapshot_io::GodotCheck check;
	snapshot_io::JsonErrors errors;
	if (!p_snapshot.godot_check(check, errors) || !errors.empty()) {
		r_error = errors.empty() ? std::string(snapshot_io::CHECK_FILE) + ": cannot be read." : errors.messages[0];
		for (size_t i = 1; i < errors.messages.size(); i++) {
			r_error += "\n" + errors.messages[i];
		}
		return false;
	}
	r_observations.pipeline = "godot";
	r_observations.snapshot = p_snapshot.dir();
	r_observations.build = p_snapshot.manifest().build;
	r_observations.seed = 0;
	r_observations.kinds = { RecordKind::Summary, RecordKind::Diagnostic };
	r_observations.records.push_back(summary_record(check.scripts, check.scenes, check.resources, check.failed));
	for (const snapshot_io::CheckDiagnostic &diagnostic : check.diagnostics) {
		DiagnosticFields fields;
		fields.start = printed_start(diagnostic.line, diagnostic.column);
		fields.severity = diagnostic.severity;
		fields.message = diagnostic.message;
		fields.warning = diagnostic.warning;
		r_observations.records.push_back(diagnostic_record(diagnostic.file, fields));
	}
	return true;
}

std::vector<std::string> shuffled(std::vector<std::string> p_items, uint64_t p_seed) {
	uint64_t state = p_seed;
	for (size_t i = p_items.size(); i > 1; i--) {
		std::swap(p_items[i - 1], p_items[size_t(splitmix64(state) % uint64_t(i))]);
	}
	return p_items;
}

} // namespace petrichor::compare
