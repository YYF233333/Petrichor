#include "helpers.h"

#include "compiler/analysis.h"
#include "compiler/lexer.h"
#include "conventions.h"
#include "fake_engine.h"

#include <iterator>
#include <random>
#include <set>

namespace petrichor::tests {

const compiler::EngineApi &fake_engine() {
	static const FakeEngine engine;
	return engine;
}

void check_verified(const compiler::CompileResult &p_result) {
	std::string error;
	CHECK_MESSAGE(bytecode::verify(p_result.module, error), error);
}

static uint64_t fuzz_seed = 0;
static int fuzz_count = 0;

void fuzz(uint64_t p_seed, int p_count) {
	fuzz_seed = p_seed;
	fuzz_count = p_count;
}

#define PETRICHOR_FUZZ_NONE(m_name, m_text)
#define PETRICHOR_FUZZ_SPELLING(m_name, m_text) m_text,

// One slip of typing: a token deleted, repeated, swapped with the next or
// replaced by another of its kind, or a line deleted or copied from elsewhere.
static std::string mutated(const std::string &p_source, std::mt19937_64 &r_random) {
	// Keywords and punctuation, by kind(); identifiers and literals come from
	// the source.
	static const std::vector<std::string> spelled[] = { {}, {}, { PETRICHOR_TOKENS(PETRICHOR_FUZZ_NONE, PETRICHOR_FUZZ_SPELLING, PETRICHOR_FUZZ_NONE) }, { PETRICHOR_TOKENS(PETRICHOR_FUZZ_NONE, PETRICHOR_FUZZ_NONE, PETRICHOR_FUZZ_SPELLING) } };
	const auto pick = [&](size_t p_count) { return size_t(r_random() % p_count); };
	std::vector<compiler::Diagnostic> ignored;
	const std::shared_ptr<const compiler::SourceFile> file = compiler::tokenize(p_source, ignored);
	std::vector<compiler::Token> tokens;
	std::copy_if(file->tokens.begin(), file->tokens.end(), std::back_inserter(tokens), [](const compiler::Token &p_token) { return p_token.length > 0; });
	const auto text = [&](const compiler::Token &p_token) { return p_source.substr(p_token.offset, p_token.length); };
	// Identifiers, literals, keywords and punctuation.
	const auto kind = [](const compiler::Token &p_token) { return p_token.kind == compiler::TokenKind::Identifier ? 0 : 1 + int(p_token.kind >= compiler::TokenKind::Await) + int(p_token.kind >= compiler::TokenKind::At); };
	std::string result = p_source;
	if (tokens.size() >= 2 && pick(4) > 0) {
		const size_t at = pick(tokens.size() - 1);
		const compiler::Token &token = tokens[at];
		const compiler::Token &next = tokens[at + 1];
		switch (pick(4)) {
			case 0:
				return result.erase(token.offset, token.length);
			case 1:
				return result.insert(token.end(), " " + text(token));
			case 2:
				return result.replace(next.offset, next.length, text(token)).replace(token.offset, token.length, text(next));
			default: {
				std::vector<std::string> others = spelled[kind(token)];
				for (const compiler::Token &other : tokens) {
					if (kind(other) == kind(token) && kind(token) < 2) {
						others.push_back(text(other));
					}
				}
				return result.replace(token.offset, token.length, others[pick(others.size())]);
			}
		}
	}
	const std::vector<uint32_t> &starts = file->line_starts;
	const auto line = [&](size_t p_line) { return p_source.substr(starts[p_line], p_line + 1 < starts.size() ? starts[p_line + 1] - starts[p_line] : std::string::npos); };
	const size_t at = pick(starts.size());
	if (pick(2) == 0) {
		return result.erase(starts[at], line(at).size());
	}
	std::string copied = line(pick(starts.size()));
	if (copied.empty() || copied.back() != '\n') {
		copied += "\n";
	}
	return result.insert(starts[at], copied);
}

void check_mutants(const std::string &p_source, const std::function<compiler::CompileResult(const std::string &)> &p_compile) {
	const uint64_t hash = bytecode::hash_source(p_source);
	for (int i = 0; i < fuzz_count; i++) {
		std::mt19937_64 random(hash ^ (fuzz_seed * 0x9E3779B97F4A7C15ull + uint64_t(i)));
		std::string mutant = mutated(p_source, random);
		if (random() % 2 == 0) {
			mutant = mutated(mutant, random);
		}
		INFO("mutant ", i, " of --fuzz=", fuzz_seed, ":", fuzz_count, ":\n", mutant);
		const compiler::CompileResult result = p_compile(mutant);
		if (result.ok()) {
			check_verified(result);
		}
	}
}

void require_ok(const compiler::CompileResult &p_result) {
	REQUIRE_MESSAGE(p_result.ok(), messages(p_result));
}

compiler::CompileResult compile(const std::string &p_source) {
	check_syntax_conventions(p_source);
	check_formatting(p_source);
	compiler::CompileResult result = compiler::compile(p_source, fake_engine());
	if (result.ok()) {
		check_verified(result);
		check_references(p_source, fake_engine(), compiler::CompileOptions());
		check_recovery(p_source, [](const std::string &p_cut) { compiler::compile(p_cut, fake_engine()); });
	}
	check_mutants(p_source, [](const std::string &p_mutant) { return compiler::compile(p_mutant, fake_engine()); });
	return result;
}

void FakeProject::add_script(const std::string &p_path, const std::string &p_source, const std::string &p_class_name) {
	sources[p_path] = p_source;
	if (!p_class_name.empty()) {
		global_classes[p_class_name] = p_path;
	}
}

std::vector<std::string> FakeProject::scene_paths() const {
	std::vector<std::string> paths;
	for (const compiler::Scene &scene : scenes) {
		paths.push_back(scene.path);
	}
	return paths;
}

std::optional<compiler::Scene> FakeProject::scene(const std::string &p_path) const {
	for (const compiler::Scene &scene : scenes) {
		if (scene.path == p_path) {
			return scene;
		}
	}
	return std::nullopt;
}

std::optional<compiler::ResourceInfo> FakeProject::resource(const std::string &p_path) const {
	const auto found = resources.find(p_path);
	return found == resources.end() ? std::nullopt : std::optional<compiler::ResourceInfo>(found->second);
}

std::string FakeProject::uid_path(const std::string &p_uid) const {
	const auto found = uids.find(p_uid);
	return found == uids.end() ? std::string() : found->second;
}

std::string FakeProject::global_class_path(const std::string &p_name) const {
	const auto found = global_classes.find(p_name);
	return found == global_classes.end() ? std::string() : found->second;
}

std::string FakeProject::autoload_path(const std::string &p_name) const {
	const auto found = autoloads.find(p_name);
	return found == autoloads.end() ? std::string() : found->second;
}

std::vector<std::string> FakeProject::autoload_names() const {
	std::vector<std::string> names;
	for (const auto &entry : autoloads) {
		names.push_back(entry.first);
	}
	return names;
}

std::vector<std::string> FakeProject::script_paths() const {
	std::vector<std::string> paths;
	for (const auto &entry : sources) {
		paths.push_back(entry.first);
	}
	return paths;
}

std::optional<std::string> FakeProject::script_source(const std::string &p_path) const {
	const auto found = sources.find(p_path);
	return found == sources.end() ? std::nullopt : std::optional<std::string>(found->second);
}

// As the editor answers: without loading the script, only what the global
// class list says.
std::optional<compiler::ForeignClass> FakeProject::foreign_class(const std::string &p_path, bool p_members) const {
	const auto found = foreign.find(p_path);
	if (found == foreign.end() || (p_members && unloadable.count(p_path))) {
		return std::nullopt;
	}
	compiler::ForeignClass result = found->second;
	result.members_known = p_members;
	const auto named = std::find_if(global_classes.begin(), global_classes.end(), [&](const auto &p_entry) { return p_entry.second == p_path; });
	if (named != global_classes.end()) {
		result.name = named->first;
	}
	if (!p_members) {
		result.properties.clear();
		result.methods.clear();
		result.signals.clear();
		result.constants.clear();
		if (named == global_classes.end()) {
			result.native.clear();
		}
	}
	return result;
}

compiler::CompileResult compile_in(const std::string &p_source, const FakeProject &p_project, bool p_declarations_only) {
	compiler::CompileOptions options;
	options.path = "res://test.pet";
	options.project = &p_project;
	options.mode = p_declarations_only ? compiler::CheckMode::Declarations : compiler::CheckMode::Program;
	check_syntax_conventions(p_source);
	check_formatting(p_source);
	compiler::CompileResult result = compiler::compile(p_source, fake_engine(), options);
	if (result.ok()) {
		check_verified(result);
	}
	if (result.errors.empty()) {
		check_references(p_source, fake_engine(), options);
		check_recovery(p_source, [&](const std::string &p_cut) { compiler::compile(p_cut, fake_engine(), options); });
	}
	check_mutants(p_source, [&](const std::string &p_mutant) { return compiler::compile(p_mutant, fake_engine(), options); });
	return result;
}

compiler::CompileResult check_scenes_in(const std::string &p_source, FakeProject p_project) {
	p_project.add_script("res://test.pet", p_source);
	compiler::Workspace workspace(p_project);
	compiler::Analysis analysis(fake_engine(), workspace);
	const compiler::Analysis::Pass pass(analysis);
	compiler::CompileResult result;
	const std::vector<std::string> paths = p_project.scene_paths();
	// Together, as a whole-project check makes them, sharing what scenes that
	// place the same script share.
	const std::vector<std::shared_ptr<const compiler::CompileResult>> together = analysis.check_scenes(paths);
	for (const std::shared_ptr<const compiler::CompileResult> &checked : together) {
		result.errors.insert(result.errors.end(), checked->errors.begin(), checked->errors.end());
		result.references.insert(result.references.end(), checked->references.begin(), checked->references.end());
	}
	// Each alone, from the start, gives the same (Analysis::check_scenes()).
	for (size_t i = 0; i < paths.size(); i++) {
		compiler::Workspace alone_workspace(p_project);
		compiler::Analysis alone(fake_engine(), alone_workspace);
		const compiler::Analysis::Pass alone_pass(alone);
		CHECK_MESSAGE(described(*alone.check_scene(paths[i])) == described(*together[i]), paths[i]);
	}
	return result;
}

std::string described(const compiler::CompileResult &p_result) {
	std::string text;
	for (const std::vector<compiler::Diagnostic> *list : { &p_result.errors, &p_result.warnings }) {
		for (const compiler::Diagnostic &d : *list) {
			text += d.file + ":" + std::to_string(d.begin) + "-" + std::to_string(d.end) + ":" + std::to_string(d.line) + ": " + d.message + "\n";
		}
	}
	for (const compiler::Reference &r : p_result.references) {
		text += std::to_string(int(r.target.kind)) + " " + r.target.scope + " " + r.target.name + " " + std::to_string(r.begin) + "-" + std::to_string(r.end) + " " + r.scene + " " + r.node + " " + r.resource + " " + r.property + " " + r.type + (r.declares ? " declares" : "") + (r.overrides ? " overrides " + r.overrides->name : "") + "\n";
	}
	if (p_result.ok()) {
		const std::vector<uint8_t> bytes = bytecode::serialize(p_result.module);
		text += std::string(bytes.begin(), bytes.end());
	}
	return text;
}

std::string messages(const compiler::CompileResult &p_result) {
	std::string text;
	for (const compiler::Diagnostic &d : p_result.errors) {
		text += std::to_string(d.line) + ":" + std::to_string(d.column) + ": " + d.message + "\n";
	}
	return text;
}

std::vector<std::string> errors_of(const std::string &p_source) {
	std::vector<std::string> result;
	for (const compiler::Diagnostic &d : compile(p_source).errors) {
		result.push_back(std::to_string(d.line) + ":" + std::to_string(d.column) + ": " + d.message);
	}
	return result;
}

// The automatic fix of the first error that has one, or the fix titled
// `p_title`, with its edits last first; nullopt without one.
static std::optional<std::vector<compiler::Fix::Edit>> chosen_fix(const compiler::CompileResult &p_result, const std::string &p_title) {
	for (const std::vector<compiler::Diagnostic> *diagnostics : { &p_result.errors, &p_result.warnings }) {
		for (const compiler::Diagnostic &diagnostic : *diagnostics) {
			for (const compiler::Fix &fix : diagnostic.fixes) {
				if (p_title.empty() ? fix.automatic() : fix.title == p_title) {
					std::vector<compiler::Fix::Edit> edits = fix.edits;
					std::sort(edits.begin(), edits.end(), [](const compiler::Fix::Edit &p_a, const compiler::Fix::Edit &p_b) { return p_a.change.begin > p_b.change.begin; });
					return edits;
				}
			}
		}
	}
	return std::nullopt;
}

static void apply(const compiler::CheckedEdit &p_edit, std::string &r_text) {
	CHECK(r_text.substr(p_edit.begin, p_edit.end - p_edit.begin) == p_edit.old_text);
	r_text.replace(p_edit.begin, p_edit.end - p_edit.begin, p_edit.new_text);
}

std::string fixed(const std::string &p_source, const std::string &p_title) {
	const std::optional<std::vector<compiler::Fix::Edit>> edits = chosen_fix(compile(p_source), p_title);
	if (!edits) {
		return "no such fix";
	}
	std::string text = p_source;
	for (const compiler::Fix::Edit &edit : *edits) {
		CHECK(edit.file.empty());
		apply(edit.change, text);
	}
	return text + messages(compile(text));
}

std::string fixed_all(const std::string &p_source, compiler::FixKind p_kind) {
	const compiler::CompileResult before = compile_in(p_source, FakeProject());
	const std::vector<compiler::CheckedEdit> edits = compiler::fix_all(p_source, before, p_kind, [](const std::string &p_text) { return compile_in(p_text, FakeProject()); });
	std::string text = p_source;
	for (auto edit = edits.rbegin(); edit != edits.rend(); ++edit) {
		apply(*edit, text);
	}
	std::set<std::string> had;
	for (const compiler::Diagnostic &error : before.errors) {
		had.insert(error.message);
	}
	for (const compiler::Diagnostic &error : compile_in(text, FakeProject()).errors) {
		CHECK_MESSAGE(had.count(error.message), "fixing all gives a new error: ", error.message, "\n", text);
	}
	return text;
}

std::string fixed_in(const std::string &p_source, FakeProject p_project, const std::string &p_title) {
	const std::string test = "res://test.pet";
	p_project.add_script(test, p_source);
	const std::optional<std::vector<compiler::Fix::Edit>> edits = chosen_fix(compile_in(p_source, p_project), p_title);
	if (!edits) {
		return "no such fix";
	}
	std::set<std::string> changed = { test };
	for (const compiler::Fix::Edit &edit : *edits) {
		changed.insert(edit.file.empty() ? test : edit.file);
		apply(edit.change, p_project.sources[edit.file.empty() ? test : edit.file]);
	}
	std::string text;
	for (const std::string &file : changed) {
		compiler::CompileOptions options;
		options.path = file;
		options.project = &p_project;
		text += file + ":\n" + p_project.sources[file] + messages(compiler::compile(p_project.sources[file], fake_engine(), options));
	}
	return text;
}

std::string joined(const std::vector<std::string> &p_lines) {
	std::string result;
	for (const std::string &line : p_lines) {
		result += line + "\n";
	}
	return result;
}

bool contains(const std::string &p_text, const std::string &p_part) {
	return p_text.find(p_part) != std::string::npos;
}

bool has_error(const std::string &p_source, const std::string &p_text) {
	for (const std::string &error : errors_of(p_source)) {
		if (contains(error, p_text)) {
			return true;
		}
	}
	return false;
}

std::string indented(const std::string &p_text) {
	std::string result;
	size_t start = 0;
	while (start <= p_text.size()) {
		const size_t end = p_text.find('\n', start);
		result += "\t" + p_text.substr(start, end == std::string::npos ? std::string::npos : end - start) + "\n";
		if (end == std::string::npos) {
			break;
		}
		start = end + 1;
	}
	return result;
}

std::string in_function(const std::string &p_body, const std::string &p_signature, const std::string &p_base) {
	return "extends " + p_base + "\n\n" + p_signature + "\n" + indented(p_body);
}

int function_index(const bytecode::Module &p_module, const std::string &p_name) {
	for (size_t i = 0; i < p_module.functions.size(); i++) {
		if (p_module.functions[i].name == p_name) {
			return int(i);
		}
	}
	return -1;
}

size_t find_instruction(const bytecode::Function &p_function, bytecode::Op p_op) {
	size_t pc = 0;
	while (pc < p_function.code.size()) {
		if (bytecode::Op(p_function.code[pc]) == p_op) {
			return pc;
		}
		pc += bytecode::instruction_length(p_function.code.data() + pc);
	}
	FAIL("no such instruction");
	return 0;
}

bytecode::ValueType storage(const bytecode::Module &p_module, uint32_t p_type) {
	return bytecode::storage_of(p_module.types, p_type);
}

uint32_t value_type_index(bytecode::Module &r_module, bytecode::ValueType p_type) {
	bytecode::TypeDesc type;
	type.value = p_type;
	for (uint32_t i = 0; i < r_module.types.size(); i++) {
		if (r_module.types[i] == type) {
			return i;
		}
	}
	r_module.types.push_back(type);
	return uint32_t(r_module.types.size() - 1);
}

std::string type_of(const std::string &p_expr, const std::string &p_setup) {
	const std::string body = (p_setup.empty() ? "" : p_setup + "\n") + "var probe: bool = " + p_expr;
	const std::vector<std::string> errors = errors_of(in_function(body, "func f() -> void:", "Node3D"));
	if (errors.empty()) {
		return "bool";
	}
	const std::string prefix = "Cannot assign a value of type ";
	for (const std::string &error : errors) {
		const size_t start = error.find(prefix);
		const size_t end = error.find(" as bool");
		if (start != std::string::npos && end != std::string::npos) {
			return error.substr(start + prefix.size(), end - start - prefix.size());
		}
	}
	return "error: " + errors[0];
}

} // namespace petrichor::tests
