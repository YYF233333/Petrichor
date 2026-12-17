#include "compiler/analysis.h"
#include "compiler/navigation.h"
#include "compiler/workspace.h"
#include "defects/harness.h"
#include "doctest.h"

namespace petrichor::tests::defects {

namespace {

std::string source_of(const FakeProject &p_project, const std::string &p_path) {
	const std::optional<std::string> source = p_project.script_source(p_path);
	CHECK_MESSAGE(source.has_value(), "no script at ", p_path);
	return source.value_or(std::string());
}

std::string as_line(const compiler::Diagnostic &p_diagnostic) {
	return std::to_string(p_diagnostic.line) + ":" + std::to_string(p_diagnostic.column) + ": " + p_diagnostic.message;
}

} // namespace

std::vector<std::string> reported(const compiler::CompileResult &p_result) {
	std::vector<std::string> lines;
	for (const compiler::Diagnostic &error : p_result.errors) {
		lines.push_back(as_line(error));
	}
	for (const compiler::Diagnostic &warning : p_result.warnings) {
		lines.push_back("warning " + as_line(warning));
	}
	return lines;
}

compiler::CompileResult compile_alone(const FakeProject &p_project, const std::string &p_path) {
	compiler::CompileOptions options;
	options.path = p_path;
	options.project = &p_project;
	return compiler::compile(source_of(p_project, p_path), fake_engine(), options);
}

struct Session::State {
	const FakeProject &project;
	compiler::Workspace workspace;
	compiler::Analysis analysis;

	explicit State(const FakeProject &p_project) :
			project(p_project), workspace(p_project), analysis(fake_engine(), workspace) {}
};

Session::Session(const FakeProject &p_project) :
		state_(std::make_unique<State>(p_project)) {}

Session::~Session() = default;

std::vector<std::shared_ptr<const compiler::CompileResult>> Session::pass(const std::vector<std::string> &p_paths) {
	const compiler::Analysis::Pass pass(state_->analysis);
	std::vector<std::shared_ptr<const compiler::CompileResult>> results;
	for (const std::string &path : p_paths) {
		results.push_back(state_->analysis.compile(path, source_of(state_->project, path)));
	}
	return results;
}

void Session::changed() {
	state_->workspace.disk_changed();
}

std::vector<std::string> completion_names(const FakeProject &p_project, const std::string &p_path, const std::string &p_text, size_t p_cursor) {
	std::string text = p_text;
	text.insert(p_cursor, compiler::CURSOR);
	compiler::Workspace workspace(p_project);
	compiler::Analysis analysis(fake_engine(), workspace);
	std::vector<std::string> names;
	for (const compiler::CompletionItem &item : compiler::complete(analysis, p_path, text).items) {
		names.push_back(item.name);
	}
	return names;
}

// Only a local has a type of its own in the old lookup (Lookup::type); for
// another name this gives nullopt, though hover shows its declaration.
std::optional<std::string> hover_type(const FakeProject &p_project, const std::string &p_path, const std::string &p_text, size_t p_offset) {
	compiler::Workspace workspace(p_project);
	compiler::Analysis analysis(fake_engine(), workspace);
	const std::optional<compiler::Lookup> found = compiler::lookup(analysis, [](const std::string &p_file) { return p_file; }, p_path, p_text, uint32_t(p_offset));
	if (!found || found->type.empty()) {
		return std::nullopt;
	}
	return found->type;
}

} // namespace petrichor::tests::defects
