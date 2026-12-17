#include "compiler/compiler.h"
#include "helpers.h"
#include "stack/workloads.h"

namespace petrichor::tests::stack {

std::vector<std::string> compile_workload(const Workload &p_workload) {
	FakeProject project;
	std::string source;
	for (const auto &[path, text] : p_workload.files) {
		// The project's global classes, which each source names on its first line.
		const std::string declared = "class_name ";
		const std::string name = text.rfind(declared, 0) == 0 ? text.substr(declared.size(), text.find('\n') - declared.size()) : std::string();
		project.add_script(path, text, name);
		if (path == p_workload.compile) {
			source = text;
		}
	}
	compiler::CompileOptions options;
	options.path = p_workload.compile;
	options.project = &project;
	options.mode = p_workload.mode == Workload::Mode::Declarations ? compiler::CheckMode::Declarations : compiler::CheckMode::Program;
	const compiler::CompileResult result = compiler::compile(source, fake_engine(), options);
	std::vector<std::string> errors;
	for (const compiler::Diagnostic &error : result.errors) {
		const std::string file = error.file.empty() || error.file == p_workload.compile ? std::string() : error.file + ": ";
		errors.push_back(file + std::to_string(error.line) + ":" + std::to_string(error.column) + ": " + error.message);
	}
	return errors;
}

} // namespace petrichor::tests::stack
