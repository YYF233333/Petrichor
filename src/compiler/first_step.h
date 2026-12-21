#pragma once

// The scripts of a project to Core-E text, as the first step of the vertical
// slice checks them (compiler/body): each file class's member initializers,
// function bodies, creation and host bridges, printed as one Core-E program
// per file, which Lean lowers and admits.

#include "compiler/snapshot/engine_api.h"

#include <memory>
#include <string>
#include <vector>

namespace petrichor::compiler {

struct ScriptSource {
	std::string path; // res://...
	std::string text;
};

// A file's Core-E, or, when anything is wrong in the file, its errors as
// "path:line:column: message".
struct ScriptCoreE {
	std::string path;
	std::string core_e;
	std::vector<std::string> errors;
};

// In the order of `p_scripts`, every name resolved across all of them.
std::vector<ScriptCoreE> core_e_of(std::shared_ptr<const snapshot::EngineApiTable> p_engine, const std::vector<ScriptSource> &p_scripts);

} // namespace petrichor::compiler
