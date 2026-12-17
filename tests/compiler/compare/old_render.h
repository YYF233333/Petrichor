#pragma once

// The old compiler's results as the records of tests/compare/format.md §6,
// which the old pipeline gives and its tests render the facade's results
// with, so that a test of the pipeline compares the steps it takes.

#include "compare/observations.h"
#include "compiler/compiler.h"
#include "compiler/project_api.h"

#include <string>
#include <vector>

namespace petrichor::compare {

// What pet check prints of a diagnostic of the compiler or the adapter
// (pet_editor_plugin.cpp:1943-1954): the start "line:column", "line" without
// a column, "-" without a line.
DiagnosticFields diagnostic_fields(const compiler::Diagnostic &p_diagnostic);

// The records of the script at `p_path` compiled from `p_source` but its
// diagnostics, which the build adds load errors to: its references, its
// node paths, and its module and verify() when it has no errors. A local
// declared in another file is placed in the text `p_project` gives of it.
void add_compiled_records(const std::string &p_path, const std::string &p_source, const compiler::CompileResult &p_result, const compiler::ProjectApi &p_project, std::vector<Record> &r_records);

// The references of the check of the scene or resource file at `p_path`,
// which are all in that file.
void add_scene_records(const std::string &p_path, const compiler::CompileResult &p_result, const compiler::ProjectApi &p_project, std::vector<Record> &r_records);

} // namespace petrichor::compare
