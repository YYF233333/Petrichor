#pragma once

// The project snapshot of the compiler's rewrite (rewrite plan B0): run in a
// headless editor with `--petrichor-snapshot=<dir>`, it writes to `<dir>`
// what the old compiler asks of the editor and what the new pipeline takes as
// its raw inputs (tests/compare/format.md), so that both run outside Godot on the
// project as this editor saw it. A tool of the rewrite's tests, not a feature:
// no guide names the flag, and it goes with the old compiler (B9).

#include <string>

namespace petrichor {

// Writes the snapshot of the open project. In order: `pet check` as
// build_project(false, true) runs it (check.json), the old compiler's facts
// (snapshot_facts.h), the raw inputs, the copied files, and the manifest
// last, so that a directory with a manifest is whole. Runs on the main thread
// after the first scan of the file system, outside any load, as
// PetEditorPlugin::run_headless() runs a command. `p_dir` must not exist or
// be empty. False, with `r_error`, when it could not be written; a project
// that does not compile is no error (its diagnostics are in check.json).
bool export_snapshot(const std::string &p_dir, std::string &r_error);

} // namespace petrichor
