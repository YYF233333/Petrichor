#pragma once

// Snapshots made without Godot, for the tests of the comparison tool: a
// FakeProject and fake_engine() written as the editor's exporter writes a
// project (tests/compare/format.md), through the same snapshot_facts.h. Test code
// only: the comparison tool's program leaves out the files named test_*
// (SConstruct), as this one uses tests/compiler/helpers.h.

#include "adapter/editor/snapshot_facts.h"
#include "compiler/engine_api.h"
#include "helpers.h"

#include <string>

namespace petrichor::compare::testing {

// The keys a FakeProject answers for: every path any of its fields names,
// its scenes' "file::id" paths, its sources, its foreign scripts and those
// it cannot load, its uids and autoloads.
snapshot_io::ProjectDomain domain_of(const tests::FakeProject &p_project);
// The classes of an EngineApi with what each declares itself, found by
// asking it: class_list(), then for each name of member_names() and
// enum_names() whether the parent has it too (a method, property or signal
// whose owner is the class; a constant or enum the parent's find_*() lacks).
snapshot_io::EngineDomain domain_of(const compiler::EngineApi &p_engine);

// A whole snapshot of `p_project` with fake_engine() in `p_dir` (made
// empty first, below the working directory's build/): manifest (pet_order
// is the sorted .pet paths of its sources), facts, each source copied, and a
// check with no diagnostics. No inputs/: tests of the new pipeline's inputs
// write their own.
bool write_fake_snapshot(const tests::FakeProject &p_project, const std::string &p_dir, std::string &r_error);

// A directory for one test's files: "build/compare-tests/<p_name>" below the
// working directory, which is the checkout's root when the tests run, made
// empty.
std::string scratch_dir(const std::string &p_name);

} // namespace petrichor::compare::testing
