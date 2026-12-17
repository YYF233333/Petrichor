#pragma once

// One project snapshot directory (tests/compare/format.md), opened by the comparison
// tool and its tests. It includes no header of the old compiler, so that the
// new pipeline's side (snapshot_input.h) reads a snapshot without one; the
// facts are declared in snapshot_facts.h, which their readers include.

#include "adapter/editor/snapshot_format.h"
#include "adapter/editor/snapshot_json.h"

#include <map>
#include <memory>
#include <optional>
#include <string>

namespace petrichor::snapshot_io {
struct ProjectFacts;
struct EngineFacts;
} // namespace petrichor::snapshot_io

namespace petrichor::compare {

// Its manifest is read and checked when it opens; the rest is read on
// request and not kept, so callers hold what they decode. Safe to read from
// several threads.
class SnapshotDir {
public:
	// Null, with `r_error`, when `p_dir` has no manifest, one of another
	// snapshot_io::SNAPSHOT_FORMAT, or one that does not decode.
	static std::unique_ptr<SnapshotDir> open(const std::string &p_dir, std::string &r_error);

	const std::string &dir() const { return dir_; }
	const snapshot_io::Manifest &manifest() const { return manifest_; }
	// Null for a path the editor's file system did not list.
	const snapshot_io::SnapshotFile *file(const std::string &p_path) const;
	// The bytes the exporter copied; nullopt for a file it did not copy.
	std::optional<std::string> bytes(const std::string &p_path) const;

	bool godot_check(snapshot_io::GodotCheck &r_check, snapshot_io::JsonErrors &r_errors) const;
	bool project_facts(snapshot_io::ProjectFacts &r_facts, snapshot_io::JsonErrors &r_errors) const;
	bool engine_facts(snapshot_io::EngineFacts &r_facts, snapshot_io::JsonErrors &r_errors) const;
	// A JSON document of the snapshot by its path relative to the directory,
	// parsed: "inputs/engine.json", or a document of project_api/ that the
	// new pipeline's reader takes as plain JSON (tests/compare/format.md §5),
	// such as "project_api/resources.json". False, with `r_error`, when it is
	// missing or malformed.
	bool document(const std::string &p_relative, snapshot_io::JsonValue &r_value, std::string &r_error) const;

private:
	SnapshotDir() = default;

	std::string dir_;
	snapshot_io::Manifest manifest_;
	std::map<std::string, size_t> files_; // path to index in manifest_.files
};

} // namespace petrichor::compare
