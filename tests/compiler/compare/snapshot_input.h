#pragma once

// The new pipeline's inputs from a project snapshot (tests/compare/format.md §5),
// in B1's types: a Snapshot of the disk view, and an InputStore holding what
// the snapshot's requests would fetch from the engine (other languages'
// members). B3 and B4c run the new pipeline on these outside Godot; B2 and
// B6b compare their own readers with them.
//
// Reads the snapshot's raw inputs, its copied files and, as plain JSON
// through SnapshotDir::document(), the few documents of project_api/ that
// hold the same facts (format.md §5); never the old compiler's types, so this
// file includes no header of the old compiler.

#include "compare/snapshot_dir.h"
#include "compiler/base/decl_id.h"
#include "compiler/snapshot/input.h"
#include "compiler/snapshot/snapshot.h"

#include <memory>
#include <string>

namespace petrichor::compare {

struct SnapshotInput {
	std::shared_ptr<const compiler::snapshot::Snapshot> snapshot;
	// Held by pointer: InputStore has a mutex and does not move.
	std::shared_ptr<compiler::snapshot::InputStore> store;
};

// Builds the disk view (Snapshot::View::Disk, revision 1) with every file of
// the manifest:
// - scripts, text scenes and text resources with their copied bytes as text
//   (base::SourceText::make(); one longer than base::MAX_SOURCE_BYTES is
//   Unreadable); every other file with `content` from its sha256 and
//   import_sha256 strings;
// - its ResourceInfo, global classes, the script class of each script of
//   another language, settings, uids and engine classes;
// - the engine-read scene models, carried by the snapshot (Origin::Engine).
// The store gets the members of each script of another language the engine
// compiled, keyed by the fingerprint of the script's text.
//
// `r_tables` interns the paths and names, and must outlive the result.
// Errors are appended to `r_errors`; when any input does not decode, the
// result's snapshot and store are null.
SnapshotInput load_snapshot_input(const SnapshotDir &p_dir, compiler::base::ProjectTables &r_tables, snapshot_io::JsonErrors &r_errors);

} // namespace petrichor::compare
