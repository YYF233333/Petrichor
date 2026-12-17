#include "compare/inputs_report.h"

#include "compare/snapshot_input.h"
#include "compiler/base/decl_id.h"
#include "compiler/scene/scene_model.h"
#include "compiler/snapshot/snapshot.h"

#include <iterator>
#include <utility>

namespace petrichor::compare {

namespace {

using compiler::snapshot::FileEntry;
using compiler::snapshot::FileKind;
using compiler::snapshot::FileState;

constexpr std::pair<FileKind, const char *> KINDS[] = {
	{ FileKind::Script, "Script" },
	{ FileKind::GDScript, "GDScript" },
	{ FileKind::CSharp, "CSharp" },
	{ FileKind::OtherScript, "OtherScript" },
	{ FileKind::TextScene, "TextScene" },
	{ FileKind::TextResource, "TextResource" },
	{ FileKind::BinaryScene, "BinaryScene" },
	{ FileKind::BinaryResource, "BinaryResource" },
	{ FileKind::Other, "Other" },
};

} // namespace

InputsReport report_inputs(const SnapshotDir &p_snapshot) {
	InputsReport report;
	for (const auto &[kind, name] : KINDS) {
		report.kinds.emplace_back(name, 0);
	}
	compiler::base::ProjectTables tables;
	snapshot_io::JsonErrors errors;
	const SnapshotInput input = load_snapshot_input(p_snapshot, tables, errors);
	report.errors = std::move(errors.messages);
	if (!input.snapshot) {
		return report;
	}
	const compiler::snapshot::Snapshot &snapshot = *input.snapshot;
	for (const compiler::base::FileId path : snapshot.files()) {
		const FileEntry *entry = snapshot.file(path);
		report.files++;
		for (size_t i = 0; i < std::size(KINDS); i++) {
			if (KINDS[i].first == entry->kind) {
				report.kinds[i].second++;
			}
		}
		if (entry->state == FileState::Unreadable) {
			report.unreadable++;
		}
		compiler::scene::SceneKey key;
		key.path = path;
		if (snapshot.scene_model(key)) {
			report.scene_models++;
		}
	}
	report.engine_classes = snapshot.engine().classes().size();
	return report;
}

} // namespace petrichor::compare
