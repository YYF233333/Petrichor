#pragma once

#include "compiler/snapshot/snapshot.h"

#include <cstdint>
#include <optional>
#include <string_view>
#include <vector>

namespace petrichor::compiler::names {

bool is_script(snapshot::FileKind p_kind);

// The file that a path in the file `p_within`, or in the project, leads to; none where it
// leads out of the project or where no table has heard of such a path. Whether it is there
// is for the snapshot to say.
std::optional<uint32_t> find_file(const base::ProjectTables &p_tables, const snapshot::Snapshot &p_snapshot, std::optional<uint32_t> p_within, std::string_view p_path);

// A name that the project has outside every class without a script of this language.
struct OutsideName {
	base::NameId name;
	bool autoload;
};
// The autoloads with a global name in the order of project.godot, then the classes of other
// languages by their paths: every file that declares the name, also where several do.
std::vector<OutsideName> outside_names(const snapshot::Snapshot &p_snapshot);

} // namespace petrichor::compiler::names
