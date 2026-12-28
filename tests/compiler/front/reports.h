#pragma once

#include "compiler/base/diagnostic.h"
#include "compiler/front/wire.gen.h"
#include "compiler/outline/decl_facts.h"

#include <cstdint>
#include <map>
#include <optional>
#include <string>
#include <vector>

namespace petrichor::compiler::front {

std::optional<base::Location> location_of(const wire::Place &p_place, const outline::DeclFacts &p_decls);

// The declarations and bodies of a file by how an artifact names them, as `Pose.put#func`
// (Front.DeclView.pieceText). Of two with one name, which is an error, the first.
std::map<std::string, wire::Piece> pieces_of(uint32_t p_file, const outline::DeclFacts &p_decls, const base::ProjectTables &p_tables);
// The lines that the artifact of a file needs (exec/lines.h), from the text that it was
// compiled from. A place that the text does not have is left out. Empty if the project
// lacks the file or the bytes are no artifact.
std::vector<uint8_t> lines_of(uint32_t p_file, const outline::DeclFacts &p_decls, const base::ProjectTables &p_tables, const std::vector<uint8_t> &p_artifact);

} // namespace petrichor::compiler::front
