#pragma once

// Reports as users see them, from what calls say beside their answers
// (lean/Front/OutWire.lean), and the lines of a program for the errors that it reports
// while it runs.
//
// A call names a place by a node of a piece (Out.Place), so that its result stays right
// when other code in the file moves. Here a place becomes a range in the text that is
// shown now.

#include "compiler/base/diagnostic.h"
#include "compiler/front/store.h"
#include "compiler/front/wire.gen.h"
#include "compiler/outline/decl_facts.h"
#include "compiler/scene/scene_facts.h"

#include <cstdint>
#include <map>
#include <optional>
#include <string>
#include <vector>

namespace petrichor::compiler::front {

class Places {
public:
	Places(const base::ProjectTables &p_tables, const outline::DeclFacts &p_decls, const scene::SceneFacts *p_scenes);

	// None for a node that is not there, which happens when the result is of another
	// state of the project than the trees.
	std::optional<base::Location> range(const wire::Stand &p_stand) const;
	const base::ProjectTables &tables() const { return *tables_; }

private:
	const base::ProjectTables *tables_;
	const outline::DeclFacts *decls_;
	const scene::SceneFacts *scenes_;
};

// The reports of a file: those of the parser, of its items, of its declarations and
// bodies, and of the cycles that it is part of. Only from results that are known to be
// right in the state of the store, which has to be that of the places.
//
// - Two with the same code at the same place are one: an item and a file can find the
//   same error, and the types in its text can differ. The one of the file counts. Two
//   `internal` are one only with the same text.
// - A warning or a hint is left out if its code is named by the `@warning_ignore`
//   of the declaration or statement that it stands on, or by an
//   `@warning_ignore_start` before it that no `@warning_ignore_restore` has ended
//   (docs/spec 02 §2.5). An error never is.
// - Three reports are made here, because only this goes through all directives of a file
//   in their order, those inside bodies too. Each stands at the name of one warning, so a
//   directive can be right for one name and wrong for the next:
//   - the hint `unused_ignore` for a name that leaves nothing out, unless something in its
//     reach has an error, or the file has something that was not checked;
//   - the error `annotation` for a name in `@warning_ignore_start` that is off already;
//   - the error `annotation` for a name in `@warning_ignore_restore` that is not off.
//   A start without a restore lasts to the end of the file.
// - In the order of base::sort_for_output.
std::vector<base::Diagnostic> reports_of(uint32_t p_file, const Store &p_store, const Places &p_places, const outline::DeclFacts &p_decls);
// Those of a scene or resource file. What an animation in a file of its own names wrong for
// a scene stands in that file, so two scenes can have the same report. Without a file those
// of the autoloads, which have no location: each begins with the name of the autoload.
std::vector<base::Diagnostic> reports_of_saved(std::optional<uint32_t> p_file, const Store &p_store, const Places &p_places);

// The declarations and bodies of a file by how an artifact names them, as `Pose.put#func`
// (Front.DeclView.pieceText). Of two with one name, which is an error, the first.
std::map<std::string, wire::Piece> pieces_of(uint32_t p_file, const outline::DeclFacts &p_decls, const base::ProjectTables &p_tables);
// The lines that the artifact of a file needs (exec/lines.h), from the text that it was
// compiled from. A place that the text does not have is left out. Empty if the project
// lacks the file or the bytes are no artifact.
std::vector<uint8_t> lines_of(uint32_t p_file, const outline::DeclFacts &p_decls, const base::ProjectTables &p_tables, const std::vector<uint8_t> &p_artifact);

} // namespace petrichor::compiler::front
