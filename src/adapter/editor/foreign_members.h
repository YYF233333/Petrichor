#pragma once

#include "compiler/snapshot/input.h"
#include "compiler/snapshot/snapshot.h"

#include <godot_cpp/classes/script.hpp>

#include <memory>

namespace petrichor {

// The answer to a request for the members of a class in GDScript or C#, from the loaded
// script. Only on the main thread, and not while a script of this language loads
// (compiler/front/worker.h).
//
// Null if the script is loaded in another version than the text in `p_snapshot`, the one that
// the request comes from: the editor loads it again at some later time, but not as long as its
// text in there is not saved. A null `p_script`, or one that has never compiled, gives members
// that are not complete, so whether it has a name is not known.
std::shared_ptr<const compiler::snapshot::ForeignMembers> read_foreign_members(const godot::Ref<godot::Script> &p_script, const compiler::snapshot::Snapshot &p_snapshot, const compiler::snapshot::ForeignMembersRequest &p_request, compiler::base::ProjectTables &r_tables);

} // namespace petrichor
