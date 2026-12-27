#pragma once

#include "compiler/snapshot/input.h"
#include "compiler/snapshot/snapshot.h"

#include <godot_cpp/classes/script.hpp>

#include <memory>

namespace petrichor {

std::shared_ptr<compiler::snapshot::ForeignMembers> unread_members(const compiler::snapshot::ForeignMembersRequest &p_request);

// The answer to a request for the members of a class in GDScript or C#, from the loaded
// script. Only on the main thread, and not while a script of this language loads
// (compiler/front/worker.h).
//
// The caller must know which source was compiled. Even matching source text can
// still have the previous method list (6b1d992 modules/gdscript/gdscript.cpp:444-456,811-825).
std::shared_ptr<const compiler::snapshot::ForeignMembers> read_foreign_members(const godot::Ref<godot::Script> &p_script, const compiler::snapshot::Snapshot &p_snapshot, const compiler::snapshot::ForeignMembersRequest &p_request, compiler::base::ProjectTables &r_tables);

} // namespace petrichor
