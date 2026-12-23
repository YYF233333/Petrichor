#pragma once

// The members of a GDScript class for tests, which have no engine to compile it.

#include "compiler/snapshot/foreign.h"

#include <functional>
#include <string>

namespace petrichor::tests {

// Of what class a name is, if of one.
enum class NameKind {
	None,
	Engine,
	Script,
};
using NameKinds = std::function<NameKind(const std::string &)>;

// What the engine's reflection shows of a script with this text: `ForeignMembers` but for
// the files, and with its base left to the snapshot. It reads the declarations at the
// beginning of a line. Where it cannot tell what the engine would, as for `var x := f()`, it
// leaves the member out and the lists are not complete. engine_scripts.py compares them with
// the engine's own.
compiler::snapshot::ForeignMembers read_gdscript(const std::string &p_text, const NameKinds &p_kinds);

// One line for each member, sorted, as engine_scripts.gd writes them.
std::string shown(const compiler::snapshot::ForeignMembers &p_members);

} // namespace petrichor::tests
