#pragma once

// The facts about what the host declares: `hostClass`, `hostNames`, `hostMember`,
// `hostEnum`, `builtin` and `operators`, and the engine's names outside every class
// (lean/Front/Decls.lean).
//
// Every type is as the language sees it (docs/spec 06 §6.2): `T?` for an object that
// may be null, unless binding_metadata.txt says that it is never, `Variant` for what is
// untyped, `int` for a bitfield, and the enum itself for a property that the engine
// declares as an `int` and whose getter returns the enum. These rules stand here and
// nowhere else.
//
// The sources: the classes in ClassDB (snapshot::EngineApiTable), the value types,
// functions, enums and constants of the extension API (builtin_api.h), and for a script
// of another language the snapshot, and what its reflection shows (snapshot::ForeignMembers).

#include "compiler/base/decl_id.h"
#include "compiler/engine/foreign_scripts.h"
#include "compiler/front/answer.h"
#include "compiler/snapshot/engine_api.h"
#include "compiler/snapshot/input.h"
#include "compiler/snapshot/snapshot.h"

#include <cstdint>
#include <memory>
#include <optional>
#include <utility>
#include <vector>

namespace petrichor::compiler::engine {

// The value type that the engine calls so, such as `int` or `PackedInt32Array`.
std::optional<front::wire::Builtin> value_type(std::string_view p_name);

// The scripts of other languages, which come from the snapshot by their path. Only
// their members have to be fetched, by an engine thread.
class HostFacts {
public:
	// `p_before` is the state before this one, or null.
	HostFacts(base::ProjectTables &p_tables, std::shared_ptr<const snapshot::Snapshot> p_snapshot, const snapshot::InputStore &p_inputs, ForeignScripts::Named p_named, const HostFacts *p_before, uint64_t p_revision);
	~HostFacts();

	// None for a script of this language and for what is not there.
	std::optional<front::wire::HostClass> host_class(const front::wire::ClassRef &p_class) const;
	// Each name once, in the order of the texts.
	front::Answer<std::vector<front::wire::NameId>> names(const front::wire::ClassRef &p_class) const;
	// The nearest, and the class that declares it. It has everything that the engine
	// finds by its name, also what a source cannot use. `HostMember::Unknown` if a script of
	// another language may have it.
	using Member = std::pair<std::optional<front::wire::ClassRef>, front::wire::HostMember>;
	front::Answer<std::optional<Member>> member(const front::wire::HostRef &p_host, front::wire::NameId p_name) const;
	std::optional<front::wire::HostEnum> host_enum(std::optional<front::wire::NameId> p_owner, front::wire::NameId p_name) const;
	front::wire::HostBuiltin builtin(front::wire::Builtin p_type) const;
	std::vector<std::pair<std::optional<front::wire::View>, front::wire::View>> operators(bool p_unary, uint8_t p_operator, front::wire::Builtin p_left) const;

	// The engine's meaning of a name outside every class.
	std::optional<front::wire::Global> global(front::wire::NameId p_name) const;
	// Every question to which the answer is not that there is nothing, for the
	// transcripts (tests/compiler/front/transcript.h). Of a member only that of the class
	// that declares it, and none that is unknown.
	void questions(std::vector<front::wire::Fact> &r_questions) const;

	// The engine's table changes only when an extension comes or goes.
	uint64_t since_engine() const;
	// Of the class itself, and of its members, which for a script of another language can
	// change with any other such script.
	uint64_t since(const front::wire::ClassRef &p_class) const;
	uint64_t since_members(const front::wire::ClassRef &p_class) const;
	// That of the members in a ForeignMembersRequest.
	const base::Fingerprint &foreign_version() const;

private:
	struct Data;
	std::shared_ptr<const Data> data_;
};

} // namespace petrichor::compiler::engine
