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
// functions, enums and constants of the extension API (builtin_api.h).

#include "compiler/base/interner.h"
#include "compiler/front/wire.gen.h"
#include "compiler/snapshot/engine_api.h"

#include <cstdint>
#include <memory>
#include <optional>
#include <utility>
#include <vector>

namespace petrichor::compiler::engine {

// The value type that the engine calls so, such as `int` or `PackedInt32Array`.
std::optional<front::wire::Builtin> value_type(std::string_view p_name);
uint32_t variant_kind(front::wire::Builtin p_type);

class HostFacts {
public:
	HostFacts(base::NameTable &p_names, std::shared_ptr<const snapshot::EngineApiTable> p_engine);
	~HostFacts();

	const base::Fingerprint &fingerprint() const { return engine_->fingerprint(); }

	std::optional<front::wire::HostClass> host_class(const front::wire::ClassRef &p_class) const;
	// Each name once, in the order of the texts.
	std::vector<front::wire::NameId> names(const front::wire::ClassRef &p_class) const;
	using Member = std::pair<std::optional<front::wire::ClassRef>, front::wire::HostMember>;
	std::optional<Member> member(const front::wire::HostRef &p_host, front::wire::NameId p_name) const;
	std::optional<front::wire::HostEnum> host_enum(std::optional<front::wire::NameId> p_owner, front::wire::NameId p_name) const;
	front::wire::HostBuiltin builtin(front::wire::Builtin p_type) const;
	std::vector<std::pair<std::optional<front::wire::View>, front::wire::View>> operators(bool p_unary, uint8_t p_operator, front::wire::Builtin p_left) const;

	// The engine's meaning of a name outside every class.
	std::optional<front::wire::Global> global(front::wire::NameId p_name) const;
	void questions(std::vector<front::wire::Question> &r_questions) const;

private:
	struct Data;
	base::NameTable &names_;
	std::shared_ptr<const snapshot::EngineApiTable> engine_;
	std::unique_ptr<const Data> data_;
};

} // namespace petrichor::compiler::engine
