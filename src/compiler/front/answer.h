#pragma once

// How C++ answers what the Lean front end asks (admit/front.h). lean/Front/Decls.lean says
// what each question means, and Front.FactsOk (lean/Front/Ok.lean) what the answers have to
// meet together.
//
// In the check and the build of a project Lean works out the scripts, files and scenes
// itself, and C++ answers for the numbers of names and for the engine (BuildFacts). In the
// calls for one item or one file C++ answers every fact:
//
//     outline/decl_facts.h    decl members named counts headless
//     names/name_facts.h      global resource autoloads
//     engine/host_facts.h     hostClass hostNames hostMember hostEnum builtin operators
//     scene/scene_facts.h     nodes sharers saved
//     project_facts.h         text name path, from the tables of numbers

#include "compiler/front/wire.gen.h"
#include "compiler/snapshot/input.h"

#include <cstdint>
#include <optional>
#include <variant>

namespace petrichor::compiler::front {

// What an answer waits for: an item that is not worked out yet, or an input that
// only the engine has (snapshot/input.h).
using Missing = std::variant<wire::Item, snapshot::InputRequest>;

template <typename T>
using Answer = std::variant<T, Missing>;

// The items that have been worked out.
class Items {
public:
	virtual ~Items() = default;
	// The bytes of the answer (Front.Wire.result), or null.
	virtual const wire::Bytes *find(const wire::Item &p_item) const = 0;
};

// The facts of one state of the project. Nothing in it changes: an edit makes a new
// state, which shares what stayed the same. Any thread may ask.
class Facts {
public:
	virtual ~Facts() = default;

	// Appends the bytes of the answer, or says what it waits for. Only `nodes` and
	// `sharers` ask for items, and only for `base` (Front.mayAskFact).
	virtual std::optional<Missing> answer(const wire::Fact &p_fact, const Items &p_items, wire::Bytes &r_bytes) const = 0;

	// States are numbered from 1 on, each with a higher number than those before.
	virtual uint64_t revision() const = 0;
	// The first state from which on the answer is known to have been this one. A
	// number that is too high only costs time, one that is too low keeps results that
	// are wrong. A fact that rests on items has revision(). `text` and `name` have 1.
	virtual uint64_t since(const wire::Fact &p_fact) const = 0;
};

} // namespace petrichor::compiler::front
