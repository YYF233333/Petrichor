#pragma once

// What a function body check reads of the declaration half (pipeline memo
// §4), and the record of what it read.
//
// Every answer is a declaration's one committed result, or Waiting: that
// declaration is not resolved yet. A body check that meets Waiting gives up
// this attempt (check.h CheckOutcome) and is run again once the declaration
// is resolved; nothing it made in the attempt is kept. A declaration that
// waits for this body (an initializer whose type is inferred, spec §3.2.2)
// asks for it the same way, so a cycle between them is found by the
// declaration half's SCC search, not here.
//
// Every read, including one that found nothing, is recorded with the
// fingerprint of the answer (BodyDeps), so a later version reuses the body's
// result exactly when every answer it read is unchanged.

#include "compiler/base/decl_id.h"
#include "compiler/base/fingerprint.h"
#include "compiler/syntax/cst.h"
#include "compiler/types/type.h"

#include <cstdint>
#include <optional>
#include <string>
#include <variant>
#include <vector>

namespace petrichor::compiler::body {

struct Waiting {
	base::DeclId decl;
};

template <typename T>
using Read = std::variant<T, Waiting>;

// A class as typing needs it (spec §2.1.1 第 3 项).
struct ClassFacts {
	types::ClassRef cls;
	// The direct base: a script class, or the engine class it extends; none
	// for Object.
	std::optional<types::ClassRef> base;
	base::NameId native_base; // nativeBase(C)
	// Values of the class carry a holding: it derives RefCounted (ops.txt
	// `holds RefCounted`).
	bool holds = false;
	bool is_abstract = false;
	// The error type, when the first step does not check the class (one that
	// extends a script class): its error is reported at its `extends`, and
	// each entry of the class is a hole with that proof.
	std::optional<types::TypeId> refused;
};

// Whether the first step checks values of type `p_type`: int, bool, a
// class, and a task of one of these or of nothing, the types whose Core-E
// Lean's subset holds (lean/CoreK/Check.lean Program.subsetTy at f4be0d57).
// The error type too, whose error is reported. Not void, which only a
// result may be.
bool first_step_type(const types::TypeTable &p_types, types::TypeId p_type);

struct Param {
	base::NameId name;
	types::TypeId type;
	bool optional = false; // has a default value
};

struct Signature {
	std::vector<Param> params;
	bool rest = false; // a `...xs` tail
	std::optional<types::TypeId> result; // set for every function; void if it returns nothing
	bool is_async = false;
	bool is_static = false;
};

// One member as name lookup finds it (spec §2.3 第 3 项): the nearest of
// that name along the class's extends chain, script classes first, then the
// engine classes from nativeBase up.
struct Member {
	enum class Kind : uint8_t {
		Var, // a script member variable: `decl`, `type`
		Const, // `decl`, `type`
		Method, // a script function: `decl`, `signature`
		Signal, // a script signal: `decl`, `type`
		EngineMethod, // `signature`, `request`
		EngineProperty, // `type`, `request` of its getter
		EngineSignal, // `type`
	};
	Kind kind = Kind::Var;
	types::ClassRef owner;
	base::DeclId decl;
	std::optional<types::TypeId> type;
	Signature signature;
	bool is_static = false;
	// Var: read and written through its backing slot here (spec §2.2 第 4 项:
	// no accessor, or this body is the accessor's), so through its storage
	// family member[C.s].
	bool backing_slot = false;
	// EngineMethod: an engine virtual a script function may override.
	bool is_virtual = false;
	// EngineMethod: the engine's hash of its signature, which a product
	// records to link the call; whether binding_metadata.txt marks it
	// returns-non-null (`signature.result` is then not optional); and what
	// keeps the rule of ops::ENGINE_CALL from making its request row, empty
	// when nothing does.
	uint32_t hash = 0;
	bool non_null = false;
	std::string call_gap;
};

// A type written in source, resolved; or why it is not, for the code it is
// written in to report.
struct WrittenType {
	std::optional<types::TypeId> type;
	std::string error;
};

// A name in value position past the class chain (spec §2.3 第 3 项): a
// global class or an engine class, or a utility function of spec §3.5.3.
struct Global {
	enum class Kind : uint8_t {
		Class, // `cls`
		Utility, // `name`
	};
	Kind kind = Kind::Class;
	types::ClassRef cls;
	base::NameId name;
};

// The declaration half as a body check sees it.
class Declarations {
public:
	virtual ~Declarations() = default;

	virtual Read<ClassFacts> class_facts(const types::ClassRef &p_class) = 0;
	virtual Read<std::optional<Member>> member(const types::ClassRef &p_class, base::NameId p_name) = 0;
	virtual Read<std::optional<Global>> global(base::NameId p_name) = 0;

	// The two type relations (pipeline memo §4): pure functions of the type
	// table and the classes' bases, with no diagnostic. Value-keeping upcast
	// S ⊑ T (spec §2.6.2) and assignment conversion S ⇒ T (spec §3.1.1).
	virtual Read<bool> keeps_value(types::TypeId p_from, types::TypeId p_to) = 0;
	virtual Read<std::optional<types::TypeId>> converts(types::TypeId p_from, types::TypeId p_to) = 0;

	// The type node `p_type` of file `p_file` writes, as the class around it
	// names types (spec §2.3).
	virtual Read<WrittenType> written_type(base::FileId p_file, syntax::NodeIndex p_type) = 0;
};

// One answer a body read: what was asked, and the fingerprint of the
// answer, which a later version compares.
struct Dependency {
	enum class Kind : uint8_t {
		ClassFacts,
		Member,
		Global,
		Relation,
		WrittenType,
	};
	Kind kind = Kind::ClassFacts;
	types::ClassRef cls;
	base::NameId name;
	base::Fingerprint answer;
};

// What one body read, in the order of the questions' text (base::decl_text
// and the names' text), never in the order they were asked.
struct BodyDeps {
	std::vector<Dependency> reads;
	base::Fingerprint fingerprint;
};

// The Declarations a body check is given, recording every answer it reads.
class RecordingDeclarations final : public Declarations {
public:
	RecordingDeclarations(Declarations &p_inner, const types::TypeTable &p_types, const base::ProjectTables &p_tables) :
			inner_(&p_inner), types_(&p_types), tables_(&p_tables) {}

	Read<ClassFacts> class_facts(const types::ClassRef &p_class) override;
	Read<std::optional<Member>> member(const types::ClassRef &p_class, base::NameId p_name) override;
	Read<std::optional<Global>> global(base::NameId p_name) override;
	Read<bool> keeps_value(types::TypeId p_from, types::TypeId p_to) override;
	Read<std::optional<types::TypeId>> converts(types::TypeId p_from, types::TypeId p_to) override;
	Read<WrittenType> written_type(base::FileId p_file, syntax::NodeIndex p_type) override;

	BodyDeps take();

private:
	struct Asked {
		std::string question; // the question's text, which orders the reads
		Dependency read;
	};
	void record(Dependency::Kind p_kind, const types::ClassRef &p_class, base::NameId p_name, std::string p_question, const base::Fingerprint &p_answer);

	Declarations *inner_;
	const types::TypeTable *types_;
	const base::ProjectTables *tables_;
	std::vector<Asked> reads_;
};

} // namespace petrichor::compiler::body
