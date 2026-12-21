#pragma once

// The declaration half as the first step of the vertical slice needs it
// (pipeline memo §4): written types, member tables, engine members, the
// facts of classes and the two type relations, answered at once from the
// files' outlines, the global name table (S3) and the snapshot's engine
// table. It never answers Waiting: every answer is computed when asked, which
// is the synchronous solve the step allows before the declaration half
// schedules waits and reruns.
//
// What it covers: classes of this language with `extends` (the file class),
// their member variables, constants, functions and signals with written
// types or literal initializers, and engine classes. What it does not yet is
// said by its errors.

#include "compiler/base/diagnostic.h"
#include "compiler/body/core_e.h"
#include "compiler/body/declarations.h"
#include "compiler/names/global_names.h"
#include "compiler/outline/outline.h"
#include "compiler/snapshot/engine_api.h"
#include "compiler/syntax/parser.h"
#include "compiler/types/type.h"

#include <memory>
#include <vector>

namespace petrichor::compiler::body {

class ProjectDeclarations final : public Declarations {
public:
	struct File {
		std::shared_ptr<const syntax::ParsedFile> parsed;
		std::shared_ptr<const outline::Outline> outline;
	};

	ProjectDeclarations(const snapshot::EngineApiTable &p_engine, std::shared_ptr<const names::GlobalNames> p_names, std::vector<File> p_files, types::TypeTable &p_types, base::ProjectTables &p_tables);

	Read<ClassFacts> class_facts(const types::ClassRef &p_class) override;
	Read<std::optional<Member>> member(const types::ClassRef &p_class, base::NameId p_name) override;
	Read<std::optional<Global>> global(base::NameId p_name) override;
	Read<bool> keeps_value(types::TypeId p_from, types::TypeId p_to) override;
	Read<std::optional<types::TypeId>> converts(types::TypeId p_from, types::TypeId p_to) override;
	Read<WrittenType> written_type(base::FileId p_file, syntax::NodeIndex p_type) override;

	const File *file(base::FileId p_file) const;
	const names::GlobalNames &names() const { return *names_; }
	// What is wrong with the declarations it read: their written types.
	const std::vector<base::Diagnostic> &diagnostics() const { return diagnostics_.diagnostics(); }

private:
	std::optional<Member> script_member(const File &p_file, uint32_t p_decl, base::NameId p_name);
	std::optional<Member> engine_member(const std::string &p_class, base::NameId p_name);
	types::TypeId engine_type(const snapshot::EngineType &p_type, bool p_result);
	// A member's written type, or for a missing one the type of a literal
	// initializer; reported here when neither is found.
	types::TypeId declared_type(const File &p_file, uint32_t p_decl);
	// A declaration's written type, or the error type with its error
	// reported. `p_checked`: a type the first step does not check is such an
	// error (first_step_type).
	types::TypeId resolve_or_report(const File &p_file, syntax::NodeIndex p_type, bool p_void_allowed, bool p_checked = true);
	std::optional<types::TypeId> known(const File &p_file, syntax::NodeIndex p_node) const;
	types::TypeId remember(const File &p_file, syntax::NodeIndex p_node, types::TypeId p_type);
	types::TypeId report(const File &p_file, syntax::NodeIndex p_node, const std::string &p_message);
	bool derives(types::ClassRef p_class, types::ClassRef p_base);
	std::optional<types::ClassRef> base_of(const types::ClassRef &p_class);

	const snapshot::EngineApiTable *engine_;
	std::shared_ptr<const names::GlobalNames> names_;
	std::vector<File> files_;
	types::TypeTable *types_;
	base::ProjectTables *tables_;
	base::DiagnosticSink diagnostics_;
	// The types of declarations resolved so far, by the node that writes or
	// infers them, so that each error is reported once.
	struct Known {
		base::FileId file;
		syntax::NodeIndex node;
		types::TypeId type;
	};
	std::vector<Known> known_;
};

// Names for Core-E text, each read as one identifier (lean/CoreK/Text.lean
// lex joins segments at dots):
//   - a class of this language is `script.<class_name>`, or `script.in.<path>`
//     for a file without one, the path's bytes other than ASCII letters and
//     digits written `_xx` in hexadecimal (`_` too); inner classes follow
//     after a dot; engine classes are their names;
//   - members and functions follow their class after a dot;
//   - the entries the compiler makes put a keyword before the name, which no
//     declaration can be named: `<class>.var.<member>` gives a member's
//     initial value, `<class>.class.new` creates an instance (spec §5.1.2),
//     `<class>.extends.<function>` is the host's bridge into an override.
// Identifiers keep their text (spec §1.3.1), non-ASCII ones too.
class ProjectSpelling final : public core_e::Spelling {
public:
	ProjectSpelling(const snapshot::EngineApiTable &p_engine, const names::GlobalNames &p_names, base::ProjectTables &p_tables) :
			engine_(p_engine), names_(p_names), tables_(p_tables) {}
	std::string class_name(const types::ClassRef &p_class) const override;
	std::string member_name(base::DeclId p_member) const override;
	std::string entry_name(const core_e::EntryRef &p_entry) const override;
	std::optional<types::ClassRef> base(const types::ClassRef &p_class) const override;
	std::optional<types::ClassRef> engine_class(std::string_view p_name) const override;

private:
	std::string script_class(base::DeclId p_class) const;
	const snapshot::EngineApiTable &engine_;
	const names::GlobalNames &names_;
	base::ProjectTables &tables_;
};

} // namespace petrichor::compiler::body
