#include "compiler/first_step.h"

#include "compiler/base/decl_id.h"
#include "compiler/base/diagnostic.h"
#include "compiler/base/source.h"
#include "compiler/body/check.h"
#include "compiler/body/project.h"
#include "compiler/names/global_names.h"
#include "compiler/outline/outline.h"
#include "compiler/snapshot/snapshot.h"
#include "compiler/syntax/parser.h"
#include "compiler/types/type.h"

#include <algorithm>
#include <iterator>
#include <utility>
#include <variant>

namespace petrichor::compiler {

using Made = std::variant<body::core_e::Entry, body::core_e::RecoveredEntry>;

std::vector<ScriptCoreE> core_e_of(std::shared_ptr<const snapshot::EngineApiTable> p_engine, const std::vector<ScriptSource> &p_scripts) {
	base::ProjectTables tables;
	snapshot::SnapshotBuilder builder(tables.paths, 1, snapshot::Snapshot::View::Disk, p_engine);
	std::vector<std::shared_ptr<const syntax::ParsedFile>> parsed;
	std::vector<std::shared_ptr<const outline::Outline>> outlines;
	std::vector<std::shared_ptr<const names::FileClasses>> classes;
	std::vector<body::ProjectDeclarations::File> files;
	for (const ScriptSource &script : p_scripts) {
		parsed.push_back(syntax::parse(tables.paths.intern(script.path), base::SourceText::make(script.text)));
		outlines.push_back(outline::build_outline(*parsed.back(), tables));
		snapshot::FileEntry entry;
		entry.path = parsed.back()->file;
		entry.kind = snapshot::FileKind::Script;
		entry.text = parsed.back()->tokens.source_pointer();
		builder.set_file(entry);
		classes.push_back(names::file_classes(*parsed.back(), *outlines.back(), tables));
		files.push_back({ parsed.back(), outlines.back() });
	}
	const std::shared_ptr<const snapshot::Snapshot> shot = builder.build();
	const std::shared_ptr<const names::GlobalNames> global = names::GlobalNames::build(*shot, classes, tables);
	types::TypeTable types(tables);
	body::ProjectDeclarations declarations(*p_engine, global, files, types, tables);
	const body::ProjectSpelling spelling(*p_engine, *global, tables);

	std::vector<ScriptCoreE> out(p_scripts.size());
	const auto report = [&](base::FileId p_file, uint32_t p_offset, const std::string &p_message) {
		for (size_t i = 0; i < parsed.size(); i++) {
			if (parsed[i]->file == p_file) {
				const base::SourcePosition at = parsed[i]->lines.position(parsed[i]->text().text(), p_offset);
				out[i].errors.push_back(p_scripts[i].path + ":" + std::to_string(at.line) + ":" + std::to_string(at.column) + ": " + p_message);
			}
		}
	};
	// Each file's entries as the tests list them: member initializers and the
	// creation, functions, host bridges.
	std::vector<std::vector<Made>> made(p_scripts.size());
	for (size_t f = 0; f < p_scripts.size(); f++) {
		const syntax::ParsedFile &file = *parsed[f];
		const outline::Outline &shape = *outlines[f];
		out[f].path = p_scripts[f].path;
		for (const base::Diagnostic &diagnostic : file.diagnostics) {
			if (diagnostic.severity == base::Severity::Error) {
				report(file.file, diagnostic.location.span.begin, diagnostic.message);
			}
		}
		std::vector<Made> initializers, functions;
		for (uint32_t decl : shape.children(0)) {
			const outline::Decl &d = shape.decls[decl];
			for (uint32_t i = 0; i < d.body_count; i++) {
				const uint32_t index = d.first_body + i;
				const base::BodyRole role = shape.bodies[index].id.role;
				const bool initializer = d.kind == base::DeclKind::Var && !(d.flags & outline::STATIC) && role == base::BodyRole::Initializer;
				if (!initializer && !(d.kind == base::DeclKind::Func && role == base::BodyRole::FuncBody)) {
					continue;
				}
				body::BodyInput input;
				input.file = &file;
				input.outline = &shape;
				input.body = index;
				// The first step's declarations answer every question at once
				// (body/project.h): a check never waits.
				body::CheckedBody checked = std::get<body::CheckedBody>(body::check_body(input, declarations, types, tables));
				const std::vector<base::BodyId> &bodies = std::visit([](const auto &p_code) -> const std::vector<base::BodyId> & { return p_code.head().bodies; }, checked.code);
				for (const body::BodyDiagnostic &diagnostic : checked.diagnostics) {
					if (diagnostic.severity != base::Severity::Error) {
						continue;
					}
					// Its tokens count those of its body that are not trivia.
					const outline::BodyRef &from = *std::find_if(shape.bodies.begin(), shape.bodies.end(), [&](const outline::BodyRef &p_body) { return p_body.id == bodies[diagnostic.body]; });
					syntax::TokenIndex at = file.tree.begin_token(from.root);
					for (uint32_t seen = 0; at + 1 < file.tokens.size(); at++) {
						if (!syntax::is_trivia(file.tokens.kind(at)) && seen++ == diagnostic.first_token) {
							break;
						}
					}
					report(file.file, file.tokens.offset(at), diagnostic.message);
				}
				(initializer ? initializers : functions).push_back(std::move(checked.code));
			}
		}
		body::ClassEntries class_made = std::get<body::ClassEntries>(body::class_entries(file, shape, 0, declarations, types, tables));
		for (const base::Diagnostic &diagnostic : class_made.diagnostics) {
			report(diagnostic.location.file, diagnostic.location.span.begin, diagnostic.message);
		}
		std::vector<Made> &entries = made[f];
		entries = std::move(initializers);
		if (!class_made.entries.empty()) {
			entries.push_back(std::move(class_made.entries[0]));
		}
		std::move(functions.begin(), functions.end(), std::back_inserter(entries));
		for (size_t i = 1; i < class_made.entries.size(); i++) {
			entries.push_back(std::move(class_made.entries[i]));
		}
	}
	for (const base::Diagnostic &diagnostic : declarations.diagnostics()) {
		report(diagnostic.location.file, diagnostic.location.span.begin, diagnostic.message);
	}
	// An entry with holes comes with the errors that made them
	// (base::ErrorReported), so a file without errors has none.
	for (size_t f = 0; f < p_scripts.size(); f++) {
		if (!out[f].errors.empty()) {
			continue;
		}
		std::vector<body::core_e::Entry> entries;
		for (Made &entry : made[f]) {
			entries.push_back(std::get<body::core_e::Entry>(std::move(entry)));
		}
		out[f].core_e = body::core_e::print(body::core_e::Program(std::move(entries)), types, tables, spelling);
	}
	return out;
}

} // namespace petrichor::compiler
