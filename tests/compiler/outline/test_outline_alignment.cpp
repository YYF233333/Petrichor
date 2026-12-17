// The one test of the outline that includes the old compiler (chunks.md,
// OUTLINE): it compares with the old parser's ClassDecl, and is deleted with
// it (B9). Not compiler/navigation.h, whose function `outline` would clash
// with the namespace of that name here.
#include "base/support.h"
#include "bytecode/module.h"
#include "compiler/ast.h"
#include "compiler/outline/outline.h"
#include "compiler/parser.h"
#include "compiler/syntax/lexer.h"
#include "doctest.h"

#include <algorithm>
#include <iterator>
#include <random>
#include <string>
#include <vector>

namespace petrichor::tests {

namespace {

namespace old = compiler;
namespace outline = compiler::outline;
using base::DeclKind;

std::string step(const std::string &p_name, const char *p_kind) {
	return p_name + ":" + p_kind;
}

// What the old ClassDecl declares, one line each: a declaration by the names
// and kinds on its path, an inline setter or getter as `path/set`, and each
// class's class_name and extends as written. The old parser's renamings are
// undone: struct methods are named after their struct, inline accessors are
// functions @set_x and @get_x, and a stray block is a function with an
// Indent for its name (parser.cpp:1019-1025, 1817-1823, 1722).
void old_lines(const old::ClassDecl &p_class, const std::string &p_prefix, std::vector<std::string> &r_lines) {
	const std::vector<old::Token> &tokens = p_class.source->tokens;
	if (!p_class.class_name.empty()) {
		r_lines.push_back(p_prefix + "class_name " + p_class.class_name);
	}
	if (p_class.extends_token != old::NO_TOKEN) {
		r_lines.push_back(p_prefix + "extends " + (p_class.extends_path ? "\"" + p_class.extends + "\"" : p_class.extends));
	}
	for (const old::ConstDecl &decl : p_class.constants) {
		r_lines.push_back(p_prefix + step(decl.name, "Const"));
	}
	for (const std::vector<old::VarDecl> *vars : { &p_class.members, &p_class.static_vars }) {
		for (const old::VarDecl &decl : *vars) {
			r_lines.push_back(p_prefix + step(decl.name, "Var"));
		}
	}
	for (const old::FuncDecl &decl : p_class.functions) {
		if (decl.name_token < tokens.size() && tokens[decl.name_token].kind == old::TokenKind::Indent) {
			continue;
		}
		if (decl.name.rfind("@set_", 0) == 0 || decl.name.rfind("@get_", 0) == 0) {
			r_lines.push_back(p_prefix + step(decl.name.substr(5), "Var") + "/" + decl.name.substr(1, 3));
			continue;
		}
		r_lines.push_back(p_prefix + step(decl.name, "Func"));
	}
	for (const old::SignalDecl &decl : p_class.signals) {
		r_lines.push_back(p_prefix + step(decl.name, "Signal"));
	}
	for (const old::EnumDecl &decl : p_class.enums) {
		const std::string owner = decl.name.empty() ? p_prefix : p_prefix + step(decl.name, "Enum") + "/";
		if (!decl.name.empty()) {
			r_lines.push_back(p_prefix + step(decl.name, "Enum"));
		}
		for (const old::EnumValueDecl &value : decl.values) {
			r_lines.push_back(owner + step(value.name, "EnumValue"));
			for (const old::VarDecl &field : value.fields) {
				r_lines.push_back(owner + step(value.name, "EnumValue") + "/" + step(field.name, "Field"));
			}
		}
	}
	for (const old::StructDecl &decl : p_class.structs) {
		const std::string owner = p_prefix + step(decl.name, "Struct");
		r_lines.push_back(owner);
		for (const old::VarDecl &field : decl.fields) {
			r_lines.push_back(owner + "/" + step(field.name, "Field"));
		}
		for (const old::FuncDecl &method : decl.methods) {
			r_lines.push_back(owner + "/" + step(method.name.substr(std::min(method.name.size(), decl.name.size() + 1)), "Func"));
		}
	}
	for (const old::InterfaceDecl &decl : p_class.interfaces) {
		const std::string owner = p_prefix + step(decl.name, "Interface");
		r_lines.push_back(owner);
		for (const old::FuncDecl &method : decl.methods) {
			r_lines.push_back(owner + "/" + step(method.name, "Func"));
		}
		for (const old::InterfaceProperty &property : decl.properties) {
			r_lines.push_back(owner + "/" + step(property.name, "Var"));
		}
		for (const old::SignalDecl &signal : decl.signals) {
			r_lines.push_back(owner + "/" + step(signal.name, "Signal"));
		}
	}
	for (const std::unique_ptr<old::ClassDecl> &inner : p_class.classes) {
		r_lines.push_back(p_prefix + step(inner->name, "InnerClass"));
		old_lines(*inner, p_prefix + step(inner->name, "InnerClass") + "/", r_lines);
	}
}

const char *kind_name(DeclKind p_kind) {
	switch (p_kind) {
		case DeclKind::FileClass:
			return "FileClass";
		case DeclKind::InnerClass:
			return "InnerClass";
		case DeclKind::Var:
			return "Var";
		case DeclKind::Const:
			return "Const";
		case DeclKind::Func:
			return "Func";
		case DeclKind::Signal:
			return "Signal";
		case DeclKind::Enum:
			return "Enum";
		case DeclKind::EnumValue:
			return "EnumValue";
		case DeclKind::Struct:
			return "Struct";
		case DeclKind::Interface:
			return "Interface";
		case DeclKind::Field:
			return "Field";
	}
	return "?";
}

// The same lines of an outline.
std::vector<std::string> new_lines(const base::ProjectTables &p_tables, const outline::Outline &p_outline) {
	const auto name = [&](base::NameId p_name) { return p_name.is_valid() ? std::string(p_tables.names.text(p_name)) : std::string(); };
	std::vector<std::string> paths(p_outline.decls.size());
	std::vector<std::string> lines;
	for (uint32_t index = 1; index < p_outline.decls.size(); index++) {
		const outline::Decl &decl = p_outline.decls[index];
		const std::string prefix = decl.parent == 0 ? std::string() : paths[decl.parent] + "/";
		paths[index] = prefix + step(name(decl.name), kind_name(decl.kind));
		lines.push_back(paths[index]);
		for (uint32_t body = 0; body < decl.body_count; body++) {
			const base::BodyRole role = p_outline.bodies[decl.first_body + body].id.role;
			if (role == base::BodyRole::Setter || role == base::BodyRole::Getter) {
				lines.push_back(paths[index] + (role == base::BodyRole::Setter ? "/set" : "/get"));
			}
		}
	}
	for (const outline::ClassHeader &header : p_outline.classes) {
		const std::string prefix = header.decl == 0 ? std::string() : paths[header.decl] + "/";
		if (header.class_name.is_valid()) {
			lines.push_back(prefix + "class_name " + name(header.class_name));
		}
		if (header.base.node == syntax::NO_NODE) {
			continue;
		}
		std::string written;
		for (const base::NameId part : header.base.names) {
			written += (written.empty() ? "" : ".") + name(part);
		}
		lines.push_back(prefix + "extends " + (header.base.kind == outline::BaseSyntax::Kind::Path ? "\"" + header.base.path + "\"" : written));
	}
	return lines;
}

// The lines only one side has, each after "- " for the old parser or "+ "
// for the outline; none when the two agree.
std::vector<std::string> differences(std::vector<std::string> p_old, std::vector<std::string> p_new) {
	std::sort(p_old.begin(), p_old.end());
	std::sort(p_new.begin(), p_new.end());
	std::vector<std::string> only_old;
	std::vector<std::string> only_new;
	std::set_difference(p_old.begin(), p_old.end(), p_new.begin(), p_new.end(), std::back_inserter(only_old));
	std::set_difference(p_new.begin(), p_new.end(), p_old.begin(), p_old.end(), std::back_inserter(only_new));
	std::vector<std::string> lines;
	for (const std::string &line : only_old) {
		lines.push_back("- " + line);
	}
	for (const std::string &line : only_new) {
		lines.push_back("+ " + line);
	}
	return lines;
}

#define PETRICHOR_MUTANT_NONE(m_name, m_text)
#define PETRICHOR_MUTANT_SPELLING(m_name, m_text) m_text,

// TREE's mutation, a copy of tests/compiler/syntax/conventions.cpp:482-543
// (itself the old helpers.cpp:35-83), which conventions.h does not export:
// one slip of typing, a token deleted, repeated, swapped with the next or
// replaced by another of its kind, or a line deleted or copied from elsewhere.
std::string mutated(const std::string &p_source, std::mt19937_64 &r_random) {
	static const std::vector<std::string> spelled[] = { {}, {}, { PETRICHOR_SYNTAX_TOKENS(PETRICHOR_MUTANT_NONE, PETRICHOR_MUTANT_SPELLING, PETRICHOR_MUTANT_NONE) }, { PETRICHOR_SYNTAX_TOKENS(PETRICHOR_MUTANT_NONE, PETRICHOR_MUTANT_NONE, PETRICHOR_MUTANT_SPELLING) } };
	const auto pick = [&](size_t p_count) { return size_t(r_random() % p_count); };
	struct Token {
		syntax::TokenKind kind;
		uint32_t offset;
		uint32_t length;
		uint32_t end() const { return offset + length; }
	};
	Tables tables;
	const syntax::LexResult lexed = syntax::lex(tables.file("res://mutant.pet"), base::SourceText::make(p_source), syntax::LexHints());
	std::vector<Token> tokens;
	for (syntax::TokenIndex token = 0; token < lexed.tokens.size(); token++) {
		const base::Span span = lexed.tokens.span(token);
		if (!syntax::is_trivia(lexed.tokens.kind(token)) && span.size() > 0) {
			tokens.push_back({ lexed.tokens.kind(token), span.begin, span.size() });
		}
	}
	const auto text = [&](const Token &p_token) { return p_source.substr(p_token.offset, p_token.length); };
	const auto kind = [](const Token &p_token) { return p_token.kind == syntax::TokenKind::Identifier ? 0 : 1 + int(p_token.kind >= syntax::TokenKind::Await) + int(p_token.kind >= syntax::TokenKind::At); };
	std::string result = p_source;
	if (tokens.size() >= 2 && pick(4) > 0) {
		const size_t at = pick(tokens.size() - 1);
		const Token &token = tokens[at];
		const Token &next = tokens[at + 1];
		switch (pick(4)) {
			case 0:
				return result.erase(token.offset, token.length);
			case 1:
				return result.insert(token.end(), " " + text(token));
			case 2:
				return result.replace(next.offset, next.length, text(token)).replace(token.offset, token.length, text(next));
			default: {
				std::vector<std::string> others = spelled[kind(token)];
				for (const Token &other : tokens) {
					if (kind(other) == kind(token) && kind(token) < 2) {
						others.push_back(text(other));
					}
				}
				return result.replace(token.offset, token.length, others[pick(others.size())]);
			}
		}
	}
	const base::LineTable lines(p_source);
	const auto line = [&](uint32_t p_line) { return p_source.substr(lines.line_start(p_line), p_line + 1 < lines.line_count() ? lines.line_start(p_line + 1) - lines.line_start(p_line) : std::string::npos); };
	const uint32_t at = uint32_t(pick(lines.line_count()));
	if (pick(2) == 0) {
		return result.erase(lines.line_start(at), line(at).size());
	}
	std::string copied = line(uint32_t(pick(lines.line_count())));
	if (copied.empty() || copied.back() != '\n') {
		copied += "\n";
	}
	return result.insert(lines.line_start(at), copied);
}

// Mutant `p_index` of a source, numbered as TREE's check_syntax_mutants
// numbers them (conventions.cpp:561-567).
std::string mutant(const std::string &p_source, FuzzSettings p_fuzz, int p_index) {
	std::mt19937_64 random(bytecode::hash_source(p_source) ^ (p_fuzz.seed * 0x9E3779B97F4A7C15ull + uint64_t(p_index)));
	std::string text = mutated(p_source, random);
	if (random() % 2 == 0) {
		text = mutated(text, random);
	}
	return text;
}

struct Compared {
	std::vector<std::string> lines;
	bool errors = false; // either parser reports a syntax error
};

Compared compare(const std::string &p_text) {
	Compared compared;
	std::vector<old::Diagnostic> errors;
	const old::ClassDecl decl = old::parse(p_text, errors);
	std::vector<std::string> expected;
	old_lines(decl, std::string(), expected);
	Tables tables;
	const std::shared_ptr<const syntax::ParsedFile> file = parse_text(tables, p_text);
	const std::shared_ptr<const outline::Outline> outlined = outline::build_outline(*file, tables.tables);
	compared.lines = differences(expected, new_lines(tables.tables, *outlined));
	compared.errors = !errors.empty() || file->has_errors();
	return compared;
}

struct Totals {
	size_t files = 0;
	size_t files_differing = 0;
	size_t mutants = 0;
	size_t mutants_with_errors = 0;
	size_t mutants_differing = 0;
	std::string clean_differing; // mutants without syntax errors that differ
	std::string listing; // each difference of a mutant, a line each
};

// A difference on a source fails; one on a mutant is listed as
// `<file> mutant <number> <-|+> <kind and name path>`, for a judgment.
void compare_all(const std::vector<SourceFile> &p_sources, FuzzSettings p_fuzz, Totals &r_totals) {
	for (const SourceFile &source : p_sources) {
		const Compared original = compare(source.text);
		std::string report;
		for (const std::string &line : original.lines) {
			report += "  " + line + "\n";
		}
		const std::string heading = source.path + (original.errors ? " (with syntax errors)" : "") + ", old parser - and outline +:\n";
		CHECK_MESSAGE(report.empty(), heading << report);
		r_totals.files++;
		r_totals.files_differing += report.empty() ? 0 : 1;
		for (int index = 0; index < p_fuzz.count; index++) {
			const Compared mutated = compare(mutant(source.text, p_fuzz, index));
			const std::string name = source.path + " mutant " + std::to_string(index);
			r_totals.mutants++;
			r_totals.mutants_with_errors += mutated.errors ? 1 : 0;
			r_totals.mutants_differing += mutated.lines.empty() ? 0 : 1;
			if (!mutated.lines.empty() && !mutated.errors) {
				r_totals.clean_differing += "  " + name + "\n";
			}
			for (const std::string &line : mutated.lines) {
				r_totals.listing += name + " " + line + "\n";
			}
		}
	}
}

} // namespace

// Rewrite plan B1, "恢复对齐": on every engine test script, and on the corpus
// when PETRICHOR_CORPUS_DIR names one, the outline declares what the old
// parser declared. The scripts have no syntax errors, so their mutants (of
// --fuzz, or of seed 1 and two each as TREE's test takes them) carry the
// recovery half: their differences are listed for a judgment and fail
// nothing, while one on a script fails. This shows the new recovery is the
// old one (rewrite-plan.md:149), no more.
TEST_CASE("the outline declares what the old parser's ClassDecl declares, on every engine test script, its mutants and the corpus") {
	FuzzSettings fuzz = fuzz_settings();
	if (fuzz.count == 0) {
		fuzz = { 1, 2 };
	}
	Totals totals;
	compare_all(engine_test_sources(), fuzz, totals);
	CHECK(totals.files > 200);
	compare_all(corpus_sources(), fuzz, totals);
	MESSAGE(totals.files << " files compared, " << totals.files_differing << " differ");
	MESSAGE(totals.mutants << " mutants of --fuzz=" << fuzz.seed << ":" << fuzz.count << " compared, " << totals.mutants_with_errors << " with syntax errors, " << totals.mutants_differing << " differ" << (totals.clean_differing.empty() ? std::string() : "; these without syntax errors:\n" + totals.clean_differing));
	if (!totals.listing.empty()) {
		MESSAGE("The mutants' differences, - only the old parser and + only the outline:\n"
				<< totals.listing);
	}
}

} // namespace petrichor::tests
