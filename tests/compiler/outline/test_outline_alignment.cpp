// The one test of the outline that includes the old compiler (chunks.md,
// OUTLINE): it compares with the old parser's ClassDecl, and is deleted with
// it (B9). Not compiler/navigation.h, whose function `outline` would clash
// with the namespace of that name here.
#include "base/support.h"
#include "compiler/ast.h"
#include "compiler/outline/outline.h"
#include "compiler/parser.h"
#include "doctest.h"

#include <algorithm>
#include <iterator>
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

// The lines only one side has, marked "-" for the old parser and "+" for the
// outline; empty when the two agree.
std::string differences(std::vector<std::string> p_old, std::vector<std::string> p_new) {
	std::sort(p_old.begin(), p_old.end());
	std::sort(p_new.begin(), p_new.end());
	std::vector<std::string> only_old;
	std::vector<std::string> only_new;
	std::set_difference(p_old.begin(), p_old.end(), p_new.begin(), p_new.end(), std::back_inserter(only_old));
	std::set_difference(p_new.begin(), p_new.end(), p_old.begin(), p_old.end(), std::back_inserter(only_new));
	std::string report;
	for (const std::string &line : only_old) {
		report += "  - " + line + "\n";
	}
	for (const std::string &line : only_new) {
		report += "  + " + line + "\n";
	}
	return report;
}

void compare(const std::vector<SourceFile> &p_sources, size_t &r_compared, size_t &r_differing) {
	for (const SourceFile &source : p_sources) {
		std::vector<old::Diagnostic> errors;
		const old::ClassDecl decl = old::parse(source.text, errors);
		std::vector<std::string> expected;
		old_lines(decl, std::string(), expected);
		Tables tables;
		const std::shared_ptr<const syntax::ParsedFile> file = parse_text(tables, source.text);
		const std::shared_ptr<const outline::Outline> outlined = outline::build_outline(*file, tables.tables);
		const std::string report = differences(expected, new_lines(tables.tables, *outlined));
		const std::string heading = source.path + (errors.empty() ? "" : " (with syntax errors)") + ", old parser - and outline +:\n";
		CHECK_MESSAGE(report.empty(), heading << report);
		r_compared++;
		r_differing += !report.empty();
	}
}

} // namespace

// Rewrite plan B1, "恢复对齐": on every engine test script, and on the corpus
// when PETRICHOR_CORPUS_DIR names one, the outline declares what the old
// parser declared, with and without syntax errors. This shows the new
// recovery is the old one (rewrite-plan.md:149), no more; each difference
// is listed for a judgment.
TEST_CASE("the outline declares what the old parser's ClassDecl declares, on every engine test script and the corpus") {
	size_t compared = 0;
	size_t differing = 0;
	compare(engine_test_sources(), compared, differing);
	CHECK(compared > 200);
	compare(corpus_sources(), compared, differing);
	MESSAGE(compared << " files compared, " << differing << " differ");
}

} // namespace petrichor::tests
