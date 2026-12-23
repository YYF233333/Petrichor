#include "compiler/front/input.h"
#include "compiler/front/reports.h"
#include "doctest.h"
#include "front/project_files.h"

#include <algorithm>
#include <optional>
#include <string>
#include <utility>
#include <vector>

using namespace petrichor::tests;
namespace base = petrichor::compiler::base;
namespace front = petrichor::compiler::front;
namespace outline = petrichor::compiler::outline;
namespace syntax = petrichor::compiler::syntax;

namespace {

// One string, which a failed check shows.
std::string all(const std::vector<std::string> &p_lines) {
	std::string text;
	for (const std::string &line : p_lines) {
		text += "\n  " + line;
	}
	return text;
}

using Severity = wire::Severity;

// A project, and results as calls would have left them.
class Reported {
public:
	explicit Reported(FileBytes p_files) :
			project_(p_files, nullptr), places_(project_.tables(), project_.decls(), nullptr), files_(std::move(p_files)) {}
	explicit Reported(std::string p_script) :
			Reported(FileBytes{ { "main.pet", std::move(p_script) } }) {}

	uint32_t number(const std::string &p_path) const { return script(p_path).outline->file.index(); }
	const outline::Script &script(const std::string &p_path = "main.pet") const {
		for (const outline::Script &script : project_.decls().scripts()) {
			if (const_cast<ProjectFiles &>(project_).tables().paths.text(script.outline->file) == "res://" + p_path) {
				return script;
			}
		}
		FAIL("no such script");
		return project_.decls().scripts()[0];
	}

	// The declaration with this name, or the class of the file.
	wire::DeclId decl(const std::string &p_name, const std::string &p_path = "main.pet") const {
		for (const outline::Decl &decl : script(p_path).outline->decls) {
			if (p_name.empty() || (decl.name.is_valid() && const_cast<ProjectFiles &>(project_).tables().names.text(decl.name) == p_name)) {
				return { number(p_path), decl.id.path.index() };
			}
		}
		FAIL("no such declaration");
		return {};
	}
	wire::Piece piece(const std::string &p_decl) const { return { wire::Piece::Decl{ decl(p_decl) } }; }
	wire::Piece piece(const std::string &p_decl, wire::Role p_role) const { return { wire::Piece::Body{ { decl(p_decl), p_role } } }; }

	// The number that a node has in the bytes for Lean: the `p_nth` in the piece whose
	// text this is, from the outside in.
	uint32_t id(const wire::Piece &p_piece, const std::string &p_text, uint32_t p_nth = 0) const {
		const outline::Script &file = script();
		const auto *body = p_piece.if_is<wire::Piece::Body>();
		const uint32_t place = file.outline->find(body ? body->b.owner.path : p_piece.if_is<wire::Piece::Decl>()->d.path);
		syntax::NodeIndex root = file.outline->decls[place].node;
		if (body) {
			for (const front::Code &code : front::bodies_of(file, place)) {
				root = code.role == body->b.role ? code.root : root;
			}
		}
		const syntax::SyntaxTree &tree = file.tree->tree;
		for (syntax::NodeIndex node = root; node < root + tree.subtree_size(root); node++) {
			const base::Span span = tree.span(file.tree->tokens, node);
			if (file.tree->text().text().substr(span.begin, span.size()) == p_text && p_nth-- == 0) {
				wire::Bytes bytes;
				syntax::write_tree(*file.tree, *file.names, root, node, bytes);
				return uint32_t(bytes[4]) | uint32_t(bytes[5]) << 8; // After its kind and what goes with it.
			}
		}
		FAIL("no node with the text " << p_text);
		return 0;
	}

	static wire::Stand stand(wire::Piece p_piece, wire::Spot p_spot) { return { wire::Stand::Code{ { std::move(p_piece), p_spot } } }; }
	wire::Stand node(const wire::Piece &p_piece, const std::string &p_text, uint32_t p_nth = 0) const {
		return stand(p_piece, { wire::Spot::Node{ id(p_piece, p_text, p_nth) } });
	}
	wire::Stand name(const wire::Piece &p_piece, const std::string &p_text, uint32_t p_nth = 0) const {
		return stand(p_piece, { wire::Spot::Name{ id(p_piece, p_text, p_nth) } });
	}
	wire::Stand sign(const wire::Piece &p_piece, const std::string &p_text, uint32_t p_nth) const {
		return stand(p_piece, { wire::Spot::Operator{ id(p_piece, p_text), p_nth } });
	}
	// The first piece of text from the line on, as a node of the file, or as its name.
	wire::Stand at(uint32_t p_line, const std::string &p_text) const {
		const outline::Script &file = script();
		const syntax::SyntaxTree &tree = file.tree->tree;
		const syntax::TokenArray &tokens = file.tree->tokens;
		const uint32_t start = file.tree->lines.line_start(p_line - 1);
		const auto here = [&](base::Span p_span) { return p_span.begin >= start && file.tree->text().text().substr(p_span.begin, p_span.size()) == p_text; };
		for (syntax::NodeIndex node = 0; node < tree.size(); node++) {
			if (here(tree.span(tokens, node))) {
				return stand(piece(""), { wire::Spot::Node{ node } });
			}
			const syntax::TokenIndex token = name_token(tree, tokens, node);
			if (token != syntax::NO_TOKEN && here(tokens.span(token))) {
				return stand(piece(""), { wire::Spot::Name{ node } });
			}
		}
		FAIL("nothing with the text " << p_text);
		return {};
	}

	static wire::Shown shown(Severity p_severity, std::string p_code, wire::Stand p_at, std::string p_text = "") {
		return { p_severity, std::move(p_code), std::move(p_at), std::move(p_text), {}, "" };
	}

	// The result of the call for the file, with these reports of its class.
	void file_says(std::vector<wire::Shown> p_reports) {
		wire::FileSaid said;
		said.decls.push_back({ decl(""), { std::move(p_reports), {}, {}, {} } });
		put_file(said);
	}
	void put_file(const wire::FileSaid &p_said) {
		front::Result result;
		result.said = wire::encode(p_said);
		store.put_file(number("main.pet"), std::move(result));
	}
	void item_says(const wire::Item &p_item, std::vector<wire::Shown> p_reports, std::shared_ptr<const front::Cycle> p_cycle = nullptr) {
		front::Result result;
		result.said = wire::encode(wire::ItemSaid{ std::move(p_reports), {} });
		result.cycle = std::move(p_cycle);
		store.put_item(wire::encode(p_item), std::move(result));
	}

	// The text at a place, with its line and column.
	std::string text(const wire::Stand &p_stand) const {
		const std::optional<base::Location> place = places_.range(p_stand);
		return place ? text(*place) : "none";
	}
	std::string text(const base::Location &p_place) const {
		const std::string path(const_cast<ProjectFiles &>(project_).tables().paths.text(p_place.file).substr(6));
		const syntax::ParsedFile &file = *script(path).tree;
		CHECK(p_place.text == file.text().fingerprint());
		const base::SourcePosition position = file.lines.position(file.text().text(), p_place.span.begin);
		return (path == "main.pet" ? "" : path + ":") + std::to_string(position.line) + ":" + std::to_string(position.column) + " " + std::string(file.text().text().substr(p_place.span.begin, p_place.span.size()));
	}

	std::vector<base::Diagnostic> reports(const std::string &p_path = "main.pet") const {
		return front::reports_of(number(p_path), store, places_, project_.decls());
	}
	// Each report as its code and the text at its place.
	std::vector<std::string> list(const std::string &p_path = "main.pet") const {
		std::vector<std::string> found;
		for (const base::Diagnostic &report : reports(p_path)) {
			CHECK(report.code.empty() == (report.severity != base::Severity::Error));
			CHECK(report.warning.empty() == (report.severity == base::Severity::Error));
			found.push_back((report.code.empty() ? report.warning : report.code) + " " + text(report.location));
		}
		return found;
	}

	std::string lines(const std::string &p_path = "main.pet") const { return all(list(p_path)); }

	front::Store store;

private:
	ProjectFiles project_;
	front::Places places_;
	FileBytes files_;
};

const wire::Role FUNC{ wire::Role::Func{} };
const wire::Role INIT{ wire::Role::Init{} };

} // namespace

TEST_CASE("a place is the text of its node, its name or its operator") {
	const Reported project(R"(class_name Main
extends Node

@export_range(0, 10) var speed: Array[int] = [1 + 2]

var twice: int:
	get: return 1 if speed else 2
	set(value): print(value + 3)

func f(a: int, b := a - 1) -> void:
	print(a); print(a)
	a = a + 1
	if a not  in speed and b is not String:
		a += -b.size ** 2
	speed.map(func(x): return x)
)");
	// A declaration, by its name or a node in its head.
	CHECK(project.text(project.stand(project.piece("f"), { wire::Spot::Name{ 0 } })) == "10:6 f");
	CHECK(project.text(project.stand(project.piece(""), { wire::Spot::Name{ 0 } })) == "1:12 Main");
	CHECK(project.text(project.node(project.piece("speed"), "Array[int]")) == "4:33 Array[int]");
	CHECK(project.text(project.name(project.piece("speed"), "int", 1)) == "4:39 int");
	CHECK(project.text(project.name(project.piece("f"), "a: int")) == "10:8 a");
	// A body of each role.
	CHECK(project.text(project.node(project.piece("speed", { wire::Role::Annotation{ 0 } }), "10")) == "4:18 10");
	CHECK(project.text(project.name(project.piece("speed", { wire::Role::Annotation{ 0 } }), "@export_range(0, 10)")) == "4:2 export_range");
	CHECK(project.text(project.node(project.piece("speed", INIT), "2")) == "4:51 2");
	CHECK(project.text(project.node(project.piece("twice", { wire::Role::Getter{} }), "speed")) == "7:19 speed");
	CHECK(project.text(project.node(project.piece("twice", { wire::Role::Setter{} }), "3")) == "8:28 3");
	CHECK(project.text(project.name(project.piece("twice", { wire::Role::Setter{} }), "value")) == "8:6 value");
	CHECK(project.text(project.node(project.piece("f", { wire::Role::Default{ 1 } }), "a")) == "10:21 a");
	const wire::Piece body = project.piece("f", FUNC);
	// The same text twice in a line is two places.
	CHECK(project.text(project.node(body, "print(a)", 0)) == "11:2 print(a)");
	CHECK(project.text(project.node(body, "print(a)", 2)) == "11:12 print(a)");
	// A block begins at its first statement and not at the line break before it.
	CHECK(project.text(project.stand(body, { wire::Spot::Node{ 0 } })).rfind("11:2 print(a); print(a)\n\ta = ", 0) == 0);
	CHECK(project.text(project.name(body, "a + 1")) == "none");
	CHECK(project.text(project.name(body, ".size")) == "14:11 size");
	CHECK(project.text(project.name(body, "func(x): return x")) == "none");
	// Operators, also those of two words.
	CHECK(project.text(project.sign(body, "a not  in speed and b is not String", 0)) == "13:21 and");
	CHECK(project.text(project.sign(body, "a not  in speed and b is not String", 1)) == "none");
	CHECK(project.text(project.sign(body, "a not  in speed", 0)) == "13:7 not  in");
	CHECK(project.text(project.sign(body, "b is not String", 0)) == "13:27 is not");
	CHECK(project.text(project.sign(body, "a += -b.size ** 2", 0)) == "14:5 +=");
	CHECK(project.text(project.sign(body, "-b.size ** 2", 0)) == "14:8 -");
	CHECK(project.text(project.sign(body, "-b.size ** 2", 1)) == "none");
	CHECK(project.text(project.sign(body, "speed", 0)) == "none");
}

TEST_CASE("a place that is not there is none") {
	const Reported project("func f() -> void:\n\tpass\n");
	const auto node = [](uint32_t p_id) { return wire::Spot{ wire::Spot::Node{ p_id } }; };
	CHECK(project.text(project.stand(project.piece("f", FUNC), node(1))) == "2:2 pass");
	CHECK(project.text(project.stand(project.piece("f", FUNC), node(2))) == "none");
	CHECK(project.text(project.stand(project.piece("f", INIT), node(0))) == "none");
	CHECK(project.text(project.stand({ wire::Piece::Decl{ { project.number("main.pet"), 99999 } } }, node(0))) == "none");
	CHECK(project.text(project.stand({ wire::Piece::Decl{ { 99999, 0 } } }, node(0))) == "none");
	CHECK(project.text({ wire::Stand::Autoload{ 0 } }) == "none");
	CHECK(project.text({ wire::Stand::Saved{ 0, { wire::SavedSpot::Object{ 0 } } } }) == "none");
}

TEST_CASE("a class of a file without a name stands at what it extends, or at its first word") {
	const auto place = [](const char *p_script) {
		const Reported project(p_script);
		return project.text(project.stand(project.piece(""), { wire::Spot::Node{ 0 } }));
	};
	CHECK(place("# A remark.\nextends Node\nvar a := 1\n") == "2:1 extends Node");
	CHECK(place("implements Hurts\nvar a := 1\n") == "1:1 implements Hurts");
	CHECK(place("\n# A remark.\nvar a := 1\n") == "3:1 var");
	CHECK(place("") == "1:1 ");
}

TEST_CASE("the reports of a file come from its parser, its call and its items, in the order of the text") {
	Reported project(R"(var a: Nowhere = 1
var b := 2 +
func f() -> void:
	print(a); print(a)
)");
	const wire::Piece body = project.piece("f", FUNC);
	wire::FileSaid said;
	said.bodies.push_back({ { project.decl("f"), FUNC }, { { project.shown(Severity::Error, "arg_count", project.node(body, "print(a)", 2)), project.shown(Severity::Error, "arg_count", project.node(body, "print(a)", 0)) }, {}, {}, {} } });
	said.decls.push_back({ project.decl("a"), { { project.shown(Severity::Warning, "odd", project.node(project.piece("a"), "Nowhere")) }, {}, {}, {} } });
	said.reports.push_back(project.shown(Severity::Error, "undeclared", project.node(project.piece("a"), "Nowhere"), "of the file"));
	project.put_file(said);
	// The same error, found by the call for the item: that of the file counts.
	project.item_says({ wire::Item::Type{ project.decl("a"), wire::Part{ wire::Part::Value{} } } }, { project.shown(Severity::Error, "undeclared", project.node(project.piece("a"), "Nowhere"), "of the item") });
	project.item_says({ wire::Item::Const{ project.decl("b") } }, { project.shown(Severity::Error, "later", project.name(project.piece("b"), "var b := 2 +")) });
	CHECK(project.lines() == all({ "odd 1:8 Nowhere", "undeclared 1:8 Nowhere", "later 2:5 b", "expected 2:13 ", "arg_count 4:2 print(a)", "arg_count 4:12 print(a)" }));
	for (const base::Diagnostic &report : project.reports()) {
		CHECK((report.code != "undeclared" || report.message == "of the file"));
	}
}

TEST_CASE("the same characters are one place, whichever piece or node they are named by") {
	Reported project("@parent(Nowhere)\nextends Node\nvar a := Nobody\n");
	const wire::Piece head = project.piece("");
	const wire::Piece annotation = project.piece("", { wire::Role::Annotation{ 0 } });
	const wire::Stand of_item = project.node(head, "Nowhere");
	const wire::Stand of_check = project.node(annotation, "Nowhere");
	CHECK_FALSE(of_item == of_check);
	wire::FileSaid said;
	said.bodies.push_back({ { project.decl(""), { wire::Role::Annotation{ 0 } } }, { { project.shown(Severity::Error, "undeclared", of_check, "of the file") }, {}, {}, {} } });
	project.put_file(said);
	project.item_says({ wire::Item::Type{ project.decl(""), wire::Part{ wire::Part::Parent{} } } }, { project.shown(Severity::Error, "undeclared", of_item, "of the item"), project.shown(Severity::Error, "not_type", of_item) });
	// A node, and the name that is all of it.
	project.item_says({ wire::Item::Type{ project.decl("a"), wire::Part{ wire::Part::Value{} } } }, { project.shown(Severity::Error, "undeclared", project.node(project.piece("a", INIT), "Nobody")), project.shown(Severity::Error, "undeclared", project.name(project.piece("a", INIT), "Nobody")) });
	CHECK(project.lines() == all({ "not_type 1:9 Nowhere", "undeclared 1:9 Nowhere", "undeclared 3:10 Nobody" }));
	CHECK(project.reports().at(1).message == "of the file");
}

TEST_CASE("an alias that a class in another file reads belongs to the file of the alias") {
	Reported project(FileBytes{ { "main.pet", "const Short = Nowhere\n" }, { "other.pet", "extends Short\n" } });
	project.item_says({ wire::Item::Alias{ project.decl("Short"), project.decl("", "other.pet") } }, { project.shown(Severity::Error, "undeclared", project.node(project.piece("Short"), "Nowhere")) });
	CHECK(project.lines() == all({ "undeclared 1:15 Nowhere" }));
	CHECK(project.lines("other.pet").empty());
}

TEST_CASE("a cycle is reported in each of its files, and points to the next") {
	Reported project(FileBytes{ { "main.pet", "class_name A\nextends B\nvar left := 1\n" }, { "other.pet", "class_name B\nextends A\n" } });
	const auto name = [&](const char *p_path) { return project.stand({ wire::Piece::Decl{ project.decl("", p_path) } }, { wire::Spot::Name{ 0 } }); };
	const auto cycle = std::make_shared<const front::Cycle>(front::Cycle{ { wire::Item::Base{ project.decl("", "other.pet") } }, { wire::Item::Base{ project.decl("") } } });
	std::vector<wire::Shown> said = { project.shown(Severity::Error, "cycle", name("other.pet")), project.shown(Severity::Error, "cycle", name("main.pet")) };
	said[0].also = { name("main.pet") };
	said[1].also = { name("other.pet"), { wire::Stand::Saved{ 0, { wire::SavedSpot::Object{ 0 } } } } };
	said[1].note = "This leads on.";
	project.item_says((*cycle)[0], said, cycle);
	project.item_says((*cycle)[1], {}, cycle);
	CHECK(project.lines() == all({ "cycle 1:12 A" }));
	CHECK(project.lines("other.pet") == all({ "cycle other.pet:1:12 B" }));
	// What stands in a scene has no place yet, so the report goes without that pointer.
	const base::Diagnostic report = project.reports().at(0);
	REQUIRE(report.related.size() == 1);
	CHECK(project.text(report.related[0].location) == "other.pet:1:12 B");
	CHECK(report.related[0].message == "This leads on.");
}

TEST_CASE("a pointer to an autoload names the setting") {
	Reported project(FileBytes{ { "main.pet", "class_name Music\n" }, { "music.pet", "extends Node\n" }, { "project.godot", "[autoload]\n\nMusic=\"*res://music.pet\"\n" } });
	wire::Shown shown = project.shown(Severity::Error, "taken", project.at(1, "Music"));
	shown.also = { { wire::Stand::Autoload{ project.script().outline->file_class().class_name.index() } } };
	project.file_says({ shown });
	const base::Diagnostic report = project.reports().at(0);
	REQUIRE(report.related.size() == 1);
	CHECK_FALSE(report.related[0].location.file.is_valid());
	CHECK(report.related[0].message == "The autoload \"Music\" in project.godot.");
}

TEST_CASE("an error whose node is not there stands at its declaration, or at the start of the file") {
	Reported project("extends Node\nfunc f() -> void:\n\tpass\n");
	const auto gone = [](wire::Piece p_piece) { return Reported::stand(std::move(p_piece), { wire::Spot::Node{ 500 } }); };
	const wire::DeclId nobody{ project.number("main.pet"), 99999 };
	project.file_says({
			project.shown(Severity::Error, "in_body", gone(project.piece("f", FUNC))),
			project.shown(Severity::Error, "in_no_body", gone(project.piece("f", INIT))),
			project.shown(Severity::Error, "in_nobody", gone({ wire::Piece::Decl{ nobody } })),
			project.shown(Severity::Error, "in_no_file", gone({ wire::Piece::Decl{ { 99999, 0 } } })),
			project.shown(Severity::Error, "in_scene", { wire::Stand::Saved{ 0, { wire::SavedSpot::Object{ 0 } } } }),
			project.shown(Severity::Warning, "warning", gone(project.piece("f", FUNC))),
	});
	CHECK(project.lines() == all({ "in_no_file 1:1 ", "in_nobody 1:1 ", "in_scene 1:1 ", "in_body 2:6 f", "in_no_body 2:6 f" }));
}

TEST_CASE("a warning is left out where a directive names it") {
	// tests/cases/ch2/annotations.pet, the cases of §2.5 on ignored warnings.
	const std::string script = R"(@warning_ignore("onready_export")
@onready @export var ignored := 1
@onready @export var warned := 1
@warning_ignore("onready_export")
var without_warning := 1

@warning_ignore_start("onready_export", "shared_resource")
@onready @export var in_region := 1
@warning_ignore_restore("shared_resource")
@onready @export var still_in_region := 1
@warning_ignore_restore("onready_export")
@onready @export var behind_region := 1
@warning_ignore_restore("onready_export")
@warning_ignore_start("onready_export")
@warning_ignore_start("shared_resource", "onready_export")
@warning_ignore_restore("shared_resource")
@onready @export var up_to_the_end := 1
)";
	Reported project(script);
	const auto warn = [&](const std::string &p_code, Severity p_severity) {
		std::vector<wire::Shown> found;
		for (const uint32_t line : { 2, 3, 8, 10, 12, 17 }) {
			found.push_back(project.shown(p_severity, p_code, project.at(line, "onready")));
		}
		return found;
	};
	project.file_says(warn("onready_export", Severity::Warning));
	CHECK(project.lines() == all({
									 "onready_export 3:2 onready",
									 "unused_ignore 4:17 \"onready_export\"",
									 "unused_ignore 7:41 \"shared_resource\"",
									 "onready_export 12:2 onready",
									 "annotation 13:25 \"onready_export\"",
									 "unused_ignore 15:23 \"shared_resource\"",
									 "annotation 15:42 \"onready_export\"",
							 }));
	const std::vector<base::Diagnostic> reports = project.reports();
	CHECK(reports[1].severity == base::Severity::Hint);
	CHECK(project.text(reports[6].related.at(0).location) == "14:23 \"onready_export\"");

	// A hint is left out the same way, and an error never is.
	project.file_says(warn("onready_export", Severity::Hint));
	CHECK(project.list().size() == 7);
	project.file_says(warn("onready_export", Severity::Error));
	const std::vector<std::string> errors = project.list();
	CHECK(std::count_if(errors.begin(), errors.end(), [](const std::string &p_line) { return p_line.rfind("onready_export ", 0) == 0; }) == 6);
	// Another warning at the same places is not ignored.
	project.file_says(warn("other", Severity::Warning));
	const std::vector<std::string> others = project.list();
	CHECK(std::count_if(others.begin(), others.end(), [](const std::string &p_line) { return p_line.rfind("other ", 0) == 0; }) == 6);

	// Before the call for the file nothing is known to be of no use, but the directives
	// are wrong already.
	Reported before(script);
	CHECK(before.lines() == all({ "annotation 13:25 \"onready_export\"", "annotation 15:42 \"onready_export\"" }));
}

TEST_CASE("@warning_ignore reaches to the bodies in its declaration or statement") {
	Reported project(R"(@warning_ignore("w")
func f(a := x1) -> void:
	print(x2)
	@warning_ignore("w")
	print(func(): return x3)
	@warning_ignore("w")
	if x4: print(x5)
	elif x6: print(x7)
	@warning_ignore("w")
	for i in x8:
		print(x9)
	@warning_ignore("w")
	while x10: print(x11)
	@warning_ignore("w")
	match x12:
		x13: print(x14)
	@warning_ignore("w")
	var local := [
		x15,
	]
	x16()
	@warning_ignore("w")
	@warning_ignore_start("other")
	x17()

@warning_ignore("w")
@export var property: int = x18:
	get: return x19

@warning_ignore("w")
class Inner extends x20:
	var y := x21

@warning_ignore("w")
struct Part:
	var z := x22
)");
	std::vector<wire::Shown> found;
	for (int i = 1; i <= 22; i++) {
		found.push_back(project.shown(Severity::Warning, "w", project.at(1, "x" + std::to_string(i))));
	}
	project.file_says(found);
	std::vector<std::string> left;
	for (const std::string &line : project.list()) {
		left.push_back(line.substr(0, 2) == "w " ? line.substr(line.rfind(' ') + 1) : line);
	}
	// Nothing is there to ignore above the structure.
	CHECK(all(left) == all({ "x2", "x5", "x6", "x7", "x9", "x11", "x13", "x14", "x16", "unused_ignore 23:24 \"other\"", "x19", "x21", "unused_ignore 34:17 \"w\"", "x22" }));
}

TEST_CASE("a name in a directive is of no use only if no error can be the reason") {
	Reported project(R"(@warning_ignore("a", "b")
var one := 1
@warning_ignore("a")
var two := 1
@warning_ignore_start("c")
var three := 1
@warning_ignore_start("d")
var four := 1
@warning_ignore_restore("c")
var five := 1
)");
	const auto lines = [&](std::vector<wire::Shown> p_reports) {
		project.file_says(std::move(p_reports));
		return project.lines();
	};
	CHECK(lines({}) == all({ "unused_ignore 1:17 \"a\"", "unused_ignore 1:22 \"b\"", "unused_ignore 3:17 \"a\"", "unused_ignore 5:23 \"c\"", "unused_ignore 7:23 \"d\"" }));
	CHECK(lines({ project.shown(Severity::Warning, "a", project.at(2, "one")) }) == all({ "unused_ignore 1:22 \"b\"", "unused_ignore 3:17 \"a\"", "unused_ignore 5:23 \"c\"", "unused_ignore 7:23 \"d\"" }));
	CHECK(lines({ project.shown(Severity::Error, "e", project.at(4, "two")) }) == all({ "unused_ignore 1:17 \"a\"", "unused_ignore 1:22 \"b\"", "e 4:5 two", "unused_ignore 5:23 \"c\"", "unused_ignore 7:23 \"d\"" }));
	CHECK(lines({ project.shown(Severity::Error, "e", project.at(10, "five")) }) == all({ "unused_ignore 1:17 \"a\"", "unused_ignore 1:22 \"b\"", "unused_ignore 3:17 \"a\"", "unused_ignore 5:23 \"c\"", "e 10:5 five" }));
	// What was not checked could have had any warning.
	CHECK(lines({ project.shown(Severity::Error, "internal", project.at(4, "two")) }) == all({ "internal 4:5 two" }));
	// Where two directives cover a warning, neither is called useless.
	CHECK(lines({ project.shown(Severity::Warning, "a", project.at(2, "one")), project.shown(Severity::Warning, "b", project.at(2, "one")), project.shown(Severity::Warning, "a", project.at(4, "two")), project.shown(Severity::Warning, "c", project.at(8, "four")), project.shown(Severity::Warning, "d", project.at(8, "four")) }) == all({}));
}

TEST_CASE("the hint about a useless name can be ignored like any other") {
	Reported project(R"(@warning_ignore("a", "unused_ignore")
var one := 1
@warning_ignore("a")
var two := 1
@warning_ignore_start("unused_ignore")
@warning_ignore("a")
var three := 1
)");
	project.file_says({});
	CHECK(project.lines() == all({ "unused_ignore 3:17 \"a\"" }));
}

TEST_CASE("what is no text in a directive is not a name") {
	Reported project("const NAME := \"a\"\n@warning_ignore(NAME, &\"b\")\nvar one := 1\n");
	project.file_says({});
	CHECK(project.lines().empty());
}
