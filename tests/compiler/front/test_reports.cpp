#include "compiler/front/input.h"
#include "doctest.h"
#include "front/project_files.h"
#include "front/reports.h"

#include <optional>
#include <string>

using namespace petrichor::tests;
namespace base = petrichor::compiler::base;
namespace front = petrichor::compiler::front;
namespace outline = petrichor::compiler::outline;
namespace syntax = petrichor::compiler::syntax;

namespace {

class ScriptPlaces {
	ProjectFiles project_;
	const outline::Script &script_ = project_.decls().scripts().back();

public:
	explicit ScriptPlaces(const std::string &p_script) :
			project_(FileBytes{ { "main.pet", p_script } }, nullptr) {}

	uint32_t number() const { return script_.outline->file.index(); }

	wire::DeclId decl(const std::string &p_name) const {
		for (const outline::Decl &decl : script_.outline->decls) {
			if (p_name.empty() || (decl.name_token != syntax::NO_TOKEN && script_.tree->tokens.text(decl.name_token) == p_name)) {
				return { number(), decl.id.path.index() };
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
		const auto *body = p_piece.if_is<wire::Piece::Body>();
		const uint32_t place = script_.outline->find(body ? body->b.owner.path : p_piece.if_is<wire::Piece::Decl>()->d.path);
		syntax::NodeIndex root = script_.outline->decls[place].node;
		if (body) {
			for (const front::Code &code : front::bodies_of(script_, place)) {
				root = code.role == body->b.role ? code.root : root;
			}
		}
		const syntax::SyntaxTree &tree = script_.tree->tree;
		for (syntax::NodeIndex node = root; node < root + tree.subtree_size(root); node++) {
			const base::Span span = tree.span(script_.tree->tokens, node);
			if (script_.tree->text().text().substr(span.begin, span.size()) == p_text && p_nth-- == 0) {
				wire::Bytes bytes;
				syntax::write_tree(*script_.tree, *script_.names, root, node, bytes);
				return uint32_t(bytes[4]) | uint32_t(bytes[5]) << 8; // After its kind and what goes with it.
			}
		}
		FAIL("no node with the text " << p_text);
		return 0;
	}

	wire::Place node(const wire::Piece &p_piece, const std::string &p_text, uint32_t p_nth = 0) const {
		return { p_piece, { wire::Spot::Node{ id(p_piece, p_text, p_nth) } } };
	}
	wire::Place name(const wire::Piece &p_piece, const std::string &p_text, uint32_t p_nth = 0) const {
		return { p_piece, { wire::Spot::Name{ id(p_piece, p_text, p_nth) } } };
	}
	wire::Place sign(const wire::Piece &p_piece, const std::string &p_text, uint32_t p_nth) const {
		return { p_piece, { wire::Spot::Operator{ id(p_piece, p_text), p_nth } } };
	}

	std::string text(const wire::Place &p_place) const {
		const std::optional<base::Location> place = front::location_of(p_place, project_.decls());
		if (!place) {
			return "none";
		}
		const syntax::ParsedFile &file = *script_.tree;
		CHECK(place->file == file.file);
		CHECK(place->text == file.text().fingerprint());
		const base::SourcePosition position = file.lines.position(file.text().text(), place->span.begin);
		return std::to_string(position.line) + ":" + std::to_string(position.column) + " " + std::string(file.text().text().substr(place->span.begin, place->span.size()));
	}
};

const wire::Role FUNC{ wire::Role::Func{} };
const wire::Role INIT{ wire::Role::Init{} };

} // namespace

TEST_CASE("a place is the text of its node, its name or its operator") {
	const ScriptPlaces project(R"(class_name Main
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
	CHECK(project.text({ project.piece("f"), { wire::Spot::Name{ 0 } } }) == "10:6 f");
	CHECK(project.text({ project.piece(""), { wire::Spot::Name{ 0 } } }) == "1:12 Main");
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
	CHECK(project.text({ body, { wire::Spot::Node{ 0 } } }).rfind("11:2 print(a); print(a)\n\ta = ", 0) == 0);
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
	const ScriptPlaces project("func f() -> void:\n\tpass\n");
	const auto node = [](uint32_t p_id) { return wire::Spot{ wire::Spot::Node{ p_id } }; };
	CHECK(project.text({ project.piece("f", FUNC), node(1) }) == "2:2 pass");
	CHECK(project.text({ project.piece("f", FUNC), node(2) }) == "none");
	CHECK(project.text({ project.piece("f", INIT), node(0) }) == "none");
	CHECK(project.text({ { wire::Piece::Decl{ { project.number(), 99999 } } }, node(0) }) == "none");
	CHECK(project.text({ { wire::Piece::Decl{ { 99999, 0 } } }, node(0) }) == "none");
}

TEST_CASE("a class of a file without a name stands at what it extends, or at its first word") {
	const auto place = [](const char *p_script) {
		const ScriptPlaces project(p_script);
		return project.text({ project.piece(""), { wire::Spot::Node{ 0 } } });
	};
	CHECK(place("# A remark.\nextends Node\nvar a := 1\n") == "2:1 extends Node");
	CHECK(place("implements Hurts\nvar a := 1\n") == "1:1 implements Hurts");
	CHECK(place("\n# A remark.\nvar a := 1\n") == "3:1 var");
	CHECK(place("") == "1:1 ");
}
