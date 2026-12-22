#include "base/support.h"
#include "compiler/base/stack.h"
#include "compiler/outline/outline.h"
#include "doctest.h"

#include <algorithm>
#include <map>
#include <random>
#include <string>
#include <unordered_map>
#include <vector>

namespace petrichor::tests {

namespace {

namespace outline = compiler::outline;
using base::BodyRole;
using base::DeclKind;
using base::Fingerprint;

struct Outlined {
	std::shared_ptr<const syntax::ParsedFile> file;
	std::shared_ptr<const outline::Outline> outline;

	const outline::Outline *operator->() const { return outline.get(); }
};

Outlined outline_of(Tables &r_tables, const std::string &p_text, const std::string &p_path = "res://test.pet") {
	Outlined result;
	result.file = parse_text(r_tables, p_text, p_path);
	result.outline = outline::build_outline(*result.file, r_tables.tables);
	return result;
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

const char *role_name(BodyRole p_role) {
	switch (p_role) {
		case BodyRole::FuncBody:
			return "FuncBody";
		case BodyRole::Initializer:
			return "Initializer";
		case BodyRole::Setter:
			return "Setter";
		case BodyRole::Getter:
			return "Getter";
		case BodyRole::ParamDefault:
			return "ParamDefault";
		case BodyRole::FieldDefault:
			return "FieldDefault";
		case BodyRole::EnumValueExpr:
			return "EnumValueExpr";
		case BodyRole::AnnotationArgs:
			return "AnnotationArgs";
	}
	return "?";
}

// Lists compare as text, which a failed check prints.
std::string joined(const std::vector<std::string> &p_items) {
	std::string text;
	for (const std::string &item : p_items) {
		text += (text.empty() ? "" : ", ") + item;
	}
	return text;
}

std::string text_of(Tables &r_tables, base::NameId p_name) {
	return p_name.is_valid() ? std::string(r_tables.tables.names.text(p_name)) : std::string();
}

// A declaration by the names and kinds on its path: "Hit:Struct/total:Func".
std::string path_of(Tables &r_tables, const outline::Outline &p_outline, uint32_t p_decl) {
	std::string path;
	for (uint32_t decl = p_decl; decl != 0 && decl != outline::NONE; decl = p_outline.decls[decl].parent) {
		const outline::Decl &step = p_outline.decls[decl];
		path = text_of(r_tables, step.name) + ":" + kind_name(step.kind) + (path.empty() ? "" : "/" + path);
	}
	return path;
}

std::vector<std::string> paths_of(Tables &r_tables, const Outlined &p_outlined) {
	std::vector<std::string> paths;
	for (uint32_t decl = 1; decl < p_outlined->decls.size(); decl++) {
		paths.push_back(path_of(r_tables, *p_outlined.outline, decl));
	}
	return paths;
}

const outline::Decl &decl_at(Tables &r_tables, const Outlined &p_outlined, const std::string &p_path) {
	static const outline::Decl missing;
	for (uint32_t decl = 1; decl < p_outlined->decls.size(); decl++) {
		if (path_of(r_tables, *p_outlined.outline, decl) == p_path) {
			return p_outlined->decls[decl];
		}
	}
	FAIL_CHECK("no declaration " << p_path);
	return missing;
}

std::vector<std::string> roles_of(const Outlined &p_outlined, const outline::Decl &p_decl) {
	std::vector<std::string> roles;
	for (uint32_t i = 0; i < p_decl.body_count; i++) {
		const base::BodyId &id = p_outlined->bodies[p_decl.first_body + i].id;
		roles.push_back(std::string(role_name(id.role)) + "." + std::to_string(id.index));
	}
	return roles;
}

std::vector<std::string> params_of(Tables &r_tables, const Outlined &p_outlined, const outline::Decl &p_decl) {
	std::vector<std::string> params;
	for (uint32_t i = 0; i < p_decl.param_count; i++) {
		const outline::Param &param = p_outlined->params[p_decl.first_param + i];
		params.push_back(text_of(r_tables, param.name) + (param.type.node != syntax::NO_NODE ? ":T" : "") + (param.inferred ? ":=" : "") + (param.rest ? "..." : "") + (param.elided ? "=..." : "") + (param.default_body != outline::NONE ? "=v" : ""));
	}
	return params;
}

std::vector<std::string> annotations_of(Tables &r_tables, const Outlined &p_outlined, const outline::Decl &p_decl) {
	std::vector<std::string> names;
	for (uint32_t i = 0; i < p_decl.annotation_count; i++) {
		names.push_back(text_of(r_tables, p_outlined->annotations[p_decl.first_annotation + i].name));
	}
	return names;
}

std::string doc_of(const Outlined &p_outlined, const outline::Decl &p_decl) {
	return p_decl.doc == outline::NONE ? std::string() : outline::doc_text(p_outlined.file->tokens, p_outlined->docs[p_decl.doc]);
}

// Every fingerprint of an outline, by what it is of.
std::map<std::string, Fingerprint> prints_of(Tables &r_tables, const Outlined &p_outlined) {
	std::map<std::string, Fingerprint> prints;
	prints["file shape"] = p_outlined->shape;
	prints["assigned"] = p_outlined->assigned_fingerprint;
	for (uint32_t decl = 0; decl < p_outlined->decls.size(); decl++) {
		prints["shape " + path_of(r_tables, *p_outlined.outline, decl)] = p_outlined->decls[decl].shape;
	}
	for (const outline::BodyRef &body : p_outlined->bodies) {
		const uint32_t owner = p_outlined->find(body.id.owner);
		prints["body " + path_of(r_tables, *p_outlined.outline, owner) + " " + role_name(body.id.role) + "." + std::to_string(body.id.index)] = body.fingerprint;
	}
	return prints;
}

// What differs between two outlines' fingerprints.
std::vector<std::string> changed(const std::map<std::string, Fingerprint> &p_before, const std::map<std::string, Fingerprint> &p_after) {
	std::vector<std::string> keys;
	for (const auto &[key, print] : p_before) {
		const auto after = p_after.find(key);
		if (after == p_after.end() || after->second != print) {
			keys.push_back(key);
		}
	}
	for (const auto &[key, print] : p_after) {
		if (p_before.find(key) == p_before.end()) {
			keys.push_back(key);
		}
	}
	return keys;
}

// The syntax tokens of a subtree, and its nodes' ranges counted in them. A
// keyword or punctuation is its kind (`&&` is And as `and` is), any other
// token its text too.
struct Subtree {
	std::vector<std::pair<syntax::TokenKind, std::string>> tokens;
	std::vector<std::vector<uint32_t>> nodes; // kind, slot mask, attributes, size, first and end in `tokens`
};

Subtree subtree_of(const syntax::ParsedFile &p_file, syntax::NodeIndex p_root) {
	const syntax::SyntaxTree &tree = p_file.tree;
	Subtree subtree;
	std::vector<syntax::TokenIndex> indices;
	for (syntax::TokenIndex token = tree.begin_token(p_root); token < tree.end_token(p_root); token++) {
		const syntax::TokenKind kind = p_file.tokens.kind(token);
		if (!syntax::is_trivia(kind)) {
			indices.push_back(token);
			subtree.tokens.emplace_back(kind, syntax::token_spelling(kind) ? std::string() : std::string(p_file.tokens.text(token)));
		}
	}
	const auto position = [&](syntax::TokenIndex p_token) { return uint32_t(std::lower_bound(indices.begin(), indices.end(), p_token) - indices.begin()); };
	for (syntax::NodeIndex node = p_root; node < p_root + tree.subtree_size(p_root); node++) {
		subtree.nodes.push_back({ uint32_t(tree.kind(node)), tree.slot_mask(node), tree.attrs(node), tree.subtree_size(node), position(tree.begin_token(node)), position(tree.end_token(node)) });
	}
	return subtree;
}

bool operator==(const Subtree &p_a, const Subtree &p_b) {
	return p_a.tokens == p_b.tokens && p_a.nodes == p_b.nodes;
}

} // namespace

TEST_CASE("every kind of declaration is in the outline in preorder, with what it declares") {
	const std::string source = R"(@tool
@icon("res://icon.svg")
class_name Everything extends Node implements Named

signal hit(amount: int)
const LIMIT: int = 3
const Scene = preload("res://scene.tscn")
var plain
@export_group("Stats", "stat_")
@export var stat_speed := 1.0
static var count: int
pub var prop: int = 0:
	set(value):
		prop = value
	get:
		return prop
var named: int: set = set_named, get = get_named
enum State { IDLE, RUN = 2 }
enum { FIRST, SECOND }
enum Command { STOP, MOVE(target: Vector3, speed: float) }
struct Hit:
	var damage: int = 1
	var crit := false
	func total() -> int:
		return damage
interface Named:
	@readonly var name: String
	func greet(times: int = ...) -> void
	signal named
func go(a: int, b := 2, ...rest) -> void:
	pass
@abstract func later() -> void
async func wait() -> void:
	pass
func set_named(value: int) -> void:
	pass
func get_named() -> int:
	return 0
@abstract class Inner extends "res://base.pet":
	var inside := 1
)";
	Tables tables;
	const Outlined outlined = outline_of(tables, source);
	CHECK_FALSE(outlined.file->has_errors());
	CHECK(joined(paths_of(tables, outlined)) == "hit:Signal, LIMIT:Const, Scene:Const, plain:Var, stat_speed:Var, count:Var, prop:Var, named:Var, State:Enum, State:Enum/IDLE:EnumValue, State:Enum/RUN:EnumValue, :Enum, :Enum/FIRST:EnumValue, :Enum/SECOND:EnumValue, Command:Enum, Command:Enum/STOP:EnumValue, Command:Enum/MOVE:EnumValue, Command:Enum/MOVE:EnumValue/target:Field, Command:Enum/MOVE:EnumValue/speed:Field, Hit:Struct, Hit:Struct/damage:Field, Hit:Struct/crit:Field, Hit:Struct/total:Func, Named:Interface, Named:Interface/name:Var, Named:Interface/greet:Func, Named:Interface/named:Signal, go:Func, later:Func, wait:Func, set_named:Func, get_named:Func, Inner:InnerClass, Inner:InnerClass/inside:Var");

	// The file's class: its header, its own annotations and the export group,
	// whose arguments are its bodies too.
	const outline::Decl &file_class = outlined->decls[0];
	CHECK(file_class.kind == DeclKind::FileClass);
	CHECK(file_class.end == outlined->decls.size());
	CHECK(joined(annotations_of(tables, outlined, file_class)) == "tool, icon");
	CHECK(joined(roles_of(outlined, file_class)) == "AnnotationArgs.1, AnnotationArgs.2");
	const outline::ClassHeader &header = outlined->file_class();
	CHECK(text_of(tables, header.class_name) == "Everything");
	CHECK((header.class_name_token != syntax::NO_TOKEN && outlined.file->tokens.text(header.class_name_token) == "Everything"));
	CHECK(header.base.kind == outline::BaseSyntax::Kind::Names);
	CHECK((header.base.names.size() == 1 && text_of(tables, header.base.names[0]) == "Node"));
	CHECK(header.implements.size() == 1);
	CHECK(header.is_tool);
	CHECK_FALSE(header.is_abstract);
	CHECK(header.icon_path == "res://icon.svg");
	CHECK(outlined->groups.size() == 1);
	if (outlined->groups.size() == 1) {
		CHECK(text_of(tables, outlined->annotations[outlined->groups[0].annotation].name) == "export_group");
		CHECK(path_of(tables, *outlined.outline, outlined->groups[0].before_decl) == "stat_speed:Var");
	}

	const outline::Decl &hit = decl_at(tables, outlined, "hit:Signal");
	CHECK(joined(params_of(tables, outlined, hit)) == "amount:T");
	const outline::Decl &limit = decl_at(tables, outlined, "LIMIT:Const");
	CHECK(limit.type.node != syntax::NO_NODE);
	CHECK(limit.preload_path.empty());
	CHECK(joined(roles_of(outlined, limit)) == "Initializer.0");
	CHECK(decl_at(tables, outlined, "Scene:Const").preload_path == "res://scene.tscn");
	const outline::Decl &plain = decl_at(tables, outlined, "plain:Var");
	CHECK(plain.type.node == syntax::NO_NODE);
	CHECK(plain.body_count == 0);
	const outline::Decl &speed = decl_at(tables, outlined, "stat_speed:Var");
	CHECK(joined(annotations_of(tables, outlined, speed)) == "export");
	CHECK(speed.flags == outline::INFERRED);
	CHECK(decl_at(tables, outlined, "count:Var").flags == outline::STATIC);
	const outline::Decl &prop = decl_at(tables, outlined, "prop:Var");
	CHECK(prop.flags == outline::PUB);
	CHECK(joined(params_of(tables, outlined, prop)) == "value");
	CHECK(joined(roles_of(outlined, prop)) == "Initializer.0, Setter.0, Getter.0");
	const outline::Decl &named = decl_at(tables, outlined, "named:Var");
	CHECK(text_of(tables, named.setter_function) == "set_named");
	CHECK(text_of(tables, named.getter_function) == "get_named");
	CHECK(named.body_count == 0);

	CHECK(decl_at(tables, outlined, "State:Enum").flags == 0);
	CHECK(joined(roles_of(outlined, decl_at(tables, outlined, "State:Enum/RUN:EnumValue"))) == "EnumValueExpr.0");
	CHECK_FALSE(decl_at(tables, outlined, ":Enum").name.is_valid());
	CHECK(outlined->decls[decl_at(tables, outlined, ":Enum/FIRST:EnumValue").parent].kind == base::DeclKind::Enum);
	CHECK(decl_at(tables, outlined, "Command:Enum").flags == outline::PAYLOADS);
	CHECK(decl_at(tables, outlined, "Command:Enum/MOVE:EnumValue/speed:Field").type.node != syntax::NO_NODE);
	CHECK(decl_at(tables, outlined, "Command:Enum/STOP:EnumValue").flags == 0);

	CHECK(joined(roles_of(outlined, decl_at(tables, outlined, "Hit:Struct/damage:Field"))) == "FieldDefault.0");
	CHECK(decl_at(tables, outlined, "Hit:Struct/crit:Field").flags == outline::INFERRED);
	CHECK(joined(roles_of(outlined, decl_at(tables, outlined, "Hit:Struct/total:Func"))) == "FuncBody.0");

	CHECK(decl_at(tables, outlined, "Named:Interface").class_header == outline::NONE);
	CHECK(joined(annotations_of(tables, outlined, decl_at(tables, outlined, "Named:Interface/name:Var"))) == "readonly");
	const outline::Decl &greet = decl_at(tables, outlined, "Named:Interface/greet:Func");
	CHECK(greet.flags == outline::BODYLESS);
	CHECK(joined(params_of(tables, outlined, greet)) == "times:T=...");
	CHECK(greet.body_count == 0);

	const outline::Decl &go = decl_at(tables, outlined, "go:Func");
	CHECK(go.flags == 0);
	CHECK(go.type.node != syntax::NO_NODE);
	CHECK(joined(params_of(tables, outlined, go)) == "a:T, b:==v, rest...");
	CHECK(joined(roles_of(outlined, go)) == "ParamDefault.1, FuncBody.0");
	if (go.body_count == 2) {
		CHECK(outlined.file->tree.kind(outlined->bodies[go.first_body + 1].root) == syntax::NodeKind::Block);
	}
	const outline::Decl &later = decl_at(tables, outlined, "later:Func");
	CHECK(later.flags == outline::BODYLESS);
	CHECK(joined(annotations_of(tables, outlined, later)) == "abstract");
	CHECK(decl_at(tables, outlined, "wait:Func").flags == outline::ASYNC);

	const outline::Decl &inner = decl_at(tables, outlined, "Inner:InnerClass");
	CHECK(joined(annotations_of(tables, outlined, inner)) == "abstract");
	CHECK(inner.class_header != outline::NONE);
	if (inner.class_header != outline::NONE) {
		const outline::ClassHeader &inner_header = outlined->classes[inner.class_header];
		CHECK(inner_header.decl == outlined->find(inner.id));
		CHECK(inner_header.base.kind == outline::BaseSyntax::Kind::Path);
		CHECK(inner_header.base.path == "res://base.pet");
		CHECK(inner_header.is_abstract);
		CHECK_FALSE(inner_header.class_name.is_valid());
	}

	// Navigation: each declaration is found by its identity, and the direct
	// children of a class skip its members' members.
	size_t top = 0;
	for (uint32_t decl = 0; decl < outlined->decls.size(); decl++) {
		CHECK(outlined->find(outlined->decls[decl].id) == decl);
		top += decl > 0 && path_of(tables, *outlined.outline, decl).find('/') == std::string::npos;
	}
	CHECK(outlined->children(0).size() == top);
	CHECK(outlined->heap_bytes() > 0);
}

TEST_CASE("a declaration is known by its file and the names, kinds and ordinals on its path, not by class_name or position") {
	Tables tables;
	// Namesakes of one kind rise in ordinal; another kind counts on its own.
	const Outlined namesakes = outline_of(tables, "var a\nvar a\nfunc a():\n\tpass\nvar a\n");
	std::vector<std::string> ordinals;
	for (uint32_t decl = 1; decl < namesakes->decls.size(); decl++) {
		ordinals.push_back(path_of(tables, *namesakes.outline, decl) + "@" + std::to_string(tables.tables.decl_paths.step(namesakes->decls[decl].id.path).ordinal));
	}
	CHECK(joined(ordinals) == "a:Var@0, a:Var@1, a:Func@0, a:Var@2");

	// Typing `func a` above `var a` leaves the variable's identity.
	const Outlined before = outline_of(tables, "var a := 1\n");
	const Outlined after = outline_of(tables, "func a():\n\tpass\nvar a := 1\n");
	REQUIRE(before->decls.size() == 2);
	REQUIRE(after->decls.size() == 3);
	CHECK(before->decls[1].id == after->decls[2].id);
	CHECK(after->find(before->decls[1].id) == 2);

	// Renaming the class leaves the identities of everything in it.
	const char *const members = "var x\nclass Inner:\n\tfunc y():\n\t\tpass\n";
	const Outlined named = outline_of(tables, std::string("class_name A\n") + members);
	const Outlined renamed = outline_of(tables, std::string("class_name B\n") + members);
	REQUIRE(named->decls.size() == renamed->decls.size());
	for (uint32_t decl = 0; decl < named->decls.size(); decl++) {
		CHECK(named->decls[decl].id == renamed->decls[decl].id);
		CHECK(renamed->find(named->decls[decl].id) == decl);
	}

	// Moving the file changes them.
	const Outlined moved = outline_of(tables, std::string("class_name A\n") + members, "res://moved.pet");
	CHECK(moved->decls[1].id != named->decls[1].id);
	CHECK(named->find(moved->decls[1].id) == outline::NONE);
}

TEST_CASE("whitespace, comments, doc comments and lines inserted above change no fingerprint") {
	const std::string source = R"(class_name Prints
extends Node

## A speed.
@export var speed: float = 1.0
var hits := 0
const LIMIT = 3

func hit(amount: int = 1) -> void:
	hits += amount
	if hits > LIMIT:
		speed = 0.0

func reset() -> void:
	hits = 0

class Inner:
	var depth: int = 2
	func deeper() -> int:
		return depth + 1
)";
	const std::string spaced = R"(class_name   Prints   # the class
extends Node

## Its speed, changed.
## Over two lines.
@export   var speed :  float = 1.0   # spaces
var hits := 0
# a comment on its own line
const LIMIT = 3

func hit(amount : int = 1) -> void:   ## on the line
	hits += amount  # after code

	if hits > LIMIT:
		# inside
		speed = 0.0

func reset() -> void:
	hits = 0

class Inner:
	var depth: int = 2
	func deeper() -> int:
		return depth  +  1
)";
	Tables tables;
	const Outlined original = outline_of(tables, source);
	CHECK_FALSE(original.file->has_errors());
	const std::map<std::string, Fingerprint> prints = prints_of(tables, original);
	CHECK(prints.size() > 10);
	const Outlined respaced = outline_of(tables, spaced);
	CHECK_FALSE(respaced.file->has_errors());
	CHECK(joined(changed(prints, prints_of(tables, respaced))) == "");
	CHECK(doc_of(respaced, decl_at(tables, respaced, "speed:Var")) == " Its speed, changed.\n Over two lines.");

	std::string inserted = "\n\n# above everything\n\n" + source;
	inserted.insert(inserted.find("const LIMIT"), "\n# between\n\n");
	const Outlined shifted = outline_of(tables, inserted);
	CHECK_FALSE(shifted.file->has_errors());
	CHECK(joined(changed(prints, prints_of(tables, shifted))) == "");
}

TEST_CASE("changing a body changes its fingerprint alone, and changing a written type the declaration's shape and the file's") {
	const std::string source = R"(var hits := 0

func hit(amount: int = 1) -> void:
	hits += amount

func reset() -> void:
	hits = 0

class Inner:
	var depth: int = 2
	func deeper() -> int:
		return depth + 1
)";
	Tables tables;
	const std::map<std::string, Fingerprint> prints = prints_of(tables, outline_of(tables, source));

	std::string body = source;
	body.replace(body.find("hits = 0"), 8, "hits = 1");
	CHECK(joined(changed(prints, prints_of(tables, outline_of(tables, body)))) == "body reset:Func FuncBody.0");

	std::string typed = source;
	typed.replace(typed.find("depth: int"), 10, "depth: float");
	CHECK(joined(changed(prints, prints_of(tables, outline_of(tables, typed)))) == "file shape, shape Inner:InnerClass/depth:Var");

	std::string defaulted = source;
	defaulted.replace(defaulted.find("int = 1"), 7, "int = 2");
	CHECK(joined(changed(prints, prints_of(tables, outline_of(tables, defaulted)))) == "body hit:Func ParamDefault.0");

	// A body moved one class deeper starts at another level of spec §2.7.
	const Outlined outer = outline_of(tables, "class A:\n\tfunc f():\n\t\treturn 1\n");
	const Outlined deeper = outline_of(tables, "class A:\n\tclass B:\n\t\tfunc f():\n\t\t\treturn 1\n");
	REQUIRE(outer->bodies.size() == 1);
	REQUIRE(deeper->bodies.size() == 1);
	CHECK(outer->bodies[0].fingerprint != deeper->bodies[0].fingerprint);
}

// Results keyed by a BodyNode carry over to a later version when the body's
// fingerprint is unchanged (cst.h BodyNode), so equal fingerprints must mean
// equal subtrees. Lines are inserted at random places between the members of
// every script of the syntax inputs and the benchmark.
TEST_CASE("after random edits outside bodies, a body keeps its fingerprint exactly when its subtree is the same") {
	const char *const insertions[] = { "\n", "# edited\n", "## edited\n", "var edited_var := 1\n", "func edited_func():\n\tpass\n", "const EDITED = 2\n", "signal edited_signal\n", "enum { EDITED_VALUE }\n" };
	std::mt19937_64 generator(20261218);
	size_t kept = 0;
	size_t changed_bodies = 0;
	for (const SourceFile &source : real_code_sources()) {
		INFO(source.path);
		std::vector<size_t> starts;
		for (size_t at = 0; at <= source.text.size(); at++) {
			if ((at == 0 || source.text[at - 1] == '\n') && (at == source.text.size() || (source.text[at] != '\t' && source.text[at] != ' '))) {
				starts.push_back(at);
			}
		}
		std::vector<size_t> chosen;
		for (int i = 0; i < 3; i++) {
			chosen.push_back(starts[generator() % starts.size()]);
		}
		std::sort(chosen.begin(), chosen.end());
		std::string edited = source.text;
		for (auto at = chosen.rbegin(); at != chosen.rend(); ++at) {
			edited.insert(*at, insertions[generator() % (sizeof(insertions) / sizeof(insertions[0]))]);
		}
		Tables tables;
		const Outlined original = outline_of(tables, source.text);
		const Outlined revised = outline_of(tables, edited);
		std::unordered_map<base::BodyId, uint32_t, base::BodyIdHash> bodies;
		for (uint32_t body = 0; body < original->bodies.size(); body++) {
			bodies.emplace(original->bodies[body].id, body);
		}
		for (const outline::BodyRef &body : revised->bodies) {
			const auto found = bodies.find(body.id);
			if (found == bodies.end()) {
				continue;
			}
			const outline::BodyRef &before = original->bodies[found->second];
			const bool same = subtree_of(*original.file, before.root) == subtree_of(*revised.file, body.root);
			CHECK(same == (before.fingerprint == body.fingerprint));
			(same ? kept : changed_bodies)++;
		}
	}
	CHECK(kept > 1000);
	MESSAGE("bodies kept " << kept << ", changed " << changed_bodies);
}

TEST_CASE("the assigned member names are every assignment's target in five forms, whatever the receiver") {
	const std::string source = R"(var lam := func(): k = 1
var prop: int:
	set(value):
		g = value
func f(x):
	m = 1
	x.n = 2
	o += 3
	p[0] = 4
	q.f = 5
	self.r = 6
	self.s.t = 7
	u.v[0] = 8
	get_w().w = 9
	arr[0].y = 10
	z[1][2] -= 11
)";
	Tables tables;
	const auto assigned_of = [&](const std::string &p_text) {
		const Outlined outlined = outline_of(tables, p_text);
		CHECK_FALSE(outlined.file->has_errors());
		std::vector<std::string> assigned;
		for (const outline::AssignedName &name : outlined->assigned) {
			std::string forms;
			forms += (name.forms & outline::AssignedName::BARE) ? "B" : "";
			forms += (name.forms & outline::AssignedName::MEMBER) ? "M" : "";
			forms += (name.forms & outline::AssignedName::COMPOUND) ? "C" : "";
			forms += (name.forms & outline::AssignedName::SUBSCRIPT) ? "S" : "";
			forms += (name.forms & outline::AssignedName::WRITE_BACK) ? "W" : "";
			assigned.push_back(text_of(tables, name.name) + ":" + forms);
		}
		return joined(assigned);
	};
	// x.n writes back x, q.f q and u.v[0] v and u (spec §3.6); a call's
	// result is no place, so get_w is written back by nothing.
	CHECK(assigned_of(source) == "arr:W, f:M, g:B, k:B, m:B, n:M, o:BC, p:S, q:W, r:M, s:W, t:M, u:W, v:SW, w:M, x:W, y:M, z:CS");
	// Every member after the root and before the last link is written back,
	// also behind a call (player.last_hit.damage = 3 writes back last_hit,
	// spec §3.6); a called member is not.
	CHECK(assigned_of("func h():\n\ta.b.c = 1\n\tself.m.f.g += 1\n\tget_player().last_hit.damage = 3\n\td.e().x = 4\n") == "a:W, b:W, c:M, damage:M, f:W, g:MC, last_hit:W, m:W, x:M");

	const auto print = [&](const std::string &p_body) { return outline_of(tables, "var m\nvar n\nfunc f():\n" + p_body)->assigned_fingerprint; };
	const Fingerprint plain = print("\tm = x\n");
	CHECK(print("\tm += x\n") != plain);
	CHECK(print("\tself.m = x\n") != plain);
	CHECK(print("\tm = x\n\tn = x\n") != plain);
	CHECK(print("\tm = y + 1\n") == plain);
	CHECK(print("\tm = x\n\tm = 2\n") == plain);
	CHECK(print("\tvar local = 3\n\tm = x\n") == plain);
	CHECK(outline_of(tables, "var m\nvar n\nfunc g():\n\tpass\nfunc f():\n\tm = x\n")->assigned_fingerprint == plain);
}

// Sorbet's lesson (rewrite plan B1): a file that fails to parse must not seem
// to delete its declarations. Recovery is by line, so an error in a body ends
// at its Dedent (syntax/parser.h).
TEST_CASE("a syntax error in a function body takes no declaration out of the outline") {
	// The lines of f's body and of the inner g's.
	const auto source = [](const std::string &p_f, const std::string &p_g) {
		return "class_name Kept\nvar a := 1\nfunc f() -> void:\n" + p_f + "\nsignal s\nenum E { X, Y }\nstruct S:\n\tvar field: int\nclass Inner:\n\tvar b := 2\n\tfunc g():\n" + p_g + "\n\tvar c := 3\nconst C = 3\n";
	};
	const auto deeper = [](std::string p_lines) {
		for (size_t at = 0; at < p_lines.size(); at++) {
			if (at == 0 || p_lines[at - 1] == '\n') {
				p_lines.insert(at, "\t");
			}
		}
		return p_lines;
	};
	Tables tables;
	const Outlined clean = outline_of(tables, source("\tpass", "\t\tpass"));
	CHECK_FALSE(clean.file->has_errors());
	const std::string expected = joined(paths_of(tables, clean));
	CHECK(expected == "a:Var, f:Func, s:Signal, E:Enum, E:Enum/X:EnumValue, E:Enum/Y:EnumValue, S:Struct, S:Struct/field:Field, Inner:InnerClass, Inner:InnerClass/b:Var, Inner:InnerClass/g:Func, Inner:InnerClass/c:Var, C:Const");
	const char *const errors[] = {
		"\tx = (1 +",
		"\tx = [1, 2",
		"\tx = {",
		"\tx = = 1",
		"\tif x y:\n\t\tpass",
		"\tvar = 3",
		"\tpass\n\t\t\tpass",
		"\treturn )",
		"\tfor in x:\n\t\tpass",
		"\tmatch x:\n\t\t1 2:\n\t\t\tpass",
		"\tx = func(:\n\t\tpass",
	};
	for (const char *error : errors) {
		for (const std::string &broken : { source(error, "\t\tpass"), source("\tpass", deeper(error)) }) {
			INFO(broken);
			const Outlined outlined = outline_of(tables, broken);
			CHECK(outlined.file->has_errors());
			CHECK(joined(paths_of(tables, outlined)) == expected);
		}
	}
}

// The rules of the old navigation.cpp:330-401 (after GDScript's), with the
// inputs of test_navigation.cpp:243-321 and the comment each declaration took
// there; the outline gives the lines, which documentation then reads.
TEST_CASE("a ## comment documents the declaration it is on or directly above, and the file's class the first block not directly above a member") {
	const std::string source = R"(## A unit.
##
## Moves and [b]fights[/b].
## @tutorial(Moving): https://example.com/move
## @experimental
extends Node

### Signals ###
signal hit
signal died  ## When it dies.

## Its speed,
## in meters.[br][br]Per second.
## @deprecated: Use [member pace].
@export pub var speed := 2.5

## Not of pace.
### Section
var pace := 1.0

## Usage:
## [codeblock]
## if x:
##     go()
## [/codeblock]
func go() -> void:
	pass

## States.
enum State {
	IDLE,  ## Waiting.
	## Moving.
	RUN,
	A, B,  ## Of B only.
}

## A hit.
struct Shot:
	var damage := 1  ## Before armor.

## Inner.
class Inner:
	pass
)";
	Tables tables;
	const Outlined outlined = outline_of(tables, source);
	CHECK(doc_of(outlined, outlined->decls[0]) == " A unit.\n\n Moves and [b]fights[/b].\n @tutorial(Moving): https://example.com/move\n @experimental");
	CHECK(doc_of(outlined, decl_at(tables, outlined, "hit:Signal")).empty());
	CHECK(doc_of(outlined, decl_at(tables, outlined, "died:Signal")) == " When it dies.");
	CHECK(doc_of(outlined, decl_at(tables, outlined, "speed:Var")) == " Its speed,\n in meters.[br][br]Per second.\n @deprecated: Use [member pace].");
	CHECK(doc_of(outlined, decl_at(tables, outlined, "pace:Var")).empty());
	CHECK(doc_of(outlined, decl_at(tables, outlined, "go:Func")) == " Usage:\n [codeblock]\n if x:\n     go()\n [/codeblock]");
	CHECK(doc_of(outlined, decl_at(tables, outlined, "State:Enum")) == " States.");
	CHECK(doc_of(outlined, decl_at(tables, outlined, "State:Enum/IDLE:EnumValue")) == " Waiting.");
	CHECK(doc_of(outlined, decl_at(tables, outlined, "State:Enum/RUN:EnumValue")) == " Moving.");
	CHECK(doc_of(outlined, decl_at(tables, outlined, "State:Enum/A:EnumValue")).empty());
	CHECK(doc_of(outlined, decl_at(tables, outlined, "State:Enum/B:EnumValue")) == " Of B only.");
	CHECK(doc_of(outlined, decl_at(tables, outlined, "Shot:Struct")) == " A hit.");
	CHECK(doc_of(outlined, decl_at(tables, outlined, "Shot:Struct/damage:Field")) == " Before armor.");
	CHECK(doc_of(outlined, decl_at(tables, outlined, "Inner:InnerClass")) == " Inner.");

	// The first comment documents the class only when it is not directly
	// above the first member, whose annotations count as its lines; the
	// editor's [Ignore] puts a @warning_ignore there, under the comment
	// (editor/script/script_text_editor.cpp:380-404; ed1daf0).
	for (const char *member : { "extends Node\n## Of x.\nvar x := 1\n", "extends Node\n## Of x.\n@warning_ignore(\"await_in_assignment\")\nvar x := 1\n" }) {
		INFO(member);
		const Outlined documented = outline_of(tables, member);
		CHECK(doc_of(documented, documented->decls[0]).empty());
		CHECK(doc_of(documented, decl_at(tables, documented, "x:Var")) == " Of x.");
	}

	// test_navigation.cpp:236-241.
	const Outlined interfaces = outline_of(tables, "class_name Doc\nextends Node\n\npub interface Named:\n\tsignal named\n\npub interface Timed:\n\tsignal timeout\n\npub interface Mortal extends Named:\n\tsignal died\n\n## Ends.\npub interface Both extends Named, Timed:\n\tpass\n");
	CHECK(interfaces->decls[0].doc == outline::NONE);
	CHECK(doc_of(interfaces, decl_at(tables, interfaces, "Mortal:Interface")).empty());
	CHECK(doc_of(interfaces, decl_at(tables, interfaces, "Both:Interface")) == " Ends.");
}

// Rewrite plan B1: chains as long as these are parsed and walked on the
// stack every compile thread gets at least.
TEST_CASE("the outline of a 100,000-operand chain and 10,000 elif branches is taken on a 512 KiB stack") {
	std::string source = "var m\nvar x = 1";
	for (int i = 1; i < 100000; i++) {
		source += " + 1";
	}
	source += "\nfunc f(a):\n\tif a:\n\t\tm = 0\n";
	for (int i = 0; i < 10000; i++) {
		source += "\telif a:\n\t\tm = 1\n";
	}
	source += "\telse:\n\t\tm += 2\n";
	Tables tables;
	const std::shared_ptr<const syntax::ParsedFile> file = parse_text(tables, source);
	std::shared_ptr<const outline::Outline> built;
	CHECK(base::run_on_stack(base::TEST_STACK_BYTES, [&] { built = outline::build_outline(*file, tables.tables); }));
	REQUIRE(static_cast<bool>(built));
	const Outlined outlined{ file, built };
	CHECK(joined(paths_of(tables, outlined)) == "m:Var, x:Var, f:Func");
	const outline::Decl &x = decl_at(tables, outlined, "x:Var");
	REQUIRE(x.body_count == 1);
	CHECK(file->tree.kind(built->bodies[x.first_body].root) == syntax::NodeKind::BinaryChain);
	CHECK(joined(roles_of(outlined, decl_at(tables, outlined, "f:Func"))) == "FuncBody.0");
	REQUIRE(built->assigned.size() == 1);
	CHECK(text_of(tables, built->assigned[0].name) == "m");
	CHECK(built->assigned[0].forms == (outline::AssignedName::BARE | outline::AssignedName::COMPOUND));
}

} // namespace petrichor::tests
