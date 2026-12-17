#include "compiler/base/decl_id.h"
#include "compiler/base/diagnostic.h"
#include "compiler/base/stack.h"
#include "compiler/types/type.h"
#include "doctest.h"

#include <algorithm>
#include <atomic>
#include <functional>
#include <map>
#include <numeric>
#include <optional>
#include <random>
#include <set>
#include <string>
#include <thread>
#include <type_traits>
#include <utility>
#include <vector>

namespace {

namespace base = petrichor::compiler::base;
namespace types = petrichor::compiler::types;

using types::BuiltinType;
using types::ClassRef;
using types::FunctionShape;
using types::SignalField;
using types::TypeId;
using types::TypeKind;
using types::TypeMemo;
using types::TypeTable;

// A type comes only from a table, and the error type only with a proof that
// its error was reported (target architecture §14).
template <typename Table, typename = void>
struct ErrorWithoutProof : std::false_type {};
template <typename Table>
struct ErrorWithoutProof<Table, std::void_t<decltype(std::declval<Table &>().error())>> : std::true_type {};
template <typename Table, typename = void>
struct ErrorWithProof : std::false_type {};
template <typename Table>
struct ErrorWithProof<Table, std::void_t<decltype(std::declval<Table &>().error(std::declval<base::ErrorReported>()))>> : std::true_type {};

static_assert(!std::is_default_constructible<TypeId>::value, "there is no TypeId of no type");
static_assert(!std::is_constructible<TypeId, uint32_t>::value, "a TypeId is not made from an integer");
static_assert(ErrorWithProof<TypeTable>::value, "the error type is made with a proof");
static_assert(!ErrorWithoutProof<TypeTable>::value, "and only with one");
static_assert(!std::is_default_constructible<base::ErrorReported>::value, "a proof comes only from a sink");
static_assert(!std::is_constructible<base::ErrorReported, bool>::value, "a proof is not made from a bool");

base::ErrorReported reported(base::DiagnosticSink &r_sink) {
	return r_sink.error(base::Location{}, "An error that is reported.");
}

// A project's interners, and the declarations the tests name.
struct Project {
	base::ProjectTables tables;

	base::NameId name(const std::string &p_text) { return tables.names.intern(p_text); }
	// The declaration reached from the class of the file `p_path` by `p_steps`.
	base::DeclId decl(const std::string &p_path, const std::vector<std::pair<std::string, base::DeclKind>> &p_steps = {}) {
		base::DeclPathId path = tables.decl_paths.root();
		for (const auto &[step, kind] : p_steps) {
			path = tables.decl_paths.intern(base::DeclStep{ path, name(step), kind, 0 });
		}
		return base::DeclId{ tables.paths.intern(p_path), path };
	}
};

// The class_name of each file as S3 knows them; other files go by their path.
struct ShownNames : types::ClassNames {
	const base::ProjectTables &tables;
	std::map<std::string, std::string> class_names; // by path

	explicit ShownNames(const base::ProjectTables &p_tables) :
			tables(p_tables) {}
	std::string file_class(base::FileId p_file) const override {
		const std::string path(tables.paths.text(p_file));
		const auto found = class_names.find(path);
		return found != class_names.end() ? found->second : path;
	}
};

// A type described by indices rather than ids, so that any table can make it.
struct Recipe {
	TypeKind kind = TypeKind::Void;
	// Builtin: the BuiltinType. Class: a name (engine) or declaration
	// (script). Unsupported: a name. Interface, Struct, Enum, Parameter,
	// Applied: a declaration. EngineEnum: the owner's name, NAMES for none.
	// Function: how many may be left out.
	uint32_t value = 0;
	// Class: 1 for a script. EngineEnum: the name. Function: 1 for async.
	// Parameter: the index.
	uint32_t other = 0;
	std::vector<uint32_t> parts; // earlier recipes; a Function's result last
	std::vector<uint32_t> fields; // SignalArgs: a name for each part
};

constexpr uint32_t NAMES = 40;
constexpr uint32_t DECLS = 30;

// The names and declarations of recipes, as one project interns them.
struct Inputs {
	std::vector<base::NameId> names = std::vector<base::NameId>(NAMES);
	std::vector<base::DeclId> decls = std::vector<base::DeclId>(DECLS);
};

// With `p_scrambled`, other names, paths and declarations are interned first
// and these in reverse, so that every interned id differs from an unscrambled
// project's.
Inputs inputs(Project &r_project, bool p_scrambled) {
	if (p_scrambled) {
		for (int i = 0; i < 50; i++) {
			r_project.decl("res://decoy" + std::to_string(i) + ".pet", { { "Decoy" + std::to_string(i), base::DeclKind::Struct } });
		}
	}
	const base::DeclKind kinds[] = { base::DeclKind::InnerClass, base::DeclKind::Struct, base::DeclKind::Enum, base::DeclKind::Interface };
	Inputs made;
	for (uint32_t k = 0; k < NAMES; k++) {
		const uint32_t i = p_scrambled ? NAMES - 1 - k : k;
		made.names[i] = r_project.name("Name" + std::to_string(i));
	}
	for (uint32_t k = 0; k < DECLS; k++) {
		const uint32_t i = p_scrambled ? DECLS - 1 - k : k;
		std::vector<std::pair<std::string, base::DeclKind>> steps;
		if (i % 3 == 1) {
			steps.push_back({ "Inner" + std::to_string(i), base::DeclKind::InnerClass });
		}
		if (i % 3 != 0) {
			steps.push_back({ "D" + std::to_string(i), kinds[i % 4] });
		}
		made.decls[i] = r_project.decl("res://f" + std::to_string(i % 7) + ".pet", steps);
	}
	return made;
}

// `p_count` recipes of every kind, each composite of earlier ones.
std::vector<Recipe> recipes(uint32_t p_count, uint32_t p_seed) {
	std::mt19937 random(p_seed);
	const auto below = [&](uint32_t p_bound) { return uint32_t(random() % p_bound); };
	std::vector<Recipe> made(4);
	made[1].kind = TypeKind::Variant;
	made[2].kind = TypeKind::NoneLiteral;
	made[3].kind = TypeKind::Error;
	while (made.size() < p_count) {
		Recipe recipe;
		recipe.kind = TypeKind(below(uint32_t(TypeKind::Applied) + 1));
		const auto part = [&] { recipe.parts.push_back(below(uint32_t(made.size()))); };
		switch (recipe.kind) {
			case TypeKind::Builtin:
				recipe.value = 1 + below(uint32_t(BuiltinType::PackedVector4Array));
				if (recipe.value == 24) {
					recipe.value = uint32_t(BuiltinType::Callable);
				}
				break;
			case TypeKind::Unsupported:
				recipe.value = below(NAMES);
				break;
			case TypeKind::Class:
				recipe.other = below(2);
				recipe.value = below(recipe.other ? DECLS : NAMES);
				break;
			case TypeKind::Interface:
			case TypeKind::Struct:
			case TypeKind::Enum:
				recipe.value = below(DECLS);
				break;
			case TypeKind::EngineEnum:
				recipe.value = below(NAMES + 1);
				recipe.other = below(NAMES);
				break;
			case TypeKind::Option:
			case TypeKind::Array:
			case TypeKind::PackedScene:
			case TypeKind::Task:
			case TypeKind::Settled:
				part();
				break;
			case TypeKind::Dictionary:
			case TypeKind::Result:
				part();
				part();
				break;
			case TypeKind::Function: {
				const uint32_t params = below(4);
				for (uint32_t i = 0; i <= params; i++) {
					part();
				}
				recipe.value = below(params + 1);
				recipe.other = below(2);
				break;
			}
			case TypeKind::Signal:
				for (uint32_t i = below(4); i > 0; i--) {
					part();
				}
				break;
			case TypeKind::SignalArgs:
				for (uint32_t i = 1 + below(3); i > 0; i--) {
					part();
					recipe.fields.push_back(below(NAMES));
				}
				break;
			case TypeKind::Parameter:
				recipe.value = below(DECLS);
				recipe.other = below(3);
				break;
			case TypeKind::Applied:
				recipe.value = below(DECLS);
				for (uint32_t i = 1 + below(3); i > 0; i--) {
					part();
				}
				break;
			default:
				break;
		}
		made.push_back(recipe);
	}
	return made;
}

TypeId make_one(TypeTable &r_table, const Inputs &p_inputs, base::ErrorReported p_proof, const Recipe &p_recipe, const std::vector<TypeId> &p_parts) {
	const std::vector<base::NameId> &names = p_inputs.names;
	const std::vector<base::DeclId> &decls = p_inputs.decls;
	switch (p_recipe.kind) {
		case TypeKind::Void:
			return r_table.void_type();
		case TypeKind::Builtin:
			return r_table.builtin(BuiltinType(p_recipe.value));
		case TypeKind::Variant:
			return r_table.variant();
		case TypeKind::Error:
			return r_table.error(p_proof);
		case TypeKind::NoneLiteral:
			return r_table.none_literal();
		case TypeKind::Unsupported:
			return r_table.unsupported(names[p_recipe.value]);
		case TypeKind::Class:
			return r_table.class_type(p_recipe.other ? ClassRef::of_script(decls[p_recipe.value]) : ClassRef::of_engine(names[p_recipe.value]));
		case TypeKind::Interface:
			return r_table.interface_type(decls[p_recipe.value]);
		case TypeKind::Struct:
			return r_table.struct_type(decls[p_recipe.value]);
		case TypeKind::Enum:
			return r_table.enum_type(decls[p_recipe.value]);
		case TypeKind::EngineEnum:
			return r_table.engine_enum(p_recipe.value < NAMES ? names[p_recipe.value] : base::NameId(), names[p_recipe.other]);
		case TypeKind::Option:
			return r_table.option(p_parts[0]);
		case TypeKind::Array:
			return r_table.array(p_parts[0]);
		case TypeKind::Dictionary:
			return r_table.dictionary(p_parts[0], p_parts[1]);
		case TypeKind::PackedScene:
			return r_table.packed_scene(p_parts[0]);
		case TypeKind::Result:
			return r_table.result(p_parts[0], p_parts[1]);
		case TypeKind::Task:
			return r_table.task(p_parts[0]);
		case TypeKind::Settled:
			return r_table.settled(p_parts[0]);
		case TypeKind::Function:
			return r_table.function(FunctionShape{ std::vector<TypeId>(p_parts.begin(), p_parts.end() - 1), p_recipe.value, p_parts.back(), p_recipe.other != 0 });
		case TypeKind::Signal:
			return r_table.signal(p_parts);
		case TypeKind::SignalArgs: {
			std::vector<SignalField> fields;
			for (size_t i = 0; i < p_parts.size(); i++) {
				fields.push_back(SignalField{ names[p_recipe.fields[i]], p_parts[i] });
			}
			return r_table.signal_args(fields);
		}
		case TypeKind::Parameter:
			return r_table.parameter(decls[p_recipe.value], p_recipe.other);
		case TypeKind::Applied:
			return r_table.applied(decls[p_recipe.value], p_parts);
	}
	return r_table.void_type();
}

// Makes recipe `p_index`, and first those it is made of that are not made yet.
TypeId make(TypeTable &r_table, const Inputs &p_inputs, base::ErrorReported p_proof, const std::vector<Recipe> &p_recipes, uint32_t p_index, std::vector<std::optional<TypeId>> &r_made) {
	if (!r_made[p_index]) {
		std::vector<TypeId> parts;
		for (uint32_t part : p_recipes[p_index].parts) {
			parts.push_back(make(r_table, p_inputs, p_proof, p_recipes, part, r_made));
		}
		r_made[p_index] = make_one(r_table, p_inputs, p_proof, p_recipes[p_index], parts);
	}
	return *r_made[p_index];
}

// Makes all of `p_recipes` on `p_threads` threads at once, each in its own
// order, and gives what each thread got, by recipe.
std::vector<std::vector<std::optional<TypeId>>> make_on_threads(TypeTable &r_table, const Inputs &p_inputs, const std::vector<Recipe> &p_recipes, int p_threads) {
	std::vector<std::vector<std::optional<TypeId>>> made(p_threads, std::vector<std::optional<TypeId>>(p_recipes.size()));
	std::atomic<int> starting{ p_threads };
	std::vector<std::thread> threads;
	for (int t = 0; t < p_threads; t++) {
		threads.emplace_back([&, t] {
			base::DiagnosticSink sink;
			const base::ErrorReported proof = reported(sink);
			std::vector<uint32_t> order(p_recipes.size());
			std::iota(order.begin(), order.end(), 0);
			if (t % 2 == 1) {
				std::reverse(order.begin(), order.end());
			} else if (t > 0) {
				std::shuffle(order.begin(), order.end(), std::mt19937(uint32_t(t)));
			}
			starting.fetch_sub(1);
			while (starting.load() > 0) {
				std::this_thread::yield();
			}
			for (uint32_t index : order) {
				make(r_table, p_inputs, proof, p_recipes, index, made[t]);
			}
		});
	}
	for (std::thread &thread : threads) {
		thread.join();
	}
	return made;
}

} // namespace

TEST_CASE("a structure has one type id, and other structures other ids, of every kind") {
	Project project;
	TypeTable table(project.tables);
	ShownNames names(project.tables);
	base::DiagnosticSink sink;
	const base::ErrorReported proof = reported(sink);
	const TypeId integer = table.builtin(BuiltinType::Int);
	const TypeId text = table.builtin(BuiltinType::String);
	const TypeId none = table.void_type();
	const base::NameId node = project.name("Node");
	const base::NameId process_mode = project.name("ProcessMode");
	const base::DeclId player = project.decl("res://player.pet");
	const base::DeclId hit = project.decl("res://player.pet", { { "Hit", base::DeclKind::Struct } });
	const base::DeclId box = project.decl("res://box.pet", { { "Box", base::DeclKind::Struct } });
	// Neighbours differ in one part.
	const std::vector<std::function<TypeId()>> makers = {
		[&] { return table.void_type(); },
		[&] { return table.variant(); },
		[&] { return table.none_literal(); },
		[&] { return table.error(proof); },
		[&] { return integer; },
		[&] { return table.builtin(BuiltinType::Float); },
		[&] { return table.builtin(BuiltinType::Array); },
		[&] { return table.builtin(BuiltinType::Callable); },
		[&] { return table.builtin(BuiltinType::PackedVector4Array); },
		[&] { return table.unsupported(project.name("AudioFrame *")); },
		[&] { return table.unsupported(node); },
		[&] { return table.class_type(ClassRef::of_engine(node)); },
		[&] { return table.class_type(ClassRef::of_engine(project.name("Node2D"))); },
		[&] { return table.class_type(ClassRef::of_script(player)); },
		[&] { return table.class_type(ClassRef::of_script(hit)); },
		[&] { return table.interface_type(hit); },
		[&] { return table.struct_type(hit); },
		[&] { return table.enum_type(hit); },
		[&] { return table.struct_type(box); },
		[&] { return table.engine_enum(node, process_mode); },
		[&] { return table.engine_enum(base::NameId(), process_mode); },
		[&] { return table.engine_enum(project.name("Node2D"), process_mode); },
		[&] { return table.option(integer); },
		[&] { return table.option(table.option(integer)); },
		[&] { return table.option(table.variant()); },
		[&] { return table.array(integer); },
		[&] { return table.array(table.option(integer)); },
		[&] { return table.dictionary(text, integer); },
		[&] { return table.dictionary(integer, text); },
		[&] { return table.packed_scene(table.class_type(ClassRef::of_engine(node))); },
		[&] { return table.result(integer, text); },
		[&] { return table.result(text, integer); },
		[&] { return table.task(integer); },
		[&] { return table.task(none); },
		[&] { return table.settled(integer); },
		[&] { return table.settled(none); },
		[&] { return table.function(FunctionShape{ { integer, text }, 0, none, false }); },
		[&] { return table.function(FunctionShape{ { integer, text }, 1, none, false }); },
		[&] { return table.function(FunctionShape{ { integer, text }, 2, none, false }); },
		[&] { return table.function(FunctionShape{ { integer, text }, 0, none, true }); },
		[&] { return table.function(FunctionShape{ { integer, text }, 0, integer, false }); },
		[&] { return table.function(FunctionShape{ { text, integer }, 0, none, false }); },
		[&] { return table.function(FunctionShape{ { integer }, 0, none, false }); },
		[&] { return table.function(FunctionShape{ {}, 0, integer, false }); },
		[&] { return table.signal({ integer, text }); },
		[&] { return table.signal({ integer }); },
		[&] { return table.signal({}); },
		[&] { return table.signal_args({ { project.name("a"), integer }, { project.name("b"), text } }); },
		[&] { return table.signal_args({ { project.name("a"), integer }, { project.name("c"), text } }); },
		[&] { return table.signal_args({ { project.name("a"), integer }, { project.name("b"), integer } }); },
		[&] { return table.parameter(box, 0); },
		[&] { return table.parameter(box, 1); },
		[&] { return table.parameter(hit, 0); },
		[&] { return table.applied(box, { integer }); },
		[&] { return table.applied(box, { text }); },
		[&] { return table.applied(box, { integer, integer }); },
		[&] { return table.applied(hit, { integer }); },
	};
	std::vector<TypeId> first;
	for (const auto &maker : makers) {
		first.push_back(maker());
	}
	std::set<uint32_t> ids;
	std::set<TypeKind> kinds;
	for (size_t i = 0; i < makers.size(); i++) {
		INFO("type ", i, ": ", table.display(first[i], names));
		CHECK(makers[i]() == first[i]);
		ids.insert(first[i].index());
		kinds.insert(table.kind(first[i]));
	}
	CHECK(ids.size() == makers.size());
	CHECK(kinds.size() == size_t(TypeKind::Applied) + 1);

	// T?? keeps both levels (spec §3.4); what a function type may leave out
	// and whether it is async are part of it (spec §3.11).
	CHECK(table.option(table.option(integer)) != table.option(integer));
	CHECK(table.child(table.option(table.option(integer)), 0) == table.option(integer));
	CHECK(table.function(FunctionShape{ { integer }, 1, none, false }) != table.function(FunctionShape{ { integer }, 0, none, false }));
	CHECK(table.function(FunctionShape{ { integer }, 0, none, true }) != table.function(FunctionShape{ { integer }, 0, none, false }));
}

TEST_CASE("a type gives back what it was made of") {
	Project project;
	TypeTable table(project.tables);
	const TypeId integer = table.builtin(BuiltinType::Int);
	const TypeId text = table.builtin(BuiltinType::String);

	// Each built-in type, the fixed leaves made with the table among them.
	std::set<uint32_t> builtins;
	for (uint32_t value = uint32_t(BuiltinType::Bool); value <= uint32_t(BuiltinType::PackedVector4Array); value++) {
		if (value != 24) {
			const TypeId type = table.builtin(BuiltinType(value));
			CHECK(table.kind(type) == TypeKind::Builtin);
			CHECK(uint32_t(table.builtin_of(type)) == value);
			builtins.insert(type.index());
		}
	}
	CHECK(builtins.size() == 37);
	CHECK(table.kind(table.void_type()) == TypeKind::Void);
	CHECK(table.kind(table.variant()) == TypeKind::Variant);
	CHECK(table.kind(table.none_literal()) == TypeKind::NoneLiteral);
	uint32_t count = 1;
	table.children(integer, count);
	CHECK(count == 0);

	const TypeId function = table.function(FunctionShape{ { integer, text }, 1, integer, true });
	const FunctionShape shape = table.function_shape(function);
	CHECK(shape.params == std::vector<TypeId>{ integer, text });
	CHECK(shape.optional == 1);
	CHECK(shape.result == integer);
	CHECK(shape.is_async);
	const TypeId *children = table.children(function, count);
	REQUIRE(count == 3);
	CHECK(children[0] == integer);
	CHECK(children[1] == text);
	CHECK(children[2] == integer);
	CHECK(table.child(table.dictionary(text, integer), 0) == text);
	CHECK(table.child(table.result(text, integer), 1) == integer);

	const base::NameId node = project.name("Node");
	const base::DeclId player = project.decl("res://player.pet");
	const base::DeclId box = project.decl("res://player.pet", { { "Box", base::DeclKind::Struct } });
	CHECK(table.class_of(table.class_type(ClassRef::of_engine(node))) == ClassRef::of_engine(node));
	CHECK(table.class_of(table.class_type(ClassRef::of_script(player))) == ClassRef::of_script(player));
	CHECK(table.decl_of(table.interface_type(box)) == box);
	CHECK(table.decl_of(table.struct_type(box)) == box);
	CHECK(table.decl_of(table.enum_type(box)) == box);
	CHECK(table.decl_of(table.parameter(box, 2)) == box);
	CHECK(table.parameter_index(table.parameter(box, 2)) == 2);
	CHECK(table.decl_of(table.applied(box, { text })) == box);
	const TypeId mode = table.engine_enum(node, project.name("ProcessMode"));
	CHECK(table.engine_owner(mode) == node);
	CHECK(table.engine_name(mode) == project.name("ProcessMode"));
	CHECK(!table.engine_owner(table.engine_enum(base::NameId(), project.name("Key"))).is_valid());
	CHECK(table.engine_name(table.unsupported(project.name("AudioFrame *"))) == project.name("AudioFrame *"));
	const std::vector<SignalField> fields = table.signal_fields(table.signal_args({ { project.name("level"), integer }, { project.name("text"), text } }));
	REQUIRE(fields.size() == 2);
	CHECK(fields[0].name == project.name("level"));
	CHECK(fields[0].type == integer);
	CHECK(fields[1].name == project.name("text"));
	CHECK(fields[1].type == text);
}

TEST_CASE("flags follow from the children; two levels are an Option of an Option or of Variant (spec §3.4)") {
	Project project;
	TypeTable table(project.tables);
	base::DiagnosticSink sink;
	const TypeId integer = table.builtin(BuiltinType::Int);
	const TypeId text = table.builtin(BuiltinType::String);
	const TypeId broken = table.error(reported(sink));
	const base::DeclId box = project.decl("res://box.pet", { { "Box", base::DeclKind::Struct } });

	CHECK(table.flags(integer) == 0);
	CHECK(table.flags(broken) == types::CONTAINS_ERROR);
	CHECK(table.flags(table.array(table.dictionary(text, broken))) == types::CONTAINS_ERROR);
	CHECK(table.flags(table.function(FunctionShape{ { integer }, 0, broken, false })) == types::CONTAINS_ERROR);
	CHECK(table.flags(table.array(table.none_literal())) == types::CONTAINS_NONE_LITERAL);
	CHECK(table.flags(table.applied(box, { table.parameter(box, 0) })) == types::CONTAINS_PARAMETER);
	CHECK(table.flags(table.dictionary(text, table.variant())) == types::CONTAINS_VARIANT);
	CHECK(table.flags(table.signal_args({ { project.name("a"), broken }, { project.name("b"), table.none_literal() } })) == (types::CONTAINS_ERROR | types::CONTAINS_NONE_LITERAL));

	CHECK(table.flags(table.option(integer)) == 0);
	CHECK(table.flags(table.option(table.option(integer))) == types::TWO_LEVEL);
	CHECK(table.flags(table.option(table.option(table.option(integer)))) == types::TWO_LEVEL);
	CHECK(table.flags(table.option(table.variant())) == (types::TWO_LEVEL | types::CONTAINS_VARIANT));
	CHECK(table.flags(table.array(table.option(table.option(integer)))) == 0);
	CHECK(table.flags(table.option(table.array(table.option(integer)))) == 0);
}

TEST_CASE("every child of a type has a smaller id than the type") {
	Project project;
	TypeTable table(project.tables);
	base::DiagnosticSink sink;
	const base::ErrorReported proof = reported(sink);
	const Inputs given = inputs(project, false);
	const std::vector<Recipe> batch = recipes(20000, 3);
	std::vector<std::optional<TypeId>> made(batch.size());
	size_t later = 0;
	for (uint32_t i = 0; i < batch.size(); i++) {
		const TypeId type = make(table, given, proof, batch, i, made);
		uint32_t count = 0;
		const TypeId *children = table.children(type, count);
		for (uint32_t c = 0; c < count; c++) {
			later += children[c].index() >= type.index();
		}
	}
	CHECK(later == 0);
}

TEST_CASE("threads that make the same types at once get the same ids") {
	Project project;
	const Inputs given = inputs(project, false);
	TypeTable table(project.tables);
	const std::vector<Recipe> batch = recipes(6000, 7);
	const auto made = make_on_threads(table, given, batch, 8);
	size_t differing = 0;
	for (size_t i = 0; i < batch.size(); i++) {
		for (const auto &thread : made) {
			differing += *thread[i] != *made[0][i];
		}
	}
	CHECK(differing == 0);
}

TEST_CASE("a reader reads the same entries while other threads add types") {
	Project project;
	const Inputs given = inputs(project, false);
	TypeTable table(project.tables);
	ShownNames names(project.tables);
	base::DiagnosticSink sink;
	const base::ErrorReported proof = reported(sink);
	const std::vector<Recipe> batch = recipes(300, 11);
	std::vector<std::optional<TypeId>> made(batch.size());
	struct Seen {
		TypeId type;
		TypeKind kind;
		uint16_t flags;
		const base::Fingerprint *fingerprint;
		base::Fingerprint value;
		const TypeId *children;
		std::vector<TypeId> child_ids;
		std::string shown;
	};
	std::vector<Seen> seen;
	for (uint32_t i = 0; i < batch.size(); i++) {
		const TypeId type = make(table, given, proof, batch, i, made);
		uint32_t count = 0;
		const TypeId *children = table.children(type, count);
		seen.push_back(Seen{ type, table.kind(type), table.flags(type), &table.fingerprint(type), table.fingerprint(type), children, std::vector<TypeId>(children, children + count), table.display(type, names) });
	}
	// Past the first blocks of storage, which then must not move.
	constexpr int WRITERS = 4;
	constexpr uint32_t ADDED = 6000;
	std::vector<base::NameId> fresh;
	for (uint32_t i = 0; i < WRITERS * ADDED; i++) {
		fresh.push_back(project.name("Fresh" + std::to_string(i)));
	}
	const uint32_t before = table.size();
	std::atomic<int> writing{ WRITERS };
	std::atomic<size_t> changed{ 0 };
	std::atomic<size_t> passes{ 0 };
	const auto read = [&] {
		do {
			for (const Seen &each : seen) {
				uint32_t count = 0;
				const TypeId *children = table.children(each.type, count);
				const bool same = table.kind(each.type) == each.kind && table.flags(each.type) == each.flags && &table.fingerprint(each.type) == each.fingerprint && table.fingerprint(each.type) == each.value && children == each.children && std::vector<TypeId>(children, children + count) == each.child_ids && table.display(each.type, names) == each.shown;
				changed += !same;
			}
			passes++;
		} while (writing.load() > 0);
	};
	std::vector<std::thread> threads;
	for (int w = 0; w < WRITERS; w++) {
		threads.emplace_back([&, w] {
			for (uint32_t i = 0; i < ADDED; i++) {
				table.array(table.class_type(ClassRef::of_engine(fresh[w * ADDED + i])));
			}
			writing--;
		});
	}
	threads.emplace_back(read);
	threads.emplace_back(read);
	for (std::thread &thread : threads) {
		thread.join();
	}
	CHECK(changed.load() == 0);
	CHECK(passes.load() >= 2);
	CHECK(table.size() == before + 2 * WRITERS * ADDED);
}

TEST_CASE("fingerprints are of structure and text: equal across tables, orders of making and threads") {
	const std::vector<Recipe> batch = recipes(4000, 23);

	Project first_project;
	const Inputs first_given = inputs(first_project, false);
	TypeTable first(first_project.tables);
	ShownNames first_names(first_project.tables);
	base::DiagnosticSink sink;
	const base::ErrorReported proof = reported(sink);
	std::vector<std::optional<TypeId>> first_made(batch.size());
	for (uint32_t i = 0; i < batch.size(); i++) {
		make(first, first_given, proof, batch, i, first_made);
	}

	// Another project whose names, paths and declarations have other ids, and
	// a table that holds other types first.
	Project second_project;
	const Inputs second_given = inputs(second_project, true);
	TypeTable second(second_project.tables);
	ShownNames second_names(second_project.tables);
	for (uint32_t i = 0; i < 300; i++) {
		second.array(second.class_type(ClassRef::of_engine(second_project.name("Other" + std::to_string(i)))));
	}
	const auto second_made = make_on_threads(second, second_given, batch, 8);

	size_t differing_ids = 0;
	size_t differing = 0;
	size_t shown_differently = 0;
	std::map<base::Fingerprint, uint32_t> by_fingerprint;
	size_t shared = 0;
	for (size_t i = 0; i < batch.size(); i++) {
		const TypeId a = *first_made[i];
		differing_ids += a.index() != second_made[0][i]->index();
		for (const auto &thread : second_made) {
			differing += first.fingerprint(a) != second.fingerprint(*thread[i]);
			shown_differently += first.display(a, first_names) != second.display(*thread[i], second_names);
		}
		// One fingerprint for each structure, so for each id.
		const auto [found, added] = by_fingerprint.emplace(first.fingerprint(a), a.index());
		shared += !added && found->second != a.index();
	}
	CHECK(differing_ids > 0);
	CHECK(differing == 0);
	CHECK(shown_differently == 0);
	CHECK(shared == 0);
}

TEST_CASE("types are shown as source writes them and messages name them (spec §2.4, §3.4, §8.4, §9.1)") {
	Project project;
	TypeTable table(project.tables);
	ShownNames names(project.tables);
	names.class_names = { { "res://enemy.pet", "Enemy" }, { "res://level.pet", "Level" }, { "res://combat.pet", "Combat" }, { "res://net.pet", "Net" } };
	const auto shown = [&](TypeId p_type) { return table.display(p_type, names); };
	const TypeId none = table.void_type();
	const TypeId integer = table.builtin(BuiltinType::Int);
	const TypeId floating = table.builtin(BuiltinType::Float);
	const TypeId boolean = table.builtin(BuiltinType::Bool);
	const TypeId text = table.builtin(BuiltinType::String);
	const TypeId enemy = table.class_type(ClassRef::of_script(project.decl("res://enemy.pet")));
	const TypeId level = table.class_type(ClassRef::of_script(project.decl("res://level.pet")));
	const TypeId node = table.class_type(ClassRef::of_engine(project.name("Node")));
	const TypeId node3d = table.class_type(ClassRef::of_engine(project.name("Node3D")));

	// Function types (spec §2.4); the ? of a nullable one goes outside
	// parentheses, as one without them belongs to the result.
	CHECK(shown(table.function(FunctionShape{ { integer, node3d }, 0, none, false })) == "func(int, Node3D)");
	CHECK(shown(table.function(FunctionShape{ { enemy }, 0, floating, false })) == "func(Enemy) -> float");
	CHECK(shown(table.function(FunctionShape{ { integer, text }, 1, none, false })) == "func(int, String = ...)");
	CHECK(shown(table.function(FunctionShape{ { text }, 0, level, true })) == "async func(String) -> Level");
	CHECK(shown(table.option(table.function(FunctionShape{ { enemy }, 0, boolean, false }))) == "(func(Enemy) -> bool)?");
	CHECK(shown(table.function(FunctionShape{ {}, 0, table.option(integer), false })) == "func() -> int?");
	CHECK(shown(table.option(table.function(FunctionShape{ {}, 0, table.option(integer), false }))) == "(func() -> int?)?");

	// Options keep their levels (spec §3.4, §3.13).
	CHECK(shown(table.array(table.option(enemy))) == "Array[Enemy?]");
	CHECK(shown(table.option(table.option(enemy))) == "Enemy??");
	CHECK(shown(table.option(table.variant())) == "Variant?");

	// Containers and the standard generic types (spec §3.5, §3.13, §7.4, §9.1, §9.2),
	// the standard declarations by their names alone.
	const TypeId conversion_error = table.struct_type(project.decl(types::PRELUDE, { { "ConversionError", base::DeclKind::Struct } }));
	const TypeId cancel_reason = table.enum_type(project.decl(types::PRELUDE, { { "CancelReason", base::DeclKind::Enum } }));
	const TypeId init_message = table.struct_type(project.decl("res://net.pet", { { "InitMessage", base::DeclKind::Struct } }));
	CHECK(shown(table.dictionary(text, table.variant())) == "Dictionary[String, Variant]");
	CHECK(shown(table.result(init_message, conversion_error)) == "Result[Net.InitMessage, ConversionError]");
	CHECK(shown(table.task(none)) == "Task[void]");
	CHECK(shown(table.task(level)) == "Task[Level]");
	CHECK(shown(table.settled(integer)) == "Settled[int]");
	CHECK(shown(cancel_reason) == "CancelReason");
	CHECK(shown(table.packed_scene(enemy)) == "PackedScene[Enemy]");
	CHECK(shown(table.builtin(BuiltinType::Array)) == "Array");
	CHECK(shown(table.builtin(BuiltinType::PackedVector4Array)) == "PackedVector4Array");

	// A script's types by the class_name of its file or else its path, then
	// the names inside it (spec §8.4).
	CHECK(shown(table.struct_type(project.decl("res://combat.pet", { { "Hit", base::DeclKind::Struct } }))) == "Combat.Hit");
	CHECK(shown(table.class_type(ClassRef::of_script(project.decl("res://units/camera.pet")))) == "res://units/camera.pet");
	CHECK(shown(table.class_type(ClassRef::of_script(project.decl("res://units/camera.pet", { { "Leaf", base::DeclKind::InnerClass } })))) == "res://units/camera.pet.Leaf");
	CHECK(shown(table.enum_type(project.decl("res://combat.pet", { { "Unit", base::DeclKind::InnerClass }, { "Kind", base::DeclKind::Enum } }))) == "Combat.Unit.Kind");
	CHECK(shown(table.interface_type(project.decl("res://combat.pet", { { "Damageable", base::DeclKind::Interface } }))) == "Combat.Damageable");

	// Engine enums: of a class (tests/compiler/test_types.cpp:55) or global (spec §3.7).
	CHECK(shown(table.engine_enum(project.name("Node"), project.name("ProcessMode"))) == "Node.ProcessMode");
	CHECK(shown(table.engine_enum(base::NameId(), project.name("MouseButton"))) == "MouseButton");

	// As the old compiler's messages print them: test_classes.cpp:614,
	// test_coroutines.cpp:66 and 99, test_lambdas.cpp:58, 75 and 121,
	// test_types.cpp:40 (whose source writes Task[int]?), types.cpp:61-68 and 97-99.
	CHECK(shown(table.signal({ node })) == "Signal(Node)");
	CHECK(shown(table.function(FunctionShape{ { integer }, 0, integer, true })) == "async func(int) -> int");
	CHECK(shown(table.signal_args({ { project.name("level"), integer }, { project.name("text"), text } })) == "await Signal(level: int, text: String)");
	CHECK(shown(table.function(FunctionShape{ { integer }, 1, none, false })) == "func(int = ...)");
	CHECK(shown(table.function(FunctionShape{ { text, boolean }, 1, none, false })) == "func(String, bool = ...)");
	CHECK(shown(table.option(table.function(FunctionShape{ { integer }, 0, none, false }))) == "(func(int))?");
	CHECK(shown(table.option(table.task(integer))) == "Task[int]?");
	CHECK(shown(table.none_literal()) == "None");
	CHECK(shown(none) == "void");
	base::DiagnosticSink sink;
	CHECK(shown(table.error(reported(sink))) == "<error>");
	CHECK(shown(table.unsupported(project.name("AudioFrame *"))) == "AudioFrame *");
}

TEST_CASE("a memo computes each type once, after its children") {
	Project project;
	TypeTable table(project.tables);
	// Each level a Dictionary of the level below as key and value: level n
	// written out has 2^(n + 1) - 1 types in it, but is n + 1 types.
	std::vector<TypeId> levels = { table.builtin(BuiltinType::Int) };
	for (int i = 0; i < 40; i++) {
		levels.push_back(table.dictionary(levels.back(), levels.back()));
	}
	TypeMemo<uint64_t> written;
	uint32_t calls = 0;
	const auto count = [&](const TypeTable &p_table, TypeId p_type, const TypeMemo<uint64_t> &p_memo) {
		calls++;
		uint64_t nodes = 1;
		uint32_t children_count = 0;
		const TypeId *children = p_table.children(p_type, children_count);
		for (uint32_t i = 0; i < children_count; i++) {
			nodes += p_memo.at(children[i]);
		}
		return nodes;
	};
	CHECK(written.get(table, levels[20], count) == (uint64_t(1) << 21) - 1);
	CHECK(calls == 21);
	CHECK(written.get(table, levels[40], count) == (uint64_t(1) << 41) - 1);
	CHECK(calls == 41);
	CHECK(written.get(table, levels[40], count) == (uint64_t(1) << 41) - 1);
	CHECK(calls == 41);
	CHECK(written.at(levels[10]) == (uint64_t(1) << 11) - 1);

	// A memo of bool, whose std::vector gives no references.
	const TypeId text = table.builtin(BuiltinType::String);
	TypeMemo<bool> has_option;
	const auto option_inside = [](const TypeTable &p_table, TypeId p_type, const TypeMemo<bool> &p_memo) {
		uint32_t children_count = 0;
		const TypeId *children = p_table.children(p_type, children_count);
		bool found = p_table.kind(p_type) == TypeKind::Option;
		for (uint32_t i = 0; i < children_count; i++) {
			found = found || p_memo.at(children[i]);
		}
		return found;
	};
	const TypeId nested = table.array(table.dictionary(text, table.option(levels[0])));
	CHECK(has_option.get(table, nested, option_inside));
	CHECK(!has_option.at(text));
	CHECK(!has_option.get(table, levels[3], option_inside));
}

TEST_CASE("100000 nested Options are made, flagged, shown and memoized on the test stack") {
	Project project;
	TypeTable table(project.tables);
	ShownNames names(project.tables);
	base::DiagnosticSink sink;
	const base::ErrorReported proof = reported(sink);
	constexpr uint32_t DEPTH = 100000;
	uint16_t flags = 0;
	uint16_t broken_flags = 0;
	std::string shown;
	uint32_t depth = 0;
	const bool ran = base::run_on_stack(base::TEST_STACK_BYTES, [&] {
		TypeId type = table.builtin(BuiltinType::Int);
		TypeId broken = table.error(proof);
		for (uint32_t i = 0; i < DEPTH; i++) {
			type = table.option(type);
			broken = table.option(broken);
		}
		flags = table.flags(type);
		broken_flags = table.flags(broken);
		shown = table.display(type, names);
		TypeMemo<uint32_t> levels;
		depth = levels.get(table, type, [](const TypeTable &p_table, TypeId p_type, const TypeMemo<uint32_t> &p_memo) -> uint32_t {
			return p_table.kind(p_type) == TypeKind::Option ? p_memo.at(p_table.child(p_type, 0)) + 1 : 0;
		});
	});
	REQUIRE(ran);
	CHECK(flags == types::TWO_LEVEL);
	CHECK(broken_flags == (types::TWO_LEVEL | types::CONTAINS_ERROR));
	CHECK(shown == "int" + std::string(DEPTH, '?'));
	CHECK(depth == DEPTH);
}
