#pragma once

#include "bytecode/opcodes.h"
#include "compiler/compiler.h"
#include "doctest.h"

#include <algorithm>
#include <functional>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <vector>

namespace petrichor::tests {

const compiler::EngineApi &fake_engine();

// The bytes that operator new has given out and that are not yet freed;
// not in a build with the sanitizers, whose own operator new it would
// replace.
size_t live_bytes();

// Checks that the bytecode of a result that compiled verifies: what the
// compiler writes is what the runtime accepts.
void check_verified(const compiler::CompileResult &p_result);

// Requires `p_result` to have compiled; compile() and compile_in() have then
// verified it.
void require_ok(const compiler::CompileResult &p_result);

// From now on, check_mutants() compiles `p_count` mutants of each source,
// each made from the source, `p_seed` and its number alone.
void fuzz(uint64_t p_seed, int p_count);

// Compiles mutants of a source by `p_compile`, which must not crash, and
// checks that the bytecode of each that compiles verifies.
void check_mutants(const std::string &p_source, const std::function<compiler::CompileResult(const std::string &)> &p_compile);

// Compiles a source; when it compiles, also verifies it, checks its
// references and cuts it line by line (architecture §2.1), and compiles its
// mutants.
compiler::CompileResult compile(const std::string &p_source);

// Scenes described by hand, for the scene model (spec §7).
class FakeProject : public compiler::ProjectApi {
public:
	std::vector<compiler::Scene> scenes;
	std::map<std::string, std::string> sources; // By res:// path, GDScript's too.
	std::map<std::string, std::string> global_classes; // class_name to path.
	std::map<std::string, std::string> autoloads; // Global name to path.
	std::map<std::string, compiler::ForeignClass> foreign; // Scripts of other languages, by path.
	std::set<std::string> unloadable; // Of those, the ones the engine fails to load, whose members are not known.
	std::map<std::string, compiler::ResourceInfo> resources; // Resources other than scenes, by path.
	std::map<std::string, std::string> uids; // uid:// to res://.
	std::map<std::string, std::vector<std::string>> loads; // What dependencies() lists, by path.
	std::vector<std::string> files; // What resource_files() lists.
	std::vector<std::string> actions; // Input actions.
	std::string main; // The main scene.

	// Adds a script of this language, with its class_name if it has one.
	void add_script(const std::string &p_path, const std::string &p_source, const std::string &p_class_name = std::string());

	std::vector<std::string> scene_paths() const override;
	std::optional<compiler::Scene> scene(const std::string &p_path) const override;
	std::string main_scene() const override { return main; }
	std::optional<compiler::ResourceInfo> resource(const std::string &p_path) const override;
	std::string uid_path(const std::string &p_uid) const override;
	std::vector<std::string> dependencies(const std::string &p_path) const override {
		const auto found = loads.find(p_path);
		return found == loads.end() ? std::vector<std::string>() : found->second;
	}
	std::string global_class_path(const std::string &p_name) const override;
	std::string autoload_path(const std::string &p_name) const override;
	std::map<std::string, std::string> global_class_paths() const override { return global_classes; }
	std::vector<std::string> autoload_names() const override;
	std::vector<std::string> resource_files() const override { return files; }
	std::vector<std::string> input_actions() const override { return actions; }
	std::vector<std::string> script_paths() const override;
	std::optional<std::string> script_source(const std::string &p_path) const override;
	std::optional<compiler::ForeignClass> foreign_class(const std::string &p_path, bool p_members) const override;
};

// Compiles res://test.pet, used by the scenes of `p_project`, as compile()
// does.
compiler::CompileResult compile_in(const std::string &p_source, const FakeProject &p_project, bool p_declarations_only = false);

// The errors and references of the checks of each scene of `p_project`
// (`Analysis::check_scene`), with res://test.pet as `p_source`; checked together,
// each as checked alone.
compiler::CompileResult check_scenes_in(const std::string &p_source, FakeProject p_project);

// What the tools use of a result: its diagnostics, references and bytecode,
// to compare two ways of getting it.
std::string described(const compiler::CompileResult &p_result);

std::string messages(const compiler::CompileResult &p_result);

// Each error as "line:column: message".
std::vector<std::string> errors_of(const std::string &p_source);

// Compiles a source, applies the automatic fix of its first error that has
// one, or the fix titled `p_title`, and gives the text after it followed by
// its errors as messages() gives them; "no such fix" without one.
std::string fixed(const std::string &p_source, const std::string &p_title = std::string());
// The same for res://test.pet in `p_project`, whose other scripts its edits
// may change: each file it changes and res://test.pet, by path, after its
// path and a colon, followed by its errors.
std::string fixed_in(const std::string &p_source, FakeProject p_project, const std::string &p_title = std::string());
// Compiles a source and fixes all of an automatic kind once, giving the text
// after it; compiled again, as rustfix's tests do, it has no error whose
// message the source's errors lack.
std::string fixed_all(const std::string &p_source, compiler::FixKind p_kind);

std::string joined(const std::vector<std::string> &p_lines);

bool contains(const std::string &p_text, const std::string &p_part);

// Whether some error message contains `p_text`.
bool has_error(const std::string &p_source, const std::string &p_text);

// Each line of `p_text` indented by a tab, as the block of a function.
std::string indented(const std::string &p_text);

// A function body in a class that extends Node (or `p_base`).
std::string in_function(const std::string &p_body, const std::string &p_signature = "func f() -> void:", const std::string &p_base = "Node");

// The index of the function of a module with this name, or -1.
int function_index(const bytecode::Module &p_module, const std::string &p_name);

// The function of a module with this name, which it must have.
template <typename T>
auto &function_named(T &p_module, const std::string &p_name) {
	const int index = function_index(p_module, p_name);
	REQUIRE_MESSAGE(index >= 0, p_name);
	return p_module.functions[index];
}

// The position of the first instruction of a function with this opcode.
size_t find_instruction(const bytecode::Function &p_function, bytecode::Op p_op);

// How a slot of a type of the module holds its value.
bytecode::ValueType storage(const bytecode::Module &p_module, uint32_t p_type);

// The index of the value type in the module's type table, added when missing.
uint32_t value_type_index(bytecode::Module &r_module, bytecode::ValueType p_type);

// The member of a module with this name, which it must have.
template <typename T>
auto &member_named(T &p_module, const std::string &p_name) {
	size_t index = 0;
	while (index < p_module.members.size() && p_module.members[index].name != p_name) {
		index++;
	}
	REQUIRE_MESSAGE(index < p_module.members.size(), p_name);
	return p_module.members[index];
}

// The type the checker gives an expression in a function of a Node3D class,
// after `p_setup`: read from the error of assigning it to a bool. Another
// error comes back as "error: " and its message.
std::string type_of(const std::string &p_expr, const std::string &p_setup = "");

} // namespace petrichor::tests
