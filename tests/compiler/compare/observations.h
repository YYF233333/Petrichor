#pragma once

// What a pipeline reports on a project, as records of one canonical text
// that every pipeline renders the same way (tests/compare/format.md §6).
// Comparisons run on these records, never on either pipeline's types, so no
// translation between old and new types can hide or invent a difference.

#include "bytecode/module.h"

#include <cstdint>
#include <set>
#include <string>
#include <string_view>
#include <vector>

namespace petrichor::compare {

enum class RecordKind : uint8_t {
	Summary, // the counts pet check prints at its end
	Diagnostic, // each line pet check prints, as many times as it prints it
	Reference, // a name the check resolved (old: CompileResult::references)
	NodePath, // a literal node path and where it leads (old: CompileResult::node_paths)
	Module, // a class or function of a module that compiled
	Verify, // bytecode::verify() of a module that compiled
};

// "summary", "diagnostic", "reference", "node_path", "module", "verify".
const char *kind_name(RecordKind p_kind);
bool kind_named(std::string_view p_name, RecordKind &r_kind);

// One observation: its kind, the res:// path it is about ("-" for none), and
// its fields (tests/compare/format.md §6 lists them per kind), each held escaped
// (escape_field()), so that a record is one line of tab-separated fields.
struct Record {
	RecordKind kind = RecordKind::Summary;
	std::string file;
	std::vector<std::string> fields;

	// How many leading fields pair a record of one side with one of the
	// other as a change rather than a removal and an addition: 1 (the start)
	// for Diagnostic, Reference and NodePath; 2 (the class path and the
	// entry's name) for Module; 0 for Summary and Verify, whose file alone
	// pairs them.
	size_t key_fields() const;
	bool operator==(const Record &p_other) const;
	bool operator<(const Record &p_other) const; // by kind, file, then fields
};

struct Observations {
	std::string pipeline; // "old", "godot"; the new pipeline's name from B3
	std::string snapshot; // the snapshot's directory
	std::string build; // the snapshot manifest's build
	uint64_t seed = 0; // RunOptions::seed
	// The kinds this run gives, whether or not it found records of them: a
	// comparison skips a kind only when a side does not give it, never because
	// a side found none (0 diagnostics in the editor against some offline is a
	// difference).
	std::set<RecordKind> kinds;
	// What a reader of the run must know: the replay's misses, what the
	// pipeline could not reproduce, positions that disagreed.
	std::vector<std::string> notes;
	std::vector<Record> records;

	void sort();
};

// The file: "# compare observations 1", then "# <name> <value>" lines for
// the header ("# kinds" lists kind_name()s joined by ","), one per note, then
// one record per line, sorted.
bool write_observations(const Observations &p_observations, const std::string &p_path, std::string &r_error);
bool read_observations(const std::string &p_path, Observations &r_observations, std::string &r_error);

// "\\", tab, line feed and carriage return as "\\\\", "\\t", "\\n", "\\r".
std::string escape_field(std::string_view p_text);

// "line:column" of byte `p_offset` of `p_text`, both from 1, the column in
// code points, as compiler diagnostics count it (spec §8.4; B1's
// base::LineTable::position()). The positions of references and node paths
// go through it on every side; a diagnostic's goes through it only for a
// pipeline that keeps offsets, as the old compiler and the editor give the
// line and column they print (DiagnosticFields).
std::string position(std::string_view p_text, uint32_t p_offset);

// Renderers of plain values, which every pipeline's records go through.
// Each field's text is defined in tests/compare/format.md §6.
Record summary_record(int64_t p_scripts, int64_t p_scenes, int64_t p_resources, int64_t p_failed);

// A line as pet check prints it (pet_editor_plugin.cpp diagnostic_line()):
// its file, line and column, severity, message and warning name. Only what
// it prints: the range's end, the scene and node it is marked on and `runs`
// are the editor's, compared from B7 on if at all.
struct DiagnosticFields {
	// "line:column" as printed, columns in code points; "-" for one printed
	// without a line (old: Diagnostic::line 0, the adapter's load messages).
	// The old compiler gives its own line and column; a pipeline that keeps
	// offsets gives position() of its range's start in the text the range is
	// in, which is how users would see a difference in counting.
	std::string start = "-";
	std::string severity; // "error", "warning", "hint"
	std::string message;
	std::string warning; // the name @warning_ignore takes; "" for none
};
Record diagnostic_record(const std::string &p_file, const DiagnosticFields &p_fields);

// The fields in record order.
struct ReferenceFields {
	std::string start = "-";
	std::string end = "-";
	std::string via; // "compile", or "scene:<path>" for a scene's check
	std::string target; // "<kind>|<scope>|<name>"; a local "Local|<file>|<line:column of its declaration>"
	std::string declares = "-"; // what a declaration declares; "-" for a use
	std::string overrides = "-"; // as target
	std::string type;
	std::string scene, node, resource, property;
	std::string connection; // "<signal>|<source>|<target>|<method>"; "" for none
	std::string named; // "<from>|<animation>|<node>|<name>|<method or property>"; "" for none
	std::string value_path; // indices joined by ","
};
Record reference_record(const std::string &p_file, const ReferenceFields &p_fields);

struct NodePathFields {
	std::string start = "-";
	std::string end = "-";
	std::string text;
	std::string scene;
	std::string from; // "<path>" then ";<scene>@<node path there>" per scene it is in, innermost first
	std::string to;
};
Record node_path_record(const std::string &p_file, const NodePathFields &p_fields);

// The records of a module in the present bytecode format, whichever pipeline
// compiled it (both write this format until B10, rewrite plan B5). Only for
// a result without errors, which alone is loaded (script_compiler.cpp:115): one
// "class" record per class, the file's and each inner class by the path
// ClassImage::load() gives it (src/runtime/class_image.cpp:391-397); one
// "function" record per function that is not a lambda; one "lambdas" record
// per class with their count, as lambdas have generated names.
void add_module_records(const std::string &p_file, const bytecode::Module &p_module, std::vector<Record> &r_records);
// "ok", or "fail" and the verifier's message.
Record verify_record(const std::string &p_file, const bytecode::Module &p_module);

} // namespace petrichor::compare
