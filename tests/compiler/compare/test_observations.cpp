#include "adapter/editor/snapshot_json.h"
#include "compare/observations.h"
#include "compare/test_support.h"
#include "compiler/compiler.h"
#include "doctest.h"
#include "helpers.h"

#include <string>
#include <vector>

using namespace petrichor;
using namespace petrichor::tests;

// The records that every pipeline renders its results to (tests/compare/format.md
// §6), their file, and the positions they give.

TEST_CASE("a field escapes its backslashes, tabs, line feeds and carriage returns, and observations read back as written") {
	CHECK(compare::escape_field("a\\b\tc\nd\re") == "a\\\\b\\tc\\nd\\re");
	CHECK(compare::escape_field("res://caf\xC3\xA9.pet") == "res://caf\xC3\xA9.pet");

	compare::Observations written;
	written.pipeline = "old";
	written.snapshot = "C:\\snapshots\\wutw";
	written.build = "0.6.0-dev";
	written.seed = 18446744073709551615ull;
	written.kinds = { compare::RecordKind::Summary, compare::RecordKind::Diagnostic, compare::RecordKind::Module };
	written.notes = { "replay missed scene 1 time(s): res://a b.tscn", "a\ttab, a\nline feed, a \\ and a\r" };
	compare::DiagnosticFields error{ "3:7", "error", "first line\n\tsecond, with \\", "" };
	compare::DiagnosticFields warning{ "4:1", "warning", "unused", "unused_variable" };
	// Printed twice, so two records.
	written.records = { compare::diagnostic_record("res://a.pet", warning), compare::diagnostic_record("res://a.pet", error), compare::summary_record(2, 1, 0, 1), compare::diagnostic_record("res://a.pet", error) };
	const std::string path = compare::testing::scratch_dir("observations") + "/old.txt";
	std::string problem;
	REQUIRE_MESSAGE(compare::write_observations(written, path, problem), problem);
	// Sorted by kind, file and fields; the empty warning name is a field too.
	CHECK(snapshot_io::read_file(path).value_or(std::string()) == std::string("# compare observations 1\n"
																			  "# pipeline old\n"
																			  "# snapshot C:\\\\snapshots\\\\wutw\n"
																			  "# build 0.6.0-dev\n"
																			  "# seed 18446744073709551615\n"
																			  "# kinds summary,diagnostic,module\n"
																			  "# note replay missed scene 1 time(s): res://a b.tscn\n"
																			  "# note a\\ttab, a\\nline feed, a \\\\ and a\\r\n"
																			  "summary\t-\tscripts=2\tscenes=1\tresources=0\tfailed=1\n"
																			  "diagnostic\tres://a.pet\t3:7\terror\tfirst line\\n\\tsecond, with \\\\\t\n"
																			  "diagnostic\tres://a.pet\t3:7\terror\tfirst line\\n\\tsecond, with \\\\\t\n"
																			  "diagnostic\tres://a.pet\t4:1\twarning\tunused\tunused_variable\n"));

	compare::Observations read;
	CHECK_MESSAGE(compare::read_observations(path, read, problem), problem);
	written.sort();
	CHECK(read.pipeline == written.pipeline);
	CHECK(read.snapshot == written.snapshot);
	CHECK(read.build == written.build);
	CHECK(read.seed == written.seed);
	CHECK(read.kinds == written.kinds);
	CHECK(read.notes == written.notes);
	CHECK(read.records == written.records);

	// A file the tool did not write is refused, with where.
	const auto refused = [&](const std::string &p_text) {
		CHECK(snapshot_io::write_file(path, p_text, problem));
		compare::Observations ignored;
		problem.clear();
		return !compare::read_observations(path, ignored, problem) && problem.rfind(path + ":", 0) == 0;
	};
	const std::string header = "# compare observations 1\n# pipeline old\n# snapshot s\n# build b\n# seed 0\n# kinds summary\n";
	CHECK(refused(header + "remark\t-\tx\n"));
	CHECK(refused(header + "summary\t-\ta\\qb\n"));
	CHECK(refused(header + "diagnostic\tres://a.pet\n"));
	CHECK(refused("# compare observations 2\n# pipeline old\n# snapshot s\n# build b\n# seed 0\n# kinds summary\n"));
	CHECK(refused("# compare observations 1\n# pipeline old\n# snapshot s\n# build b\n# seed 0\n"));
	CHECK(refused(header + "# colour blue\n"));
	CHECK_FALSE(refused(header + "summary\t-\tscripts=0\tscenes=0\tresources=0\tfailed=0\n"));
}

TEST_CASE("a position counts lines from 1 at line feeds, and columns from 1 in code points") {
	CHECK(compare::position("", 0) == "1:1");
	CHECK(compare::position("abc\ndef", 5) == "2:2");
	// é takes 2 bytes and U+1F600 4, each one column.
	CHECK(compare::position("a\xC3\xA9\xF0\x9F\x98\x80"
							"b",
				  7) == "1:4");
	// The carriage return of CRLF belongs to its line, and one alone ends none.
	CHECK(compare::position("a\r\nb", 1) == "1:2");
	CHECK(compare::position("a\r\nb", 3) == "2:1");
	CHECK(compare::position("a\rb", 2) == "1:3");
	CHECK(compare::position("\t\tx", 2) == "1:3");
	// The end of the text.
	CHECK(compare::position("ab", 2) == "1:3");
	CHECK(compare::position("ab\n", 3) == "2:1");
}

TEST_CASE("a position is the line and column that the old compiler gives its diagnostics") {
	const std::string wide = "\xC3\xA9\xF0\x9F\x98\x80";
	const std::vector<std::string> sources = {
		"extends Node\n\n# " + wide + "\nfunc f() -> void:\n\tprint(\"" + wide + "\", missing_a)\n\tprint(missing_b)\n\tvar s: int = \"" + wide + "\"\n",
		"extends Node\r\n\r\nfunc f() -> void:\r\n\tprint(\"" + wide + "\", missing_a)\r\n\tvar s: int = \"" + wide + "\"\r\n\tprint(missing_b)",
	};
	size_t compared = 0;
	for (const std::string &source : sources) {
		const compiler::CompileResult result = compiler::compile(source, fake_engine());
		for (const compiler::Diagnostic &error : result.errors) {
			INFO(source, error.message);
			CHECK(compare::position(source, error.begin) == std::to_string(error.line) + ":" + std::to_string(error.column));
			compared++;
		}
	}
	CHECK(compared >= 4);
}
