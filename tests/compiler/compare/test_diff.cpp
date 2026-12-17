#include "adapter/editor/snapshot_json.h"
#include "compare/diff.h"
#include "compare/test_support.h"
#include "compiler/base/stack.h"
#include "doctest.h"

#include <algorithm>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <utility>
#include <vector>

using namespace petrichor;
using namespace petrichor::compare;

namespace {

Record record(RecordKind p_kind, const std::string &p_file, const std::vector<std::string> &p_fields) {
	Record result;
	result.kind = p_kind;
	result.file = p_file;
	result.fields = p_fields;
	return result;
}

Record diagnostic(const std::string &p_file, const std::string &p_start, const std::string &p_message) {
	return record(RecordKind::Diagnostic, p_file, { p_start, "error", p_message, "" });
}

Observations run_of(const std::set<RecordKind> &p_kinds, const std::vector<Record> &p_records) {
	Observations result;
	result.kinds = p_kinds;
	result.records = p_records;
	return result;
}

Difference difference(RecordKind p_kind, const std::string &p_file, Side p_side, const std::string &p_a, const std::string &p_b) {
	Difference result;
	result.kind = p_kind;
	result.file = p_file;
	result.side = p_side;
	result.a = p_a;
	result.b = p_b;
	return result;
}

// One line per difference, in an order of its own, so that a failed check
// shows which differ.
std::string lines(std::vector<std::string> p_lines) {
	std::sort(p_lines.begin(), p_lines.end());
	std::string text;
	for (const std::string &line : p_lines) {
		text += line + "\n";
	}
	return text;
}

std::string shown(const std::vector<Difference> &p_differences) {
	std::vector<std::string> result;
	for (const Difference &each : p_differences) {
		result.push_back(std::string(side_name(each.side)) + " " + kind_name(each.kind) + " " + each.file + " [" + each.a + "] [" + each.b + "]");
	}
	return lines(result);
}

std::vector<Difference> compared(const Observations &p_a, const Observations &p_b) {
	std::vector<RecordKind> skipped;
	const std::vector<Difference> result = diff(p_a, p_b, skipped);
	CHECK(skipped.empty());
	CHECK(std::is_sorted(result.begin(), result.end()));
	return result;
}

const std::set<RecordKind> CHECKED = { RecordKind::Summary, RecordKind::Diagnostic };

// The class of the ledger in tests/compare/format.md section 7, with
// `p_member` put first in it and `p_matcher_member` first in its matcher.
std::string class_text(const std::string &p_id = "old-order-scenes", const std::string &p_member = "", const std::string &p_matcher_member = "") {
	return R"({"id": ")" + p_id + R"(", "conclusion": "old-order", "summary": "what differs and why", "source": "spec line 512", "case": "extends Node", )" + p_member +
			R"("match": [{)" + p_matcher_member + R"("kind": "diagnostic", "side": "only-b", "file": "res://*.pet", "a": "*", "b": "*Base script *"}]})";
}

std::string ledger_text(const std::string &p_classes = class_text(), const std::string &p_member = "") {
	return R"({"format": 1, )" + p_member + R"("classes": [)" + p_classes + "]}";
}

std::string replaced(const std::string &p_text, const std::string &p_from, const std::string &p_to) {
	const size_t at = p_text.find(p_from);
	CHECK(at != std::string::npos);
	return at == std::string::npos ? std::string() : p_text.substr(0, at) + p_to + p_text.substr(at + p_from.size());
}

// The messages of reading `p_text` as a ledger, one per line; "" when it reads.
std::string ledger_errors(const std::string &p_text) {
	snapshot_io::JsonValue value;
	std::string error;
	if (!snapshot_io::parse_json(p_text, value, error)) {
		return "not JSON: " + error;
	}
	Ledger ledger;
	snapshot_io::JsonErrors errors;
	const bool read = read_ledger(value, ledger, errors);
	CHECK(read == errors.empty());
	std::string text;
	for (const std::string &message : errors.messages) {
		text += message + "\n";
	}
	return text;
}

bool contains(const std::string &p_text, const std::string &p_part) {
	return p_text.find(p_part) != std::string::npos;
}

LedgerClass ledger_class(const std::string &p_id, const std::vector<Matcher> &p_match) {
	LedgerClass result;
	result.id = p_id;
	result.match = p_match;
	return result;
}

} // namespace

TEST_CASE("a record one run has more often than the other is a difference as many more times") {
	const Observations a = run_of(CHECKED, { diagnostic("res://a.pet", "1:1", "x"), diagnostic("res://a.pet", "1:1", "x"), diagnostic("res://a.pet", "2:1", "y") });
	const Observations b = run_of(CHECKED, { diagnostic("res://a.pet", "1:1", "x"), diagnostic("res://a.pet", "2:1", "y"), diagnostic("res://a.pet", "2:1", "y"), diagnostic("res://a.pet", "2:1", "y") });
	CHECK(shown(compared(a, b)) == lines({ "only-a diagnostic res://a.pet [1:1\terror\tx\t] []", "only-b diagnostic res://a.pet [] [2:1\terror\ty\t]", "only-b diagnostic res://a.pet [] [2:1\terror\ty\t]" }));
	CHECK(compared(a, a).empty());

	// The same fields about another file are another record.
	const Observations elsewhere = run_of(CHECKED, { diagnostic("res://b.pet", "1:1", "x"), diagnostic("res://b.pet", "1:1", "x"), diagnostic("res://b.pet", "2:1", "y") });
	CHECK(compared(a, elsewhere).size() == 6);
}

TEST_CASE("a record only in one run and one only in the other pair as a change when each is the only one with its key") {
	const Observations a = run_of({ RecordKind::Summary, RecordKind::Diagnostic, RecordKind::Module },
			{
					record(RecordKind::Summary, "-", { "scripts=2", "scenes=1", "resources=0", "failed=0" }),
					diagnostic("res://a.pet", "3:5", "before"),
					diagnostic("res://b.pet", "4:1", "first"),
					diagnostic("res://b.pet", "4:1", "second"),
					diagnostic("res://c.pet", "5:1", "one"),
					diagnostic("res://d.pet", "6:1", "here"),
					record(RecordKind::Module, "res://a.pet", { "res://a.pet", "function f", "static", "x:int", "int", "0", "" }),
					record(RecordKind::Module, "res://a.pet", { "res://a.pet", "function g", "", "", "void", "0", "" }),
			});
	const Observations b = run_of({ RecordKind::Summary, RecordKind::Diagnostic, RecordKind::Module },
			{
					record(RecordKind::Summary, "-", { "scripts=2", "scenes=1", "resources=0", "failed=1" }),
					diagnostic("res://a.pet", "3:5", "after"),
					diagnostic("res://b.pet", "4:1", "third"),
					diagnostic("res://c.pet", "5:1", "two"),
					diagnostic("res://c.pet", "5:1", "three"),
					diagnostic("res://e.pet", "6:1", "here"),
					record(RecordKind::Module, "res://a.pet", { "res://a.pet", "function f", "", "x:int", "int", "0", "" }),
					record(RecordKind::Module, "res://a.pet", { "res://a.pet", "function h", "", "", "void", "0", "" }),
			});
	const std::string expected = lines({
			// A summary has no key: the file alone pairs it.
			"changed summary - [scripts=2\tscenes=1\tresources=0\tfailed=0] [scripts=2\tscenes=1\tresources=0\tfailed=1]",
			"changed diagnostic res://a.pet [3:5\terror\tbefore\t] [3:5\terror\tafter\t]",
			// Two at 4:1 in A: neither pairs.
			"only-a diagnostic res://b.pet [4:1\terror\tfirst\t] []",
			"only-a diagnostic res://b.pet [4:1\terror\tsecond\t] []",
			"only-b diagnostic res://b.pet [] [4:1\terror\tthird\t]",
			// Two at 5:1 in B.
			"only-a diagnostic res://c.pet [5:1\terror\tone\t] []",
			"only-b diagnostic res://c.pet [] [5:1\terror\ttwo\t]",
			"only-b diagnostic res://c.pet [] [5:1\terror\tthree\t]",
			// Records of different files never pair.
			"only-a diagnostic res://d.pet [6:1\terror\there\t] []",
			"only-b diagnostic res://e.pet [] [6:1\terror\there\t]",
			// A module's key is the class path and the entry.
			"changed module res://a.pet [res://a.pet\tfunction f\tstatic\tx:int\tint\t0\t] [res://a.pet\tfunction f\t\tx:int\tint\t0\t]",
			"only-a module res://a.pet [res://a.pet\tfunction g\t\t\tvoid\t0\t] []",
			"only-b module res://a.pet [] [res://a.pet\tfunction h\t\t\tvoid\t0\t]",
	});
	CHECK(shown(compared(a, b)) == expected);
}

TEST_CASE("a kind is compared when both runs give it, whether or not they found records of it, and skipped when one does not") {
	// The editor found no diagnostic and the run outside it found one: a
	// difference, not a kind to skip.
	const Observations editor = run_of(CHECKED, { record(RecordKind::Summary, "-", { "scripts=1", "scenes=0", "resources=0", "failed=0" }) });
	const Observations outside = run_of({ RecordKind::Summary, RecordKind::Diagnostic, RecordKind::Reference },
			{
					record(RecordKind::Summary, "-", { "scripts=1", "scenes=0", "resources=0", "failed=0" }),
					record(RecordKind::Diagnostic, "res://a.pet", { "1:1", "warning", "unused", "UNUSED_VARIABLE" }),
					record(RecordKind::Reference, "res://a.pet", { "1:5", "1:6", "compile", "Local|res://a.pet|1:5", "Variable", "-", "int", "", "", "", "", "", "", "" }),
			});
	std::vector<RecordKind> skipped;
	CHECK(shown(diff(editor, outside, skipped)) == lines({ "only-b diagnostic res://a.pet [] [1:1\twarning\tunused\tUNUSED_VARIABLE]" }));
	CHECK(skipped == std::vector<RecordKind>{ RecordKind::Reference });

	// Records of a kind one side does not declare are left out, whatever both have.
	const Observations undeclared = run_of({ RecordKind::Summary }, { record(RecordKind::Summary, "-", { "scripts=1", "scenes=0", "resources=0", "failed=0" }), diagnostic("res://a.pet", "2:1", "other") });
	CHECK(diff(undeclared, outside, skipped).empty());
	CHECK(skipped == std::vector<RecordKind>{ RecordKind::Diagnostic, RecordKind::Reference });
}

TEST_CASE("a wildcard matches the whole text: \"*\" any bytes, \"?\" one byte, a backslash the character after it") {
	CHECK(wildcard_match("", ""));
	CHECK_FALSE(wildcard_match("", "a"));
	CHECK(wildcard_match("*", ""));
	CHECK(wildcard_match("*", "anything\tat all"));
	CHECK(wildcard_match("**", "ab"));
	CHECK(wildcard_match("res://*.pet", "res://a/b.pet"));
	CHECK_FALSE(wildcard_match("res://*.pet", "res://a.pet.import"));
	CHECK_FALSE(wildcard_match("a", "ab"));
	CHECK_FALSE(wildcard_match("b", "ab"));
	CHECK(wildcard_match("a*c", "ac"));
	CHECK(wildcard_match("a*c", "abcbc"));
	CHECK_FALSE(wildcard_match("a*c", "abcb"));
	CHECK(wildcard_match("*Base script *", "-\terror\tBase script res://a.pet could not be compiled.\t"));

	CHECK(wildcard_match("a?c", "abc"));
	CHECK_FALSE(wildcard_match("a?c", "ac"));
	CHECK_FALSE(wildcard_match("a?c", "abbc"));
	CHECK_FALSE(wildcard_match("?", "\xc3\xa9")); // one code point, two bytes
	CHECK(wildcard_match("??", "\xc3\xa9"));

	CHECK(wildcard_match("\\*", "*"));
	CHECK_FALSE(wildcard_match("\\*", "a"));
	CHECK_FALSE(wildcard_match("\\*", ""));
	CHECK(wildcard_match("\\?", "?"));
	CHECK_FALSE(wildcard_match("\\?", "a"));
	CHECK(wildcard_match("\\\\", "\\"));
	CHECK_FALSE(wildcard_match("\\\\", "\\\\"));
	CHECK(wildcard_match("*\\**", "a*b"));
	CHECK_FALSE(wildcard_match("*\\**", "ab"));
	// A record's fields keep their escapes: a tab inside a message is "\t".
	CHECK(wildcard_match("*\\\\t*", "a\\tb"));
}

TEST_CASE("a wildcard over a long text with many stars takes no stack and no time past the text times the pattern") {
	const std::string text(100000, 'a');
	std::string stars;
	for (int i = 0; i < 20; i++) {
		stars += "*a";
	}
	// Taken by recursion, the last needs a frame per byte, and the choices of
	// where each star ends are exponential in the stars.
	bool all = false;
	bool none = true;
	bool last = false;
	CHECK(compiler::base::run_on_stack(compiler::base::TEST_STACK_BYTES, [&] {
		all = wildcard_match(stars + "*", text);
		none = wildcard_match(stars + "*b", text);
		last = wildcard_match(stars + "?", text);
	}));
	CHECK(all);
	CHECK_FALSE(none);
	CHECK(last);
}

TEST_CASE("a ledger is read strictly") {
	snapshot_io::JsonValue value;
	std::string error;
	REQUIRE(snapshot_io::parse_json(ledger_text(), value, error));
	Ledger ledger;
	snapshot_io::JsonErrors errors;
	CHECK(read_ledger(value, ledger, errors));
	CHECK(errors.empty());
	REQUIRE(ledger.classes.size() == 1);
	const LedgerClass &read = ledger.classes[0];
	CHECK(read.id == "old-order-scenes");
	CHECK(read.conclusion == Conclusion::OldOrder);
	CHECK(read.summary == "what differs and why");
	CHECK(read.source == "spec line 512");
	CHECK(read.minimal_case == "extends Node");
	REQUIRE(read.match.size() == 1);
	CHECK(read.match[0].kind == RecordKind::Diagnostic);
	CHECK(read.match[0].side == Side::OnlyB);
	CHECK(read.match[0].file == std::optional<std::string>("res://*.pet"));
	CHECK(read.match[0].a == std::optional<std::string>("*"));
	CHECK(read.match[0].b == std::optional<std::string>("*Base script *"));

	// Each name the rewrite plan gives a conclusion, and the tool's two.
	for (const char *name : { "old-wrong", "new-wrong", "spec", "engine", "unspecified", "wording", "runtime", "old-order", "tool" }) {
		CHECK(ledger_errors(replaced(ledger_text(), R"("old-order")", "\"" + std::string(name) + "\"")) == "");
	}
	CHECK(ledger_errors(ledger_text("")) == "");
	CHECK(ledger_errors(ledger_text(class_text("one") + ", " + class_text("two"))) == "");

	CHECK(contains(ledger_errors(ledger_text(class_text(), R"("formats": 1, )")), "formats"));
	CHECK(contains(ledger_errors(ledger_text(class_text("old-order-scenes", R"("cases": "", )"))), "cases"));
	CHECK(contains(ledger_errors(ledger_text(class_text("old-order-scenes", "", R"("text": "*", )"))), "text"));
	CHECK(contains(ledger_errors(replaced(ledger_text(), R"("format": 1)", R"("format": 2)")), "format"));
	CHECK(ledger_errors(replaced(ledger_text(), R"("format": 1, )", "")) != "");
	CHECK(ledger_errors(R"({"format": 1})") != "");
	CHECK(contains(ledger_errors(ledger_text(class_text() + ", " + class_text())), "old-order-scenes"));

	const std::string text = ledger_text();
	CHECK(contains(ledger_errors(replaced(text, R"("diagnostic")", R"("diagnostics")")), "diagnostics"));
	CHECK(contains(ledger_errors(replaced(text, R"("only-b")", R"("only-c")")), "only-c"));
	CHECK(contains(ledger_errors(replaced(text, R"("old-order",)", R"("old_order",)")), "old_order"));
	CHECK(contains(ledger_errors(replaced(text, R"("source": "spec line 512")", R"("source": "")")), "source"));
	CHECK(contains(ledger_errors(replaced(text, R"("case": "extends Node", )", "")), "case"));
	CHECK(contains(ledger_errors(replaced(text, R"("res://*.pet")", R"("res:\\x*.pet")")), "backslash"));
	CHECK(contains(ledger_errors(replaced(text, R"("a": "*")", R"("a": "*\\")")), "backslash"));
	CHECK(ledger_errors(replaced(text, R"("a": "*")", R"("a": "\\*\\?\\\\")")) == "");
}

TEST_CASE("the first class in the ledger's order that matches takes a difference") {
	Matcher base_script;
	base_script.kind = RecordKind::Diagnostic;
	base_script.b = "*Base script *";
	Matcher any_diagnostic;
	any_diagnostic.kind = RecordKind::Diagnostic;
	Matcher summary;
	summary.kind = RecordKind::Summary;
	Matcher changed_in_b; // every member must hold
	changed_in_b.side = Side::Changed;
	changed_in_b.file = "res://b.pet";

	const std::vector<Difference> differences = {
		difference(RecordKind::Diagnostic, "res://a.pet", Side::OnlyB, "", "-\terror\tBase script res://c.pet could not be compiled.\t"),
		difference(RecordKind::Diagnostic, "res://a.pet", Side::OnlyA, "1:1\terror\tother\t", ""),
		difference(RecordKind::Summary, "-", Side::Changed, "scripts=1\tscenes=0\tresources=0\tfailed=0", "scripts=1\tscenes=0\tresources=0\tfailed=1"),
		difference(RecordKind::Reference, "res://b.pet", Side::Changed, "1:1", "1:2"),
		difference(RecordKind::Reference, "res://b.pet", Side::OnlyA, "1:1", ""),
	};
	Ledger ledger;
	ledger.classes = { ledger_class("base-script", { base_script }), ledger_class("diagnostics", { any_diagnostic }), ledger_class("either", { summary, changed_in_b }) };
	CHECK(classify(differences, ledger) == std::vector<int>{ 0, 1, 2, 2, -1 });

	std::swap(ledger.classes[0], ledger.classes[1]);
	CHECK(classify(differences, ledger) == std::vector<int>{ 0, 0, 2, 2, -1 });
}

TEST_CASE("the summary counts every class of the ledger and the differences the previous run did not have") {
	const Difference x = difference(RecordKind::Diagnostic, "res://a.pet", Side::OnlyA, "1:1\terror\tx\t", "");
	const Difference y = difference(RecordKind::Diagnostic, "res://a.pet", Side::OnlyB, "", "2:1\terror\ty\t");
	const Difference z = difference(RecordKind::Summary, "-", Side::Changed, "scripts=1", "scripts=2");
	const std::vector<Difference> differences = { x, x, y, z };
	Ledger ledger;
	ledger.classes = { ledger_class("first", {}), ledger_class("second", {}), ledger_class("gone", {}) };
	const std::vector<int> classes = { 0, 0, -1, 1 };

	const Summary fresh = summarize(differences, classes, ledger, nullptr);
	CHECK(fresh.total == 4);
	CHECK(fresh.classified == 3);
	CHECK(fresh.unclassified == 1);
	CHECK(fresh.added == 4);
	CHECK(fresh.by_class == std::map<std::string, size_t>{ { "first", 2 }, { "second", 1 }, { "gone", 0 } });

	// x twice against once before, z for the first time; y as before.
	const std::vector<Difference> previous = { x, y, difference(RecordKind::Summary, "-", Side::Changed, "scripts=1", "scripts=3") };
	CHECK(summarize(differences, classes, ledger, &previous).added == 2);
	const std::vector<Difference> none;
	CHECK(summarize(differences, classes, ledger, &none).added == 4);
	CHECK(summarize({}, {}, ledger, &previous).added == 0);
}

TEST_CASE("a differences file is a JSON object a line and reads back as written") {
	const std::string dir = testing::scratch_dir("differences");
	const std::string path = dir + "/run.jsonl";
	const std::vector<Difference> differences = {
		difference(RecordKind::Summary, "-", Side::Changed, "scripts=1\tscenes=0\tresources=0\tfailed=0", "scripts=1\tscenes=0\tresources=0\tfailed=1"),
		difference(RecordKind::Diagnostic, "res://caf\xc3\xa9.pet", Side::OnlyA, "1:1\terror\tunknown \"x\" with a \\t in it\t", ""),
		difference(RecordKind::Reference, "res://b.pet", Side::OnlyB, "", "1:5\t1:6\tscene:res://s.tscn\tNode|res://s.tscn|A/B"),
	};
	Ledger ledger;
	ledger.classes = { ledger_class("tool-load", {}) };
	std::string error;
	REQUIRE(write_differences(differences, { -1, 0, -1 }, ledger, path, error));

	std::vector<Difference> read;
	CHECK(read_differences(path, read, error));
	CHECK(error == "");
	CHECK(read == differences);
	const std::optional<std::string> text = snapshot_io::read_file(path);
	REQUIRE(text);
	CHECK(std::count(text->begin(), text->end(), '\n') == 3);
	CHECK(contains(*text, "tool-load"));

	CHECK(write_differences({}, {}, ledger, path, error));
	CHECK(read_differences(path, read, error));
	CHECK(read.empty());

	REQUIRE(snapshot_io::write_file(path, R"({"class": "", "side": "both", "kind": "verify", "file": "res://a.pet", "a": "ok", "b": ""})"
										  "\n",
			error));
	CHECK_FALSE(read_differences(path, read, error));
	CHECK(contains(error, "both"));
}
