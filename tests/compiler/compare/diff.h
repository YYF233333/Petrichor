#pragma once

// The differences between two runs' records, and the ledger that classifies
// them (rewrite plan §5): what a batch reports as new, classified and not yet
// classified.

#include "adapter/editor/snapshot_json.h"
#include "compare/observations.h"

#include <cstdint>
#include <map>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace petrichor::compare {

enum class Side : uint8_t {
	OnlyA, // a record of the first run that the second lacks
	OnlyB,
	Changed, // one record each side with the same kind, file and key fields
};
const char *side_name(Side p_side); // "only-a", "only-b", "changed"

struct Difference {
	RecordKind kind = RecordKind::Summary;
	std::string file;
	Side side = Side::OnlyA;
	std::string a; // the record's fields joined by tabs, as written; "" on the side without it
	std::string b;

	bool operator==(const Difference &p_other) const;
	bool operator<(const Difference &p_other) const;
};

// The multiset difference of the two runs' records of the kinds both
// declare (Observations::kinds; a kind only one side declares is left out and
// named in r_skipped, whatever records either side has), per kind and file. A record only in A and one only in B with the same key
// fields (Record::key_fields()) pair as Changed when each is the only one
// with that key among its side's unmatched records; the rest stay OnlyA and
// OnlyB. Sorted.
std::vector<Difference> diff(const Observations &p_a, const Observations &p_b, std::vector<RecordKind> &r_skipped);

// What a class of differences is (rewrite plan §5's rules, and two for this
// tool's own needs).
enum class Conclusion : uint8_t {
	OldWrong, // "old-wrong": a known defect of the old compiler, checked against the spec
	NewWrong, // "new-wrong": fixed in the new code
	Spec, // "spec": the spec decides; `source` cites the line
	Engine, // "engine": a probe in Godot decides; `source` cites the commit
	Unspecified, // "unspecified": the spec is silent; a question in spec §14.3
	Wording, // "wording": only words or position differ, both within the spec
	Runtime, // "runtime": run-time behavior, decided by the spec alone
	OldOrder, // "old-order": the old compiler's result depends on the order it ran in
	Tool, // "tool": a gap of this tool, such as an editor message it cannot reproduce
};
const char *conclusion_name(Conclusion p_conclusion);

// A pattern over differences: each set member must match, unset ones match
// anything. `file`, `a` and `b` are wildcard patterns over the whole of the
// difference's file and record texts: "*" any run of bytes, "?" one byte,
// and a backslash before "*", "?" or another backslash that character. Not
// std::regex: it reports a bad pattern by throwing, and engine builds
// disable exceptions, so a ledger with a typo would end the process instead
// of failing to load.
struct Matcher {
	std::optional<RecordKind> kind;
	std::optional<Side> side;
	std::optional<std::string> file;
	std::optional<std::string> a;
	std::optional<std::string> b;
};
// Whether `p_text` matches `p_pattern` as Matcher describes, without
// recursion (a long record and many stars do not deepen the stack).
bool wildcard_match(std::string_view p_pattern, std::string_view p_text);

struct LedgerClass {
	std::string id;
	Conclusion conclusion = Conclusion::Tool;
	std::string summary; // one sentence: what differs and why
	std::string source; // spec line, engine commit, BACKLOG entry or measurement
	std::string minimal_case; // the smallest reproduction, each script at most five lines
	std::vector<Matcher> match; // a difference belongs to the class when any matcher matches
};

// tests/compare/format.md §7. Classes are tried in file order; the
// first that matches takes the difference.
struct Ledger {
	std::vector<LedgerClass> classes;
};
bool read_ledger(const snapshot_io::JsonValue &p_value, Ledger &r_ledger, snapshot_io::JsonErrors &r_errors);

struct Summary {
	size_t total = 0;
	size_t classified = 0;
	size_t unclassified = 0;
	// Differences that the previous run's differences did not have; null
	// previous: every one.
	size_t added = 0;
	std::map<std::string, size_t> by_class; // every class of the ledger, 0 included
};

// For each difference, the index of its class in the ledger, or -1.
std::vector<int> classify(const std::vector<Difference> &p_differences, const Ledger &p_ledger);
Summary summarize(const std::vector<Difference> &p_differences, const std::vector<int> &p_classes, const Ledger &p_ledger, const std::vector<Difference> *p_previous);

// One JSON object per line: class ("" when unclassified), side, kind, file,
// a, b. read_differences() reads them back as the previous run's.
bool write_differences(const std::vector<Difference> &p_differences, const std::vector<int> &p_classes, const Ledger &p_ledger, const std::string &p_path, std::string &r_error);
bool read_differences(const std::string &p_path, std::vector<Difference> &r_differences, std::string &r_error);

} // namespace petrichor::compare
