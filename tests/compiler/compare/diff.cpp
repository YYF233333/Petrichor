#include "compare/diff.h"

#include <algorithm>
#include <iterator>
#include <map>
#include <set>
#include <tuple>
#include <utility>

namespace petrichor::compare {

namespace {

std::string joined(const std::vector<std::string> &p_fields) {
	std::string text;
	for (size_t i = 0; i < p_fields.size(); i++) {
		if (i > 0) {
			text += '\t';
		}
		text += p_fields[i];
	}
	return text;
}

std::vector<std::string> key_of(const Record &p_record) {
	const size_t count = std::min(p_record.key_fields(), p_record.fields.size());
	return std::vector<std::string>(p_record.fields.begin(), p_record.fields.begin() + count);
}

// Of a record only in A, one only in B, or a pair of them.
Difference difference(const Record *p_a, const Record *p_b) {
	const Record &record = p_a ? *p_a : *p_b;
	Difference result;
	result.kind = record.kind;
	result.file = record.file;
	result.side = p_a && p_b ? Side::Changed : (p_a ? Side::OnlyA : Side::OnlyB);
	if (p_a) {
		result.a = joined(p_a->fields);
	}
	if (p_b) {
		result.b = joined(p_b->fields);
	}
	return result;
}

// The records of one kind and file that one side has more often than the
// other, paired where a key is unique among both sides' unmatched records.
void add_group(std::vector<Record> p_a, std::vector<Record> p_b, std::vector<Difference> &r_differences) {
	std::sort(p_a.begin(), p_a.end());
	std::sort(p_b.begin(), p_b.end());
	std::vector<Record> only_a;
	std::vector<Record> only_b;
	std::set_difference(p_a.begin(), p_a.end(), p_b.begin(), p_b.end(), std::back_inserter(only_a));
	std::set_difference(p_b.begin(), p_b.end(), p_a.begin(), p_a.end(), std::back_inserter(only_b));

	std::map<std::vector<std::string>, std::pair<size_t, size_t>> counts; // per key, on A and on B
	for (const Record &record : only_a) {
		counts[key_of(record)].first++;
	}
	for (const Record &record : only_b) {
		counts[key_of(record)].second++;
	}
	const auto paired = [&](const Record &p_record) {
		const std::pair<size_t, size_t> &count = counts[key_of(p_record)];
		return count.first == 1 && count.second == 1;
	};
	std::map<std::vector<std::string>, const Record *> partners; // B's record of each paired key
	for (const Record &record : only_b) {
		if (paired(record)) {
			partners[key_of(record)] = &record;
		} else {
			r_differences.push_back(difference(nullptr, &record));
		}
	}
	for (const Record &record : only_a) {
		r_differences.push_back(difference(&record, paired(record) ? partners[key_of(record)] : nullptr));
	}
}

} // namespace

const char *side_name(Side p_side) {
	switch (p_side) {
		case Side::OnlyA:
			return "only-a";
		case Side::OnlyB:
			return "only-b";
		case Side::Changed:
			return "changed";
	}
	return "";
}

bool Difference::operator==(const Difference &p_other) const {
	return kind == p_other.kind && file == p_other.file && side == p_other.side && a == p_other.a && b == p_other.b;
}

bool Difference::operator<(const Difference &p_other) const {
	return std::tie(kind, file, side, a, b) < std::tie(p_other.kind, p_other.file, p_other.side, p_other.a, p_other.b);
}

std::vector<Difference> diff(const Observations &p_a, const Observations &p_b, std::vector<RecordKind> &r_skipped) {
	r_skipped.clear();
	std::set<RecordKind> declared = p_a.kinds;
	declared.insert(p_b.kinds.begin(), p_b.kinds.end());
	std::set<RecordKind> compared;
	for (const RecordKind kind : declared) {
		if (p_a.kinds.count(kind) && p_b.kinds.count(kind)) {
			compared.insert(kind);
		} else {
			r_skipped.push_back(kind);
		}
	}

	std::map<std::pair<RecordKind, std::string>, std::pair<std::vector<Record>, std::vector<Record>>> groups;
	for (const Record &record : p_a.records) {
		if (compared.count(record.kind)) {
			groups[{ record.kind, record.file }].first.push_back(record);
		}
	}
	for (const Record &record : p_b.records) {
		if (compared.count(record.kind)) {
			groups[{ record.kind, record.file }].second.push_back(record);
		}
	}
	std::vector<Difference> differences;
	for (auto &group : groups) {
		add_group(std::move(group.second.first), std::move(group.second.second), differences);
	}
	std::sort(differences.begin(), differences.end());
	return differences;
}

} // namespace petrichor::compare
