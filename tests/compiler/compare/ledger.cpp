#include "compare/diff.h"

#include <set>
#include <utility>

namespace petrichor::compare {

using snapshot_io::JsonErrors;
using snapshot_io::JsonFields;
using snapshot_io::JsonKind;
using snapshot_io::JsonValue;

namespace {

constexpr int64_t LEDGER_FORMAT = 1;
constexpr Side SIDES[] = { Side::OnlyA, Side::OnlyB, Side::Changed };
constexpr Conclusion CONCLUSIONS[] = { Conclusion::OldWrong, Conclusion::NewWrong, Conclusion::Spec, Conclusion::Engine, Conclusion::Unspecified, Conclusion::Wording, Conclusion::Runtime, Conclusion::OldOrder, Conclusion::Tool };

bool side_named(std::string_view p_name, Side &r_side) {
	for (const Side side : SIDES) {
		if (p_name == side_name(side)) {
			r_side = side;
			return true;
		}
	}
	return false;
}

bool special(char p_char) {
	return p_char == '*' || p_char == '?' || p_char == '\\';
}

// A pattern's one possible fault: a backslash before anything but "*", "?"
// or a backslash, or at its end.
bool pattern_valid(std::string_view p_pattern) {
	for (size_t i = 0; i < p_pattern.size(); i++) {
		if (p_pattern[i] == '\\') {
			if (i + 1 == p_pattern.size() || !special(p_pattern[i + 1])) {
				return false;
			}
			i++;
		}
	}
	return true;
}

bool matches(const Matcher &p_matcher, const Difference &p_difference) {
	if ((p_matcher.kind && *p_matcher.kind != p_difference.kind) || (p_matcher.side && *p_matcher.side != p_difference.side)) {
		return false;
	}
	const auto fits = [](const std::optional<std::string> &p_pattern, const std::string &p_text) {
		return !p_pattern || wildcard_match(*p_pattern, p_text);
	};
	return fits(p_matcher.file, p_difference.file) && fits(p_matcher.a, p_difference.a) && fits(p_matcher.b, p_difference.b);
}

void read_pattern(JsonFields &p_fields, std::string_view p_key, std::optional<std::string> &r_pattern) {
	const JsonValue *value = p_fields.optional(p_key, JsonKind::String);
	if (!value) {
		return;
	}
	if (!pattern_valid(value->string())) {
		p_fields.errors().add(p_fields.where(p_key), "a backslash in a pattern goes before \"*\", \"?\" or another backslash");
		return;
	}
	r_pattern = value->string();
}

Matcher read_matcher(const JsonValue &p_value, std::string p_where, JsonErrors &r_errors) {
	JsonFields fields(p_value, std::move(p_where), r_errors);
	Matcher matcher;
	if (const JsonValue *kind = fields.optional("kind", JsonKind::String)) {
		RecordKind named = RecordKind::Summary;
		if (kind_named(kind->string(), named)) {
			matcher.kind = named;
		} else {
			r_errors.add(fields.where("kind"), "no kind of record is named \"" + kind->string() + "\"");
		}
	}
	if (const JsonValue *side = fields.optional("side", JsonKind::String)) {
		Side named = Side::OnlyA;
		if (side_named(side->string(), named)) {
			matcher.side = named;
		} else {
			r_errors.add(fields.where("side"), "no side is named \"" + side->string() + "\"; it is only-a, only-b or changed");
		}
	}
	read_pattern(fields, "file", matcher.file);
	read_pattern(fields, "a", matcher.a);
	read_pattern(fields, "b", matcher.b);
	fields.finish();
	return matcher;
}

// A class's text members are what the rewrite plan's section 5 has every
// entry record; with one empty, its differences would count as classified
// without it.
void read_text(JsonFields &p_fields, std::string_view p_key, std::string &r_text) {
	if (p_fields.required(p_key, r_text) && r_text.empty()) {
		p_fields.errors().add(p_fields.where(p_key), "is empty");
	}
}

LedgerClass read_class(const JsonValue &p_value, std::string p_where, std::set<std::string> &r_ids, JsonErrors &r_errors) {
	JsonFields fields(p_value, std::move(p_where), r_errors);
	LedgerClass result;
	read_text(fields, "id", result.id);
	if (!result.id.empty() && !r_ids.insert(result.id).second) {
		r_errors.add(fields.where("id"), "another class is also named \"" + result.id + "\"");
	}
	std::string conclusion;
	if (fields.required("conclusion", conclusion)) {
		bool known = false;
		for (const Conclusion each : CONCLUSIONS) {
			if (conclusion == conclusion_name(each)) {
				result.conclusion = each;
				known = true;
			}
		}
		if (!known) {
			r_errors.add(fields.where("conclusion"), "no conclusion is named \"" + conclusion + "\"");
		}
	}
	read_text(fields, "summary", result.summary);
	read_text(fields, "source", result.source);
	read_text(fields, "case", result.minimal_case);
	if (const JsonValue *match = fields.required("match", JsonKind::Array)) {
		for (size_t i = 0; i < match->array().size(); i++) {
			result.match.push_back(read_matcher(match->array()[i], fields.where("match") + "[" + std::to_string(i) + "]", r_errors));
		}
	}
	fields.finish();
	return result;
}

} // namespace

const char *conclusion_name(Conclusion p_conclusion) {
	switch (p_conclusion) {
		case Conclusion::OldWrong:
			return "old-wrong";
		case Conclusion::NewWrong:
			return "new-wrong";
		case Conclusion::Spec:
			return "spec";
		case Conclusion::Engine:
			return "engine";
		case Conclusion::Unspecified:
			return "unspecified";
		case Conclusion::Wording:
			return "wording";
		case Conclusion::Runtime:
			return "runtime";
		case Conclusion::OldOrder:
			return "old-order";
		case Conclusion::Tool:
			return "tool";
	}
	return "";
}

// Only the last "*" passed is ever returned to: whatever an earlier one would
// take more of, the later one can take instead. At most text times pattern
// steps.
bool wildcard_match(std::string_view p_pattern, std::string_view p_text) {
	constexpr size_t NONE = std::string_view::npos;
	size_t pattern = 0;
	size_t text = 0;
	size_t star = NONE; // the pattern's position after the last "*" passed
	size_t star_text = 0; // where the text after the bytes that "*" takes begins
	while (text < p_text.size()) {
		if (pattern < p_pattern.size()) {
			const char each = p_pattern[pattern];
			if (each == '*') {
				star = ++pattern;
				star_text = text;
				continue;
			}
			const bool escaped = each == '\\' && pattern + 1 < p_pattern.size() && special(p_pattern[pattern + 1]);
			if (each == '?' || p_text[text] == (escaped ? p_pattern[pattern + 1] : each)) {
				pattern += escaped ? 2 : 1;
				text++;
				continue;
			}
		}
		if (star == NONE) {
			return false;
		}
		pattern = star;
		text = ++star_text;
	}
	while (pattern < p_pattern.size() && p_pattern[pattern] == '*') {
		pattern++;
	}
	return pattern == p_pattern.size();
}

bool read_ledger(const JsonValue &p_value, Ledger &r_ledger, JsonErrors &r_errors) {
	const size_t errors_before = r_errors.messages.size();
	r_ledger.classes.clear();
	JsonFields fields(p_value, "ledger", r_errors);
	int64_t format = 0;
	if (fields.required("format", format) && format != LEDGER_FORMAT) {
		r_errors.add(fields.where("format"), "this tool reads ledgers of format " + std::to_string(LEDGER_FORMAT) + ", not " + std::to_string(format));
	}
	if (const JsonValue *classes = fields.required("classes", JsonKind::Array)) {
		std::set<std::string> ids;
		for (size_t i = 0; i < classes->array().size(); i++) {
			r_ledger.classes.push_back(read_class(classes->array()[i], fields.where("classes") + "[" + std::to_string(i) + "]", ids, r_errors));
		}
	}
	fields.finish();
	return r_errors.messages.size() == errors_before;
}

std::vector<int> classify(const std::vector<Difference> &p_differences, const Ledger &p_ledger) {
	std::vector<int> classes(p_differences.size(), -1);
	for (size_t i = 0; i < p_differences.size(); i++) {
		for (size_t c = 0; c < p_ledger.classes.size() && classes[i] < 0; c++) {
			for (const Matcher &matcher : p_ledger.classes[c].match) {
				if (matches(matcher, p_differences[i])) {
					classes[i] = int(c);
					break;
				}
			}
		}
	}
	return classes;
}

Summary summarize(const std::vector<Difference> &p_differences, const std::vector<int> &p_classes, const Ledger &p_ledger, const std::vector<Difference> *p_previous) {
	Summary summary;
	summary.total = p_differences.size();
	for (const LedgerClass &each : p_ledger.classes) {
		summary.by_class[each.id] = 0;
	}
	for (const int each : p_classes) {
		if (each < 0) {
			summary.unclassified++;
		} else {
			summary.classified++;
			summary.by_class[p_ledger.classes[size_t(each)].id]++;
		}
	}
	if (!p_previous) {
		summary.added = summary.total;
		return summary;
	}
	std::map<Difference, size_t> before; // each difference of the previous run, as often as it had it
	for (const Difference &each : *p_previous) {
		before[each]++;
	}
	for (const Difference &each : p_differences) {
		const auto found = before.find(each);
		if (found != before.end() && found->second > 0) {
			found->second--;
		} else {
			summary.added++;
		}
	}
	return summary;
}

bool write_differences(const std::vector<Difference> &p_differences, const std::vector<int> &p_classes, const Ledger &p_ledger, const std::string &p_path, std::string &r_error) {
	if (p_classes.size() != p_differences.size()) {
		r_error = "write_differences(): " + std::to_string(p_differences.size()) + " differences and " + std::to_string(p_classes.size()) + " classes";
		return false;
	}
	std::string text;
	for (size_t i = 0; i < p_differences.size(); i++) {
		const Difference &difference = p_differences[i];
		snapshot_io::JsonWriter writer;
		writer.begin_object();
		writer.key("class");
		writer.string(p_classes[i] < 0 ? std::string() : p_ledger.classes[size_t(p_classes[i])].id);
		writer.key("side");
		writer.string(side_name(difference.side));
		writer.key("kind");
		writer.string(kind_name(difference.kind));
		writer.key("file");
		writer.string(difference.file);
		writer.key("a");
		writer.string(difference.a);
		writer.key("b");
		writer.string(difference.b);
		writer.end_object();
		text += writer.take();
		text += '\n';
	}
	return snapshot_io::write_file(p_path, text, r_error);
}

bool read_differences(const std::string &p_path, std::vector<Difference> &r_differences, std::string &r_error) {
	r_differences.clear();
	const std::optional<std::string> text = snapshot_io::read_file(p_path);
	if (!text) {
		r_error = p_path + ": cannot be read";
		return false;
	}
	size_t line = 0;
	for (size_t start = 0; start < text->size();) {
		size_t end = text->find('\n', start);
		if (end == std::string::npos) {
			end = text->size();
		}
		const std::string_view each = std::string_view(*text).substr(start, end - start);
		start = end + 1;
		line++;
		const std::string where = p_path + ":" + std::to_string(line);
		JsonValue value;
		std::string error;
		if (!snapshot_io::parse_json(each, value, error)) {
			r_error = where + ": " + error;
			return false;
		}
		JsonErrors errors;
		JsonFields fields(value, where, errors);
		Difference difference;
		std::string class_id, side, kind;
		fields.required("class", class_id);
		if (fields.required("side", side) && !side_named(side, difference.side)) {
			errors.add(fields.where("side"), "no side is named \"" + side + "\"");
		}
		if (fields.required("kind", kind) && !kind_named(kind, difference.kind)) {
			errors.add(fields.where("kind"), "no kind of record is named \"" + kind + "\"");
		}
		fields.required("file", difference.file);
		fields.required("a", difference.a);
		fields.required("b", difference.b);
		fields.finish();
		if (!errors.empty()) {
			r_error = errors.messages.front();
			return false;
		}
		r_differences.push_back(std::move(difference));
	}
	return true;
}

} // namespace petrichor::compare
