#include "compare/observations.h"

#include "adapter/editor/snapshot_json.h"
#include "compiler/base/source.h"

#include <algorithm>
#include <charconv>
#include <optional>
#include <tuple>

namespace petrichor::compare {

namespace {

constexpr const char *FIRST_LINE = "# compare observations 1";

constexpr RecordKind ALL_KINDS[] = { RecordKind::Summary, RecordKind::Diagnostic, RecordKind::Reference, RecordKind::NodePath, RecordKind::Module, RecordKind::Verify };

// escape_field() undone; false for a backslash that starts none of its escapes.
bool unescape(std::string_view p_text, std::string &r_text) {
	r_text.clear();
	for (size_t i = 0; i < p_text.size(); i++) {
		if (p_text[i] != '\\') {
			r_text += p_text[i];
			continue;
		}
		if (++i == p_text.size()) {
			return false;
		}
		switch (p_text[i]) {
			case '\\':
				r_text += '\\';
				break;
			case 't':
				r_text += '\t';
				break;
			case 'n':
				r_text += '\n';
				break;
			case 'r':
				r_text += '\r';
				break;
			default:
				return false;
		}
	}
	return true;
}

bool escaped(std::string_view p_text) {
	std::string ignored;
	return p_text.find_first_of("\t\n\r") == std::string_view::npos && unescape(p_text, ignored);
}

Record made(RecordKind p_kind, const std::string &p_file, const std::vector<std::string> &p_fields) {
	Record record;
	record.kind = p_kind;
	record.file = escape_field(p_file.empty() ? std::string("-") : p_file);
	for (const std::string &field : p_fields) {
		record.fields.push_back(escape_field(field));
	}
	return record;
}

std::string flag(bool p_value) {
	return p_value ? "true" : "false";
}

std::vector<std::string_view> split(std::string_view p_text, char p_separator) {
	std::vector<std::string_view> parts;
	size_t start = 0;
	for (size_t at = p_text.find(p_separator); at != std::string_view::npos; at = p_text.find(p_separator, start)) {
		parts.push_back(p_text.substr(start, at - start));
		start = at + 1;
	}
	parts.push_back(p_text.substr(start));
	return parts;
}

void add_class_records(const std::string &p_file, const std::string &p_class, const bytecode::Module &p_module, std::vector<Record> &r_records) {
	r_records.push_back(made(RecordKind::Module, p_file, { p_class, "class", p_module.global_name, p_module.base_class, p_module.base_script, flag(p_module.is_tool), flag(p_module.is_abstract) }));
	size_t lambdas = 0;
	for (const bytecode::Function &function : p_module.functions) {
		if (function.is_lambda) {
			lambdas++;
			continue;
		}
		std::string flags;
		const std::pair<bool, const char *> named[] = { { function.is_async, "async" }, { function.is_static, "static" }, { function.is_vararg, "vararg" }, { function.is_pub, "pub" },
			{ function.is_override, "override" }, { function.is_abstract, "abstract" }, { function.is_inherited, "inherited" } };
		for (const auto &[set, name] : named) {
			if (set) {
				flags += (flags.empty() ? "" : ",") + std::string(name);
			}
		}
		std::string params;
		for (const bytecode::Slot &param : function.params) {
			params += (params.empty() ? "" : ",") + param.name + ":" + bytecode::type_key(p_module.types, param.type);
		}
		r_records.push_back(made(RecordKind::Module, p_file, { p_class, "function " + function.name, flags, params, bytecode::type_key(p_module.types, function.result.type), std::to_string(function.defaults.size()), function.base_signature }));
	}
	r_records.push_back(made(RecordKind::Module, p_file, { p_class, "lambdas", std::to_string(lambdas) }));
	for (const bytecode::Module &inner : p_module.inner_classes) {
		add_class_records(p_file, p_class + "::" + inner.name, inner, r_records);
	}
}

} // namespace

const char *kind_name(RecordKind p_kind) {
	switch (p_kind) {
		case RecordKind::Summary:
			return "summary";
		case RecordKind::Diagnostic:
			return "diagnostic";
		case RecordKind::Reference:
			return "reference";
		case RecordKind::NodePath:
			return "node_path";
		case RecordKind::Module:
			return "module";
		case RecordKind::Verify:
			return "verify";
	}
	return "";
}

bool kind_named(std::string_view p_name, RecordKind &r_kind) {
	for (const RecordKind kind : ALL_KINDS) {
		if (p_name == kind_name(kind)) {
			r_kind = kind;
			return true;
		}
	}
	return false;
}

size_t Record::key_fields() const {
	switch (kind) {
		case RecordKind::Diagnostic:
		case RecordKind::Reference:
		case RecordKind::NodePath:
			return 1;
		case RecordKind::Module:
			return 2;
		case RecordKind::Summary:
		case RecordKind::Verify:
			return 0;
	}
	return 0;
}

bool Record::operator==(const Record &p_other) const {
	return kind == p_other.kind && file == p_other.file && fields == p_other.fields;
}

bool Record::operator<(const Record &p_other) const {
	return std::tie(kind, file, fields) < std::tie(p_other.kind, p_other.file, p_other.fields);
}

void Observations::sort() {
	std::sort(records.begin(), records.end());
}

bool write_observations(const Observations &p_observations, const std::string &p_path, std::string &r_error) {
	std::string kinds;
	for (const RecordKind kind : p_observations.kinds) {
		kinds += (kinds.empty() ? "" : ",") + std::string(kind_name(kind));
	}
	std::string text = std::string(FIRST_LINE) + "\n";
	text += "# pipeline " + escape_field(p_observations.pipeline) + "\n";
	text += "# snapshot " + escape_field(p_observations.snapshot) + "\n";
	text += "# build " + escape_field(p_observations.build) + "\n";
	text += "# seed " + std::to_string(p_observations.seed) + "\n";
	text += "# kinds " + kinds + "\n";
	for (const std::string &note : p_observations.notes) {
		text += "# note " + escape_field(note) + "\n";
	}
	std::vector<Record> records = p_observations.records;
	std::sort(records.begin(), records.end());
	for (const Record &record : records) {
		if (!escaped(record.file) || !std::all_of(record.fields.begin(), record.fields.end(), [](const std::string &p_field) { return escaped(p_field); })) {
			r_error = p_path + ": a " + kind_name(record.kind) + " record of " + record.file + " holds a field not made by escape_field().";
			return false;
		}
		text += kind_name(record.kind);
		text += "\t" + record.file;
		for (const std::string &field : record.fields) {
			text += "\t" + field;
		}
		text += "\n";
	}
	return snapshot_io::write_file(p_path, text, r_error);
}

bool read_observations(const std::string &p_path, Observations &r_observations, std::string &r_error) {
	const std::optional<std::string> bytes = snapshot_io::read_file(p_path);
	if (!bytes) {
		r_error = p_path + ": cannot be read.";
		return false;
	}
	std::vector<std::string_view> lines = split(*bytes, '\n');
	if (lines.back().empty()) {
		lines.pop_back();
	}
	const auto fail = [&](size_t p_line, const std::string &p_message) {
		r_error = p_path + ":" + std::to_string(p_line + 1) + ": " + p_message;
		return false;
	};
	if (lines.empty() || lines[0] != FIRST_LINE) {
		return fail(0, std::string("the first line is not \"") + FIRST_LINE + "\".");
	}
	Observations read;
	const char *const HEADERS[] = { "pipeline", "snapshot", "build", "seed", "kinds" };
	std::set<std::string> headers;
	size_t at = 1;
	for (; at < lines.size() && lines[at].substr(0, 2) == "# "; at++) {
		const std::string_view line = lines[at].substr(2);
		const size_t space = line.find(' ');
		const std::string name(line.substr(0, space));
		const std::string_view value = space == std::string_view::npos ? std::string_view() : line.substr(space + 1);
		std::string text;
		if (name != "note" && !headers.insert(name).second) {
			return fail(at, "\"# " + name + "\" is given twice.");
		}
		if (name == "seed") {
			const auto [end, problem] = std::from_chars(value.data(), value.data() + value.size(), read.seed);
			if (problem != std::errc() || end != value.data() + value.size() || value.empty()) {
				return fail(at, "the seed is not a number.");
			}
		} else if (name == "kinds") {
			for (const std::string_view kind_text : value.empty() ? std::vector<std::string_view>() : split(value, ',')) {
				RecordKind kind;
				if (!kind_named(kind_text, kind)) {
					return fail(at, "\"" + std::string(kind_text) + "\" is no kind of record.");
				}
				read.kinds.insert(kind);
			}
		} else if (!unescape(value, text)) {
			return fail(at, "\"# " + name + "\" holds a backslash that escapes nothing.");
		} else if (name == "pipeline") {
			read.pipeline = text;
		} else if (name == "snapshot") {
			read.snapshot = text;
		} else if (name == "build") {
			read.build = text;
		} else if (name == "note") {
			read.notes.push_back(text);
		} else {
			return fail(at, "\"# " + name + "\" is no header of observations.");
		}
	}
	for (const char *header : HEADERS) {
		if (!headers.count(header)) {
			return fail(at, std::string("the header lacks \"# ") + header + "\".");
		}
	}
	for (; at < lines.size(); at++) {
		const std::vector<std::string_view> parts = split(lines[at], '\t');
		Record record;
		if (parts.size() < 2 || !kind_named(parts[0], record.kind)) {
			return fail(at, "a record does not start with a kind and a file.");
		}
		record.file = std::string(parts[1]);
		for (size_t i = 2; i < parts.size(); i++) {
			record.fields.emplace_back(parts[i]);
		}
		if (record.fields.size() < record.key_fields()) {
			return fail(at, std::string("a ") + kind_name(record.kind) + " record lacks the fields that pair it.");
		}
		if (!escaped(record.file) || !std::all_of(record.fields.begin(), record.fields.end(), [](const std::string &p_field) { return escaped(p_field); })) {
			return fail(at, "a field holds a backslash that escapes nothing, or a carriage return.");
		}
		read.records.push_back(std::move(record));
	}
	r_observations = std::move(read);
	return true;
}

std::string escape_field(std::string_view p_text) {
	std::string result;
	result.reserve(p_text.size());
	for (const char c : p_text) {
		switch (c) {
			case '\\':
				result += "\\\\";
				break;
			case '\t':
				result += "\\t";
				break;
			case '\n':
				result += "\\n";
				break;
			case '\r':
				result += "\\r";
				break;
			default:
				result += c;
		}
	}
	return result;
}

std::string position(std::string_view p_text, uint32_t p_offset) {
	const compiler::base::SourcePosition at = compiler::base::LineTable(p_text).position(p_text, p_offset);
	return std::to_string(at.line) + ":" + std::to_string(at.column);
}

Record summary_record(int64_t p_scripts, int64_t p_scenes, int64_t p_resources, int64_t p_failed) {
	return made(RecordKind::Summary, "-", { "scripts=" + std::to_string(p_scripts), "scenes=" + std::to_string(p_scenes), "resources=" + std::to_string(p_resources), "failed=" + std::to_string(p_failed) });
}

Record diagnostic_record(const std::string &p_file, const DiagnosticFields &p_fields) {
	return made(RecordKind::Diagnostic, p_file, { p_fields.start, p_fields.severity, p_fields.message, p_fields.warning });
}

Record reference_record(const std::string &p_file, const ReferenceFields &p_fields) {
	return made(RecordKind::Reference, p_file,
			{ p_fields.start, p_fields.end, p_fields.via, p_fields.target, p_fields.declares, p_fields.overrides, p_fields.type, p_fields.scene, p_fields.node, p_fields.resource, p_fields.property, p_fields.connection,
					p_fields.named, p_fields.value_path });
}

Record node_path_record(const std::string &p_file, const NodePathFields &p_fields) {
	return made(RecordKind::NodePath, p_file, { p_fields.start, p_fields.end, p_fields.text, p_fields.scene, p_fields.from, p_fields.to });
}

void add_module_records(const std::string &p_file, const bytecode::Module &p_module, std::vector<Record> &r_records) {
	add_class_records(p_file, p_file, p_module, r_records);
}

Record verify_record(const std::string &p_file, const bytecode::Module &p_module) {
	std::string problem;
	if (bytecode::verify(p_module, problem)) {
		return made(RecordKind::Verify, p_file, { "ok" });
	}
	return made(RecordKind::Verify, p_file, { "fail", problem });
}

} // namespace petrichor::compare
