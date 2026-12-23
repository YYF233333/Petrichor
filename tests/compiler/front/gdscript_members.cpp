#include "front/gdscript_members.h"

#include <algorithm>
#include <cctype>
#include <charconv>
#include <optional>
#include <sstream>
#include <string_view>
#include <vector>

namespace petrichor::tests {

namespace snapshot = compiler::snapshot;
using snapshot::ForeignMembers;
using snapshot::ForeignMethod;
using snapshot::ForeignParam;
using snapshot::ForeignType;

namespace {

// By their Variant::Type (engine 6b1d992 core/variant/variant.h).
const char *const TYPES[] = { "", "bool", "int", "float", "String", "Vector2", "Vector2i", "Rect2", "Rect2i", "Vector3", "Vector3i", "Transform2D", "Vector4", "Vector4i", "Plane", "Quaternion", "AABB", "Basis", "Transform3D", "Projection", "Color", "StringName", "NodePath", "RID", "", "Callable", "Signal", "Dictionary", "Array", "PackedByteArray", "PackedInt32Array", "PackedInt64Array", "PackedFloat32Array", "PackedFloat64Array", "PackedStringArray", "PackedVector2Array", "PackedVector3Array", "PackedColorArray", "PackedVector4Array" };
constexpr uint8_t INT = 2, OBJECT = 24, DICTIONARY = 27, ARRAY = 28;
constexpr uint32_t HINT_ARRAY_TYPE = 31, HINT_DICTIONARY_TYPE = 38, USAGE_NIL_IS_VARIANT = 1 << 17;

std::string_view trimmed(std::string_view p_text) {
	const auto space = [](char p_char) { return std::isspace(static_cast<unsigned char>(p_char)) != 0; };
	while (!p_text.empty() && space(p_text.front())) {
		p_text.remove_prefix(1);
	}
	while (!p_text.empty() && space(p_text.back())) {
		p_text.remove_suffix(1);
	}
	return p_text;
}

bool is_word(char p_char) {
	return std::isalnum(static_cast<unsigned char>(p_char)) || p_char == '_';
}

bool is_name(std::string_view p_text) {
	return !p_text.empty() && !std::isdigit(static_cast<unsigned char>(p_text[0])) && std::all_of(p_text.begin(), p_text.end(), is_word);
}

// Where the bracket at `p_open` ends, or npos.
size_t closing(std::string_view p_text, size_t p_open) {
	int depth = 0;
	for (size_t i = p_open; i < p_text.size(); i++) {
		depth += p_text[i] == '(' ? 1 : (p_text[i] == ')' ? -1 : 0);
		if (depth == 0) {
			return i;
		}
	}
	return std::string_view::npos;
}

// The text without comments and what stands in strings, and with a declaration that goes on
// over several lines in one.
std::vector<std::string> lines_of(const std::string &p_text) {
	std::vector<std::string> lines(1);
	int depth = 0;
	for (size_t i = 0; i < p_text.size(); i++) {
		const char c = p_text[i];
		if (c == '#') {
			i = std::min(p_text.find('\n', i), p_text.size()) - 1;
		} else if (c == '"' || c == '\'') {
			const std::string three(3, c);
			const std::string end = p_text.compare(i, 3, three) == 0 ? three : std::string(1, c);
			size_t at = i + end.size();
			while (at < p_text.size() && p_text.compare(at, end.size(), end) != 0) {
				at += p_text[at] == '\\' ? 2 : 1;
			}
			i = at + end.size() - 1;
			lines.back() += "\"\"";
		} else if (c == '\\' && i + 1 < p_text.size() && (p_text[i + 1] == '\n' || p_text[i + 1] == '\r')) {
			i += p_text[i + 1] == '\r' ? 2 : 1;
		} else if (c == '\n' && depth == 0) {
			lines.emplace_back();
		} else if (c != '\r') {
			depth += c == '(' || c == '[' || c == '{' ? 1 : (c == ')' || c == ']' || c == '}' ? -1 : 0);
			lines.back() += c == '\n' ? ' ' : c;
		}
	}
	return lines;
}

// The parts between the commas outside all brackets.
std::vector<std::string_view> parts_of(std::string_view p_text) {
	std::vector<std::string_view> parts;
	int depth = 0;
	size_t from = 0;
	for (size_t i = 0; i <= p_text.size(); i++) {
		if (i == p_text.size() || (p_text[i] == ',' && depth == 0)) {
			if (const std::string_view part = trimmed(p_text.substr(from, i - from)); !part.empty()) {
				parts.push_back(part);
			}
			from = i + 1;
		} else {
			depth += p_text[i] == '(' || p_text[i] == '[' || p_text[i] == '{' ? 1 : (p_text[i] == ')' || p_text[i] == ']' || p_text[i] == '}' ? -1 : 0);
		}
	}
	return parts;
}

ForeignType untyped() {
	ForeignType type;
	type.usage = USAGE_NIL_IS_VARIANT;
	return type;
}

snapshot::ForeignConstant constant(std::string_view p_name, ForeignType p_type, std::optional<int64_t> p_number = std::nullopt) {
	return { std::string(p_name), std::move(p_type), p_number };
}

std::optional<int64_t> number_of(std::string_view p_text) {
	const std::string_view text = trimmed(p_text);
	int64_t number = 0;
	const auto [end, error] = std::from_chars(text.data(), text.data() + text.size(), number);
	return !text.empty() && error == std::errc() && end == text.data() + text.size() ? std::optional<int64_t>(number) : std::nullopt;
}

class Reader {
public:
	explicit Reader(const NameKinds &p_kinds) :
			kinds_(p_kinds) {}

	ForeignMembers members;

	// A line that begins at the left edge. It leaves out a member that it cannot tell for
	// certain, and the members then count as incomplete.
	void declaration(std::string_view p_line) {
		sure_ = true;
		exported_ = false;
		std::string_view line = without_annotations(trimmed(p_line));
		const auto takes = [&](std::string_view p_word) {
			if (line.substr(0, p_word.size()) != p_word || line.size() <= p_word.size() || is_word(line[p_word.size()])) {
				return false;
			}
			line = trimmed(line.substr(p_word.size()));
			return true;
		};
		if (takes("class_name")) {
			const size_t extends = line.find("extends ");
			line = extends == std::string_view::npos ? std::string_view() : line.substr(extends);
		}
		const bool is_static = takes("static");
		if (line.empty() || line == "pass") {
			return;
		} else if (takes("extends")) {
			below_script_ = kinds_(std::string(line)) != NameKind::Engine;
		} else if (takes("func")) {
			ForeignMethod method = method_of(line);
			method.is_static = is_static;
			add(members.methods, std::move(method));
		} else if (takes("var")) {
			ForeignParam param = param_of(line, true);
			if (exported_ && param.has_default && param.type.variant == 0) {
				param.type = type_of_value(line.substr(line.find('=') + 1));
			}
			add(members.properties, snapshot::ForeignProperty{ std::move(param.name), std::move(param.type) });
		} else if (takes("signal")) {
			add(members.signals, snapshot::ForeignSignal{ std::string(trimmed(line.substr(0, line.find('(')))) });
		} else if (takes("const")) {
			ForeignParam param = param_of(line, true);
			const std::string_view value = line.substr(std::min(line.find('='), line.size() - 1) + 1);
			const std::optional<int64_t> number = number_of(value);
			if (line.find(':') == std::string_view::npos) {
				param.type = type_of_value(value);
			}
			sure_ = sure_ && param.type.variant != 0 && param.type.variant != OBJECT && (param.type.variant != INT || number);
			add(members.constants, constant(param.name, std::move(param.type), number));
		} else if (takes("enum")) {
			cases(line);
		} else if (takes("class")) {
			// A constant script.
			ForeignType type;
			type.variant = OBJECT;
			type.class_name = "GDScript";
			add(members.constants, constant(line.substr(0, line.find_first_of(" :")), std::move(type)));
		} else {
			members.complete = false;
		}
	}

private:
	template <typename T>
	void add(std::vector<T> &r_list, T p_member) {
		if (sure_ && is_name(p_member.name)) {
			r_list.push_back(std::move(p_member));
		} else {
			members.complete = false;
		}
	}

	std::string_view without_annotations(std::string_view p_line) {
		while (!p_line.empty() && p_line[0] == '@') {
			size_t end = 1;
			while (end < p_line.size() && is_word(p_line[end])) {
				end++;
			}
			exported_ = exported_ || p_line.substr(0, 7) == "@export";
			members.is_abstract = members.is_abstract || (p_line == "@abstract" || p_line.substr(0, 20) == "@abstract class_name");
			p_line = trimmed(p_line.substr(p_line[end == p_line.size() ? 0 : end] == '(' ? closing(p_line, end) + 1 : end));
		}
		return p_line;
	}

	ForeignType type_of(std::string_view p_text) {
		const std::string_view text = trimmed(p_text);
		ForeignType type;
		if (text == "Variant") {
			return untyped();
		}
		if (text == "void") {
			return type;
		}
		if (const auto known = std::find(std::begin(TYPES) + 1, std::end(TYPES), text); known != std::end(TYPES)) {
			type.variant = uint8_t(known - std::begin(TYPES));
			return type;
		}
		if (const size_t open = text.find('['); open != std::string_view::npos && text.back() == ']') {
			const bool array = trimmed(text.substr(0, open)) == "Array";
			for (const std::string_view element : parts_of(text.substr(open + 1, text.size() - open - 2))) {
				const ForeignType of = type_of(element);
				sure_ = sure_ && of.variant != 0 && of.hint == 0;
				type.hint_string += (type.hint_string.empty() ? "" : ";") + std::string(element);
			}
			type.variant = array ? ARRAY : DICTIONARY;
			type.hint = array ? HINT_ARRAY_TYPE : HINT_DICTIONARY_TYPE;
			return type;
		}
		// Else an enum, or a class or a constant of the script.
		sure_ = sure_ && kinds_(std::string(text)) != NameKind::None;
		type.variant = OBJECT;
		type.class_name = std::string(text);
		return type;
	}

	ForeignType type_of_value(std::string_view p_text) {
		const std::string_view text = trimmed(p_text);
		const bool number = !text.empty() && text.find_first_not_of("-0123456789.") == std::string_view::npos;
		const char *type = text == "\"\"" ? "String" : (text == "true" || text == "false" ? "bool" : (!number ? "" : (text.find('.') == std::string_view::npos ? "int" : "float")));
		sure_ = sure_ && *type != 0;
		return type_of(type);
	}

	// `name`, `name: T`, `name = 1`, `name: T = 1` or `name := 1`, with accessors behind it for
	// a variable.
	ForeignParam param_of(std::string_view p_text, bool p_member = false) {
		size_t end = 0;
		while (end < p_text.size() && is_word(p_text[end])) {
			end++;
		}
		ForeignParam param;
		param.name = std::string(p_text.substr(0, end));
		const std::string_view rest = trimmed(p_text.substr(end));
		const size_t equals = rest.find('=');
		param.has_default = equals != std::string_view::npos;
		if (rest.empty() || rest[0] != ':' || rest == ":") {
			param.type = untyped();
		} else if (equals == 1) {
			param.type = type_of_value(rest.substr(2));
		} else {
			const size_t accessors = p_member ? rest.find(':', 1) : std::string_view::npos;
			param.type = type_of(rest.substr(1, std::min(equals, accessors) - 1));
		}
		return param;
	}

	ForeignMethod method_of(std::string_view p_text) {
		ForeignMethod method;
		const size_t open = p_text.find('(');
		const size_t close = open == std::string_view::npos ? open : closing(p_text, open);
		if (close == std::string_view::npos) {
			sure_ = false;
			return method;
		}
		method.name = std::string(trimmed(p_text.substr(0, open)));
		std::string_view params = p_text.substr(open + 1, close - open - 1);
		if (const size_t rest = params.find("..."); rest != std::string_view::npos) {
			method.is_vararg = true;
			params = params.substr(0, rest);
		}
		for (const std::string_view part : parts_of(params)) {
			method.params.push_back(param_of(part));
		}
		const std::string_view after = trimmed(p_text.substr(close + 1));
		if (after.substr(0, 2) == "->") {
			method.return_type = type_of(after.substr(2, after.find(':') - 2));
		} else if (method.name != "_init") {
			// It has the type of the method that it overrides, if there is one
			// (engine 6b1d992 modules/gdscript/gdscript_analyzer.cpp:1889-1905).
			method.return_type = untyped();
			sure_ = sure_ && !below_script_ && method.name[0] != '_';
		}
		return method;
	}

	// Those of an enum without a name are constants of the script. One with a name is a
	// constant itself.
	void cases(std::string_view p_text) {
		const size_t open = p_text.find('{');
		if (open == std::string_view::npos || p_text.back() != '}') {
			members.complete = false;
			return;
		}
		if (const std::string_view name = trimmed(p_text.substr(0, open)); !name.empty()) {
			add(members.constants, constant(name, type_of("Dictionary")));
			return;
		}
		int64_t next = 0;
		for (const std::string_view part : parts_of(p_text.substr(open + 1, p_text.size() - open - 2))) {
			const size_t equals = part.find('=');
			if (equals != std::string_view::npos) {
				const std::optional<int64_t> number = number_of(part.substr(equals + 1));
				sure_ = sure_ && number;
				next = number.value_or(0);
			}
			add(members.constants, constant(trimmed(part.substr(0, equals)), type_of("int"), next++));
		}
	}

	const NameKinds &kinds_;
	bool below_script_ = false;
	// Of the member that it reads.
	bool sure_ = true;
	bool exported_ = false;
};

std::string shown(const ForeignType &p_type) {
	if (p_type.variant == 0) {
		return p_type.usage & USAGE_NIL_IS_VARIANT ? "Variant" : "void";
	}
	std::string text = p_type.variant == OBJECT ? p_type.class_name : TYPES[p_type.variant];
	return p_type.hint_string.empty() || p_type.variant < DICTIONARY ? text : text + "[" + p_type.hint_string + "]";
}

std::string shown(const std::vector<ForeignParam> &p_params) {
	std::string text;
	for (const ForeignParam &param : p_params) {
		text += (text.empty() ? "" : ", ") + param.name + ": " + shown(param.type) + (param.has_default ? " = ?" : "");
	}
	return "(" + text + ")";
}

} // namespace

ForeignMembers read_gdscript(const std::string &p_text, const NameKinds &p_kinds) {
	Reader reader(p_kinds);
	reader.members.complete = true;
	for (const std::string &line : lines_of(p_text)) {
		if (!line.empty() && !std::isspace(static_cast<unsigned char>(line[0]))) {
			reader.declaration(line);
		}
	}
	return std::move(reader.members);
}

std::string shown(const ForeignMembers &p_members) {
	std::vector<std::string> lines;
	for (const ForeignMethod &method : p_members.methods) {
		lines.push_back((method.is_static ? "static func " : "func ") + method.name + shown(method.params) + (method.is_vararg ? "..." : "") + " -> " + shown(method.return_type));
	}
	for (const snapshot::ForeignProperty &property : p_members.properties) {
		lines.push_back("var " + property.name + ": " + shown(property.type));
	}
	for (const snapshot::ForeignSignal &signal : p_members.signals) {
		lines.push_back("signal " + signal.name);
	}
	for (const snapshot::ForeignConstant &constant : p_members.constants) {
		lines.push_back("const " + constant.name + ": " + shown(constant.type) + (constant.number ? " = " + std::to_string(*constant.number) : ""));
	}
	std::sort(lines.begin(), lines.end());
	std::string text = std::string(p_members.complete ? "" : "partial\n") + (p_members.is_abstract ? "abstract\n" : "");
	for (const std::string &line : lines) {
		text += line + "\n";
	}
	return text;
}

} // namespace petrichor::tests
