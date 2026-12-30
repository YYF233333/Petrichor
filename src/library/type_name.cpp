#include "exec/function.h"
#include "library/value.h"

#include <charconv>
#include <string_view>

namespace petrichor::library {

namespace {

// Front.escape spells escaped ASCII as _hh, including the underscore (lean/Front/Naming.lean).
std::string unescape(std::string_view p_segment) {
	std::string text;
	text.reserve(p_segment.size());
	for (size_t i = 0; i < p_segment.size(); i++) {
		char c = p_segment[i];
		if (c == '_' && i + 2 < p_segment.size()) {
			const char *digits = p_segment.data() + i + 1;
			unsigned code;
			if (std::from_chars(digits, digits + 2, code, 16).ptr == digits + 2) {
				c = char(code);
				i += 2;
			}
		}
		text += c;
	}
	return text;
}

std::string shown_symbol(std::string_view p_name) {
	// Only the path segment is escaped. Keep underscores in the names that follow it.
	for (std::string_view prefix : { "script.in.", "extern." }) {
		if (p_name.substr(0, prefix.size()) == prefix) {
			p_name.remove_prefix(prefix.size());
			const size_t end = p_name.find('.');
			return unescape(p_name.substr(0, end)) + (end == p_name.npos ? "" : std::string(p_name.substr(end)));
		}
	}
	const size_t dot = p_name.find('.');
	const auto root = p_name.substr(0, dot);
	return std::string(dot != p_name.npos && (root == "script" || root == "native" || root == "class") ? p_name.substr(dot + 1) : p_name);
}

// A specialized script class carries its type arguments in one escaped segment of its name
// (Generic.segment and typeText in lean/Front/Build/Generic.lean).
struct Arguments {
	std::string_view rest;

	bool take(char p_c) {
		if (rest.empty() || rest.front() != p_c) {
			return false;
		}
		rest.remove_prefix(1);
		return true;
	}

	// A list is [T][U] in a script type and [T,U] in Dictionary and Result.
	std::string list(bool p_optional = false) {
		std::string text;
		while (take('[')) {
			do {
				if (!text.empty()) {
					text += ", ";
				}
				text += type();
				if (p_optional) {
					text += " = ...";
				}
			} while (take(','));
			take(']');
		}
		return text;
	}

	std::string type() {
		const auto name = rest.substr(0, rest.find_first_of("[],;"));
		rest.remove_prefix(name.size());
		if (name == "func" || name == "async") {
			take('[');
			std::string params = list();
			take(';');
			const auto append = [&](const std::string &p_more) {
				if (!p_more.empty()) {
					params += (params.empty() ? "" : ", ") + p_more;
				}
			};
			append(list(true));
			take(';');
			if (!take(';')) {
				append("...Array[" + type() + "]");
				take(';');
			}
			const std::string result = type();
			take(']');
			return (name == "async" ? "async func(" : "func(") + params + ") -> " + result;
		}
		if (name == "Option") {
			const bool function = rest.substr(0, 6) == "[func[" || rest.substr(0, 7) == "[async[";
			const auto inner = list();
			return function ? "(" + inner + ")?" : inner + "?";
		}
		if (name == "Signal" && take('[')) {
			const auto params = list();
			take(']');
			return "signal(" + params + ")";
		}
		const auto args = list();
		return shown_symbol(name) + (args.empty() ? "" : "[" + args + "]");
	}
};

std::string listed(const std::vector<std::string> &p_parts) {
	std::string text;
	for (const std::string &part : p_parts) {
		text += (text.empty() ? "" : ", ") + part;
	}
	return text;
}

// Core-E has an async function as one that gives its task, and so has one that returns a Task the same type.
std::string function_type(const Type &p_type) {
	const exec::Signature all(p_type);
	std::vector<std::string> params;
	for (const Type *param : all.params) {
		params.push_back(display_type(*param) + (params.size() < all.least ? "" : " = ..."));
	}
	if (all.rest) {
		params.push_back("...Array[" + display_type(*all.rest) + "]");
	}
	const bool async = all.result->kind == exec::ValueKind::TASK && !all.result->args.empty();
	return (async ? "async func(" : "func(") + listed(params) + ") -> " + display_type(async ? *all.result->args[0] : *all.result);
}

} // namespace

// As `shown` in lean/Front/Text.lean writes it.
std::string display_type(const Type &p_type) {
	if (is_option(p_type)) {
		const std::string inner = display_type(*p_type.args[0]);
		return p_type.args[0]->kind == exec::ValueKind::FUNC ? "(" + inner + ")?" : inner + "?";
	}
	if (p_type.kind == exec::ValueKind::FUNC) {
		return function_type(p_type);
	}
	if (p_type.kind == exec::ValueKind::TUPLE && p_type.name.empty()) {
		std::vector<std::string> fields;
		for (const exec::Part &part : p_type.cases.front().parts) {
			fields.push_back(part.name + ": " + display_type(*part.type));
		}
		return fields.empty() ? "void" : "(" + listed(fields) + ")";
	}
	const std::string_view name = p_type.name;
	const size_t mark = name.find(".is.");
	std::string text = shown_symbol(name.substr(0, mark));
	if (mark != name.npos) {
		const auto rest = name.substr(mark + 4);
		const auto args = rest.substr(0, rest.find('.'));
		text += "[" + Arguments{ unescape(args) }.list() + "]";
		text += rest.substr(args.size());
	}
	for (size_t i = 0; i < p_type.args.size(); i++) {
		text += i ? ", " : "[";
		text += display_type(*p_type.args[i]);
	}
	return p_type.args.empty() ? text : text + "]";
}

} // namespace petrichor::library
