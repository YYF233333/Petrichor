#pragma once

#include "compiler/syntax/parser.h"

#include <cstdint>
#include <string>
#include <vector>

namespace petrichor::compiler::outline {

struct Base {
	enum class Kind : uint8_t { Implicit,
		Name,
		Qualified,
		Path };
	Kind kind = Kind::Implicit;
	std::string text;
};

struct Signal {
	std::string name;
	std::vector<std::string> params;
};

struct Header {
	std::string class_name;
	Base base;
	bool is_tool = false;
	bool is_abstract = false;
	std::string icon_path;
	std::vector<Signal> signals;
};

struct Function {
	std::string name;
	uint32_t line;
};

Header header(const syntax::ParsedFile &p_file);
std::vector<Function> functions(const syntax::ParsedFile &p_file, bool p_nested);

} // namespace petrichor::compiler::outline
