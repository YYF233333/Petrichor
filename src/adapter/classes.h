#pragma once

#include "exec/exec.h"

#include <cstdint>
#include <map>
#include <memory>
#include <string>
#include <vector>

namespace petrichor {

namespace k = exec::k;

// A member of a script's class: storage member.C.s, whose cell Empty+T each
// instance keeps at `offset`.
struct Member {
	std::string name;
	k::TyId content;
	uint32_t offset;
	uint32_t width; // Of T; the cell has one slot more, Full or Empty.
};

// A class whose code a program has.
struct ScriptClass {
	std::string name; // As Σ has it: script.Enemy, script.Enemy.Weapon.
	const ScriptClass *base = nullptr; // The script's class that it extends, or none.
	std::string engine; // The engine's class that it extends, over all its bases.
	std::vector<Member> members; // Its own, in the instance behind those of the base.
	uint32_t slots = 0; // Of all members of an instance.

	// Whether it is the class of that name or extends it.
	bool derives(const std::string &p_name) const;
};

// The classes of a program: that of its file and the ones inside of it. Others
// that it names have their code in the program of another file.
class ProgramClasses {
	std::map<std::string, ScriptClass> classes;
	const ScriptClass *file_class = nullptr;

	bool read(const exec::Image &p_image, std::string &r_error);

public:
	// Made when they are first asked for, and there as long as the image. Null
	// with why where the program is not that of a file.
	static const ProgramClasses *of(const exec::Image &p_image, std::string &r_error);

	const ScriptClass &file() const { return *file_class; }
	const std::map<std::string, ScriptClass> &all() const { return classes; }
	// Null for a class of another file.
	const ScriptClass *find(const std::string &p_name) const;
};

} // namespace petrichor
