#include "adapter/classes.h"

#include <mutex>

namespace petrichor {

namespace {

const std::string SCRIPT = "script.";
const std::string MEMBER = "member.";

bool starts_with(const std::string &p_text, const std::string &p_prefix) {
	return p_text.compare(0, p_prefix.size(), p_prefix) == 0;
}

std::mutex mutex;
std::map<const exec::Image *, std::weak_ptr<const ProgramClasses>> made;

} // namespace

bool ScriptClass::derives(const std::string &p_name) const {
	const ScriptClass *at = this;
	while (at && at->name != p_name) {
		at = at->base;
	}
	return at;
}

const ScriptClass *ProgramClasses::find(const std::string &p_name) const {
	const auto found = classes.find(p_name);
	return found == classes.end() ? nullptr : &found->second;
}

const ProgramClasses *ProgramClasses::of(const exec::Image &p_image, std::string &r_error) {
	std::lock_guard<std::mutex> lock(mutex);
	if (const std::shared_ptr<const ProgramClasses> found = made[&p_image].lock()) {
		return found.get();
	}
	// The image lets go of it at its own end, and a later one can have its address.
	const std::shared_ptr<ProgramClasses> classes(new ProgramClasses());
	if (!classes->read(p_image, r_error)) {
		return nullptr;
	}
	made[&p_image] = classes;
	p_image.keep(classes);
	return classes.get();
}

bool ProgramClasses::read(const exec::Image &p_image, std::string &r_error) {
	const k::Program &p = p_image.program();
	std::map<std::string, std::string> bases; // Of each class that the program names.
	for (const k::TypeDecl &d : p.type_decls) {
		const k::TypeDecl::Cls *c = d.if_is<k::TypeDecl::Cls>();
		if (c && starts_with(p_image.str(c->name), SCRIPT)) {
			bases[p_image.str(c->name)] = c->base ? p_image.str(*c->base) : "RefCounted";
		}
	}
	if (bases.empty()) {
		r_error = "it declares no class script.<Name>";
		return false;
	}
	// An entry is of the class with the longest name that its own begins with.
	for (uint32_t i = 0; i < p.entries.size(); i++) {
		const std::string &entry = p_image.str(p.entries[i].name);
		std::string owner = entry;
		while (!owner.empty() && !bases.count(owner)) {
			const size_t dot = owner.rfind('.');
			owner.resize(dot == std::string::npos ? 0 : dot);
		}
		if (!owner.empty()) {
			classes[owner].name = owner;
		}
	}
	if (classes.empty() && bases.size() == 1) {
		classes[bases.begin()->first].name = bases.begin()->first;
	}
	for (auto &[name, cls] : classes) {
		if (!file_class || name.size() < file_class->name.size()) {
			file_class = &cls;
		}
	}
	if (!file_class) {
		r_error = "it has the code of no class";
		return false;
	}
	for (auto &[name, cls] : classes) {
		if (&cls != file_class && !starts_with(name, file_class->name + ".")) {
			r_error = "it has the code of " + file_class->name + " and " + name + ", and a file has one class";
			return false;
		}
		const std::string &base = bases[name];
		if (!starts_with(base, SCRIPT)) {
			cls.engine = base;
			continue;
		}
		const auto found = classes.find(base);
		if (found == classes.end()) {
			r_error = name + " extends " + base + ", a class of another file, which is not implemented yet";
			return false;
		}
		cls.base = &found->second;
	}
	for (auto &[name, cls] : classes) {
		const ScriptClass *last = &cls;
		size_t steps = 0;
		while (last->base && steps++ <= classes.size()) {
			last = last->base;
		}
		if (last->base) {
			r_error = name + " extends itself";
			return false;
		}
		cls.engine = last->engine;
	}
	// The members in the order of the program, each class's behind its base's.
	for (const k::Storage &st : p.storages) {
		const std::string name = p_image.str(st.name);
		if (starts_with(name, MEMBER)) {
			const size_t dot = name.rfind('.');
			const auto found = classes.find(name.substr(MEMBER.size(), dot > MEMBER.size() ? dot - MEMBER.size() : 0));
			if (found != classes.end()) {
				found->second.members.push_back({ name.substr(dot + 1), st.content, 0, p_image.width(st.content) });
			}
		}
	}
	const auto size = [](const ScriptClass &p_class) {
		uint32_t slots = 0;
		for (const Member &m : p_class.members) {
			slots += m.width + 1;
		}
		return slots;
	};
	for (auto &[name, cls] : classes) {
		uint32_t at = 0;
		for (const ScriptClass *base = cls.base; base; base = base->base) {
			at += size(*base);
		}
		for (Member &m : cls.members) {
			m.offset = at;
			at += m.width + 1;
		}
		cls.slots = at;
	}
	return true;
}

} // namespace petrichor
