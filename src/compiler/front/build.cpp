#include "compiler/front/build.h"

#include <algorithm>
#include <string_view>
#include <variant>

namespace petrichor::compiler::front {

namespace {

void put_bytes(wire::Bytes &r_bytes, std::string_view p_text) {
	wire::write_word(r_bytes, uint32_t(p_text.size()));
	r_bytes.insert(r_bytes.end(), p_text.begin(), p_text.end());
}

bool read_text(wire::Reader &r_from, std::string &r_text) {
	wire::Bytes bytes;
	if (!r_from.sized(bytes)) {
		return false;
	}
	r_text.assign(bytes.begin(), bytes.end());
	return true;
}

bool read_script(wire::Reader &r_from, Compiled &r_script) {
	uint32_t status;
	uint32_t errors;
	if (!read_text(r_from, r_script.path) || !r_from.tag(status, 3) || !r_from.sized(r_script.artifact) || !r_from.sized(r_script.lines) || !r_from.count(errors)) {
		return false;
	}
	r_script.status = Compiled::Status(status);
	for (; errors > 0; errors--) {
		if (!read_text(r_from, r_script.errors.emplace_back())) {
			return false;
		}
	}
	return true;
}

bool is_script(const wire::ClassRef &p_class) {
	return p_class.if_is<wire::ClassRef::Script>() != nullptr;
}

} // namespace

wire::Bytes build_input(bool p_debug, const std::vector<Source> &p_sources) {
	wire::Bytes bytes;
	wire::write(bytes, p_debug);
	wire::write_word(bytes, uint32_t(p_sources.size()));
	for (const Source &source : p_sources) {
		put_bytes(bytes, source.path);
		put_bytes(bytes, source.bytes);
	}
	return bytes;
}

std::string read_build(const wire::Bytes &p_answer, const std::vector<Source> &p_sources, std::vector<Compiled> &r_scripts) {
	wire::Reader from(p_answer);
	uint32_t count;
	if (!from.count(count) || count != p_sources.size()) {
		return "the build does not answer for each script";
	}
	std::vector<Compiled> scripts(count);
	for (uint32_t i = 0; i < count; i++) {
		Compiled &script = scripts[i];
		if (!read_script(from, script)) {
			return "unreadable build answer at byte " + std::to_string(from.at);
		}
		if (script.path != p_sources[i].path) {
			return "the build answers for " + script.path + " in the place of " + p_sources[i].path;
		}
		const bool done = script.status == Compiled::Status::Done;
		if (done ? script.artifact.empty() || !script.errors.empty() : !script.artifact.empty() || !script.lines.empty() || script.errors.empty()) {
			return "the build gives " + script.path + (done ? " no program, or errors beside it" : " no reason, or a program beside its errors");
		}
	}
	if (!from.done()) {
		return "extra bytes after the build answer";
	}
	r_scripts = std::move(scripts);
	return "";
}

std::optional<std::string> refused_in_build(const wire::Question &p_question) {
	const wire::Fact *fact = std::get_if<wire::Fact>(&p_question);
	if (!fact) {
		return "a result of the editor's checks";
	}
	using F = wire::Fact;
	const auto of_engine = [](const wire::ClassRef &p_class) { return is_script(p_class) ? std::optional<std::string>("the members of a script of another language") : std::nullopt; };
	switch (fact->kind()) {
		case F::Kind::Text:
		case F::Kind::Name:
		case F::Kind::Global:
		case F::Kind::HostEnum:
		case F::Kind::Builtin:
		case F::Kind::Operators:
			return std::nullopt;
		case F::Kind::HostClass:
			return of_engine(fact->if_is<F::HostClass>()->c);
		case F::Kind::HostNames:
			return of_engine(fact->if_is<F::HostNames>()->c);
		case F::Kind::HostMember: {
			const wire::HostRef::Cls *cls = fact->if_is<F::HostMember>()->h.if_is<wire::HostRef::Cls>();
			return cls ? of_engine(cls->c) : std::nullopt;
		}
		case F::Kind::Path:
		case F::Kind::Counts:
		case F::Kind::Decl:
		case F::Kind::Members:
		case F::Kind::Named:
		case F::Kind::Headless:
			return "a declaration as the editor reads it";
		case F::Kind::Resource:
			return "a resource of the project";
		case F::Kind::Nodes:
			return "the nodes of the project's scenes";
		case F::Kind::Sharers:
			return "the scenes that share a node";
		case F::Kind::Saved:
			return "what a scene or resource saves";
		case F::Kind::Autoloads:
			return "the project's autoloads";
	}
	return "an unknown fact";
}

std::optional<std::string> settle_for_build(const wire::Fact &p_fact, wire::Bytes &r_answer) {
	if (p_fact.kind() != wire::Fact::Kind::Global) {
		return std::nullopt;
	}
	std::vector<wire::Global> meanings;
	if (!wire::decode(r_answer, meanings)) {
		return "a readable meaning of a name";
	}
	using G = wire::Global;
	for (const G &meaning : meanings) {
		if (meaning.if_is<G::Autoload>()) {
			return "the project's autoloads";
		}
		if (const G::Host *host = meaning.if_is<G::Host>(); host && is_script(host->c)) {
			return "a class of another language";
		}
	}
	meanings.erase(std::remove_if(meanings.begin(), meanings.end(), [](const G &p_meaning) { return p_meaning.if_is<G::Decl>() != nullptr; }), meanings.end());
	r_answer = wire::encode(meanings);
	return std::nullopt;
}

} // namespace petrichor::compiler::front
