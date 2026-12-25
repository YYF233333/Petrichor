#include "compiler/front/build.h"

#include "compiler/names/name_facts.h"

#include <string_view>
#include <utility>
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

bool read_notice(wire::Reader &r_from, Notice &r_notice) {
	return wire::read(r_from, r_notice.hint) && read_text(r_from, r_notice.code) && read_text(r_from, r_notice.text);
}

template <typename T, typename Read>
bool read_list(wire::Reader &r_from, std::vector<T> &r_items, Read p_read) {
	uint32_t count;
	if (!r_from.count(count)) {
		return false;
	}
	for (; count > 0; count--) {
		if (!p_read(r_from, r_items.emplace_back())) {
			return false;
		}
	}
	return true;
}

bool read_script(wire::Reader &r_from, Compiled &r_script) {
	uint32_t status;
	if (!read_text(r_from, r_script.path) || !r_from.tag(status, 3) || !r_from.sized(r_script.artifact) || !r_from.sized(r_script.lines)) {
		return false;
	}
	r_script.status = Compiled::Status(status);
	return read_list(r_from, r_script.errors, read_text) && read_list(r_from, r_script.notices, read_notice);
}

// The type of the answer is that of the question.
template <typename Question>
bool put(wire::Bytes &r_bytes, const typename Question::Answer &p_answer) {
	wire::write(r_bytes, p_answer);
	return true;
}

bool of_engine(const wire::ClassRef &p_class) {
	return p_class.if_is<wire::ClassRef::Engine>() != nullptr;
}

// The call in progress.
struct Call {
	const BuildFacts &facts;
	const StopFlag &stop;
	wire::Bytes &result;
	wire::Bytes answer; // It has to stay until the next question.
	std::string error;

	// Then the result counts for nothing, and every answer is empty.
	bool over() const { return stop != Stop::No || !error.empty(); }

	static void ask(void *p_context, const uint8_t *p_question, size_t p_size, PetrichorBytes *r_answer) noexcept {
		Call &call = *static_cast<Call *>(p_context);
		*r_answer = {};
		if (call.over()) {
			return;
		}
		wire::Reader from(p_question, p_size);
		wire::Question question;
		if (!wire::read(from, question) || !from.done()) {
			call.error = "Unreadable question of a build at byte " + std::to_string(from.at);
			return;
		}
		call.answer.clear();
		if (!call.facts.answer(question, call.answer)) {
			const wire::Fact *fact = std::get_if<wire::Fact>(&question);
			call.error = "A build asks for " + (fact ? "the fact " + std::to_string(fact->v.index()) : std::string("an item")) + ", which it has to work out itself";
			return;
		}
		*r_answer = { call.answer.data(), call.answer.size() };
	}

	static void receive(void *p_context, const PetrichorBytes *p_answer, const PetrichorBytes *) noexcept {
		Call &call = *static_cast<Call *>(p_context);
		if (!call.over() && p_answer->size) {
			call.result.assign(p_answer->data, p_answer->data + p_answer->size);
		}
	}
};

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

BuildFacts::BuildFacts(base::ProjectTables &p_tables, const snapshot::Snapshot &p_snapshot, std::shared_ptr<const engine::HostFacts> p_host) :
		tables_(p_tables), host_(std::move(p_host)) {
	for (const names::OutsideName &name : names::outside_names(p_snapshot)) {
		const wire::Unsupplied what = name.autoload ? wire::Unsupplied::Autoload : wire::Unsupplied::Script;
		outside_[name.name].push_back(wire::Global{ wire::Global::Unsupplied{ what } });
	}
}

// The project's before the engine's. Lean puts those of its scripts in front.
std::vector<wire::Global> BuildFacts::global(wire::NameId p_name) const {
	const auto found = outside_.find(p_name);
	std::vector<wire::Global> meanings = found == outside_.end() ? std::vector<wire::Global>() : found->second;
	if (const std::optional<wire::Global> engine = host_->global(p_name)) {
		meanings.push_back(*engine);
	}
	return meanings;
}

bool BuildFacts::answer(const wire::Question &p_question, wire::Bytes &r_bytes) const {
	const wire::Fact *fact = std::get_if<wire::Fact>(&p_question);
	if (!fact) {
		return false;
	}
	using F = wire::Fact;
	switch (fact->kind()) {
		case F::Kind::Text: {
			const base::NameId name = tables_.names.at(fact->if_is<F::Text>()->n);
			return put<F::Text>(r_bytes, name.is_valid() ? std::string(tables_.names.text(name)) : std::string());
		}
		case F::Kind::Name:
			return put<F::Name>(r_bytes, tables_.names.intern(fact->if_is<F::Name>()->s).index());
		case F::Kind::Global:
			return put<F::Global>(r_bytes, global(fact->if_is<F::Global>()->n));
		case F::Kind::HostClass: {
			const wire::ClassRef &cls = fact->if_is<F::HostClass>()->c;
			return of_engine(cls) && put<F::HostClass>(r_bytes, host_->host_class(cls));
		}
		// Only the members of a script can be missing, so the answers below are there.
		case F::Kind::HostNames: {
			const wire::ClassRef &cls = fact->if_is<F::HostNames>()->c;
			return of_engine(cls) && put<F::HostNames>(r_bytes, std::get<0>(host_->names(cls)));
		}
		case F::Kind::HostMember: {
			const F::HostMember &member = *fact->if_is<F::HostMember>();
			const wire::HostRef::Cls *cls = member.h.if_is<wire::HostRef::Cls>();
			return (!cls || of_engine(cls->c)) && put<F::HostMember>(r_bytes, std::get<0>(host_->member(member.h, member.n)));
		}
		case F::Kind::HostEnum: {
			const F::HostEnum &host_enum = *fact->if_is<F::HostEnum>();
			return put<F::HostEnum>(r_bytes, host_->host_enum(host_enum.owner, host_enum.n));
		}
		case F::Kind::Builtin:
			return put<F::Builtin>(r_bytes, host_->builtin(fact->if_is<F::Builtin>()->b));
		case F::Kind::Operators: {
			const F::Operators &op = *fact->if_is<F::Operators>();
			return put<F::Operators>(r_bytes, host_->operators(op.unary, op.op, op.left));
		}
		case F::Kind::Path:
		case F::Kind::Counts:
		case F::Kind::Decl:
		case F::Kind::Members:
		case F::Kind::Named:
		case F::Kind::Resource:
		case F::Kind::Nodes:
		case F::Kind::Sharers:
		case F::Kind::Saved:
		case F::Kind::Autoloads:
		case F::Kind::Headless:
			return false;
	}
	return false;
}

Ended run_build(PetrichorFront p_front, const BuildFacts &p_facts, const wire::Bytes &p_input, const StopFlag &p_stop, wire::Bytes &r_answer) {
	Call call{ p_facts, p_stop, r_answer, {}, {} };
	const PetrichorFrontStatus status = p_front(PETRICHOR_FRONT_BUILD, p_input.data(), p_input.size(), Call::ask, &call, Call::receive, &call);
	switch (p_stop.load()) {
		case Stop::GiveWay:
			return GaveWay{};
		case Stop::Drop:
			return Dropped{};
		case Stop::No:
			break;
	}
	if (!call.error.empty()) {
		return Failed{ std::move(call.error) };
	}
	if (status != PETRICHOR_FRONT_DONE) {
		return Failed{ "The build returned status " + std::to_string(status) };
	}
	return Done{};
}

} // namespace petrichor::compiler::front
