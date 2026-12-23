#include "compiler/front/project_facts.h"

#include <algorithm>
#include <type_traits>

namespace petrichor::compiler::front {

namespace {

// Writes the answer, or gives what it waits for.
template <typename Question, typename T>
std::optional<Missing> put(wire::Bytes &r_bytes, const T &p_answer) {
	static_assert(std::is_same_v<typename Question::Answer, T>, "this is no answer to the question");
	wire::write(r_bytes, p_answer);
	return std::nullopt;
}

template <typename Question, typename T>
std::optional<Missing> put(wire::Bytes &r_bytes, const Answer<T> &p_answer) {
	if (const Missing *missing = std::get_if<Missing>(&p_answer)) {
		return *missing;
	}
	return put<Question>(r_bytes, std::get<0>(p_answer));
}

} // namespace

ProjectFacts::ProjectFacts(Parts p_parts, uint64_t p_revision) :
		parts_(std::move(p_parts)), revision_(p_revision) {}

std::optional<Missing> ProjectFacts::answer(const wire::Fact &p_fact, const Items &p_items, wire::Bytes &r_bytes) const {
	const outline::DeclFacts &decls = *parts_.decls;
	const names::NameFacts &names = *parts_.names;
	const engine::HostFacts &host = *parts_.host;
	const scene::SceneFacts &scenes = *parts_.scenes;
	const base::ProjectTables &tables = *parts_.tables;
	using F = wire::Fact;
	switch (p_fact.kind()) {
		case F::Kind::Text: {
			const base::NameId name = tables.names.at(p_fact.if_is<F::Text>()->n);
			return put<F::Text>(r_bytes, name.is_valid() ? std::string(tables.names.text(name)) : std::string());
		}
		case F::Kind::Name:
			return put<F::Name>(r_bytes, parts_.tables->names.intern(p_fact.if_is<F::Name>()->s).index());
		case F::Kind::Path: {
			const base::FileId file = tables.paths.at(p_fact.if_is<F::Path>()->file);
			return put<F::Path>(r_bytes, file.is_valid() ? std::string(tables.paths.text(file)) : std::string());
		}
		case F::Kind::Counts:
			return put<F::Counts>(r_bytes, decls.counts());
		case F::Kind::Decl:
			return put<F::Decl>(r_bytes, decls.decl(p_fact.if_is<F::Decl>()->d));
		case F::Kind::Members:
			return put<F::Members>(r_bytes, decls.members(p_fact.if_is<F::Members>()->d));
		case F::Kind::Named: {
			const F::Named &named = *p_fact.if_is<F::Named>();
			return put<F::Named>(r_bytes, decls.named(named.d, named.n));
		}
		case F::Kind::Global:
			return put<F::Global>(r_bytes, names.global(p_fact.if_is<F::Global>()->n));
		case F::Kind::HostClass:
			return put<F::HostClass>(r_bytes, host.host_class(p_fact.if_is<F::HostClass>()->c));
		case F::Kind::HostNames:
			return put<F::HostNames>(r_bytes, host.names(p_fact.if_is<F::HostNames>()->c));
		case F::Kind::HostMember: {
			const F::HostMember &member = *p_fact.if_is<F::HostMember>();
			return put<F::HostMember>(r_bytes, host.member(member.h, member.n));
		}
		case F::Kind::HostEnum: {
			const F::HostEnum &host_enum = *p_fact.if_is<F::HostEnum>();
			return put<F::HostEnum>(r_bytes, host.host_enum(host_enum.owner, host_enum.n));
		}
		case F::Kind::Builtin:
			return put<F::Builtin>(r_bytes, host.builtin(p_fact.if_is<F::Builtin>()->b));
		case F::Kind::Operators: {
			const F::Operators &op = *p_fact.if_is<F::Operators>();
			return put<F::Operators>(r_bytes, host.operators(op.unary, op.op, op.left));
		}
		case F::Kind::Resource: {
			const F::Resource &resource = *p_fact.if_is<F::Resource>();
			return put<F::Resource>(r_bytes, names.resource(resource.within, resource.path));
		}
		case F::Kind::Nodes: {
			const F::Nodes &nodes = *p_fact.if_is<F::Nodes>();
			return put<F::Nodes>(r_bytes, scenes.nodes(nodes.c, nodes.path, p_items));
		}
		case F::Kind::Sharers: {
			const F::Sharers &sharers = *p_fact.if_is<F::Sharers>();
			return put<F::Sharers>(r_bytes, scenes.sharers(sharers.c, sharers.leaf, p_items));
		}
		case F::Kind::Saved:
			return put<F::Saved>(r_bytes, scenes.saved(p_fact.if_is<F::Saved>()->file));
		case F::Kind::Autoloads:
			return put<F::Autoloads>(r_bytes, names.autoloads());
		case F::Kind::Headless:
			return put<F::Headless>(r_bytes, decls.headless());
	}
	return std::nullopt;
}

uint64_t ProjectFacts::since(const wire::Fact &p_fact) const {
	const outline::DeclFacts &decls = *parts_.decls;
	const names::NameFacts &names = *parts_.names;
	const engine::HostFacts &host = *parts_.host;
	const auto of_host = [&](const wire::HostRef &p_host) {
		const wire::HostRef::Cls *cls = p_host.if_is<wire::HostRef::Cls>();
		return cls ? host.since_members(cls->c) : host.since_engine();
	};
	using F = wire::Fact;
	switch (p_fact.kind()) {
		case F::Kind::Text:
		case F::Kind::Name:
		case F::Kind::Path:
			return 1;
		case F::Kind::Counts:
			return decls.since_counts();
		case F::Kind::Decl:
			return decls.since(p_fact.if_is<F::Decl>()->d.file);
		case F::Kind::Members:
			return decls.since(p_fact.if_is<F::Members>()->d.file);
		case F::Kind::Named:
			return decls.since(p_fact.if_is<F::Named>()->d.file);
		case F::Kind::Global:
			return names.since_global(p_fact.if_is<F::Global>()->n);
		case F::Kind::HostClass:
			return host.since(p_fact.if_is<F::HostClass>()->c);
		case F::Kind::HostNames:
			return host.since_members(p_fact.if_is<F::HostNames>()->c);
		case F::Kind::HostMember:
			return of_host(p_fact.if_is<F::HostMember>()->h);
		case F::Kind::HostEnum:
		case F::Kind::Builtin:
		case F::Kind::Operators:
			return host.since_engine();
		case F::Kind::Resource: {
			const F::Resource &resource = *p_fact.if_is<F::Resource>();
			return names.since_resource(resource.within, resource.path);
		}
		case F::Kind::Nodes:
		case F::Kind::Sharers:
			return revision_;
		case F::Kind::Saved:
			return parts_.scenes->since_saved(p_fact.if_is<F::Saved>()->file);
		case F::Kind::Autoloads:
			return names.since_autoloads();
		case F::Kind::Headless:
			return decls.since_headless();
	}
	return revision_;
}

} // namespace petrichor::compiler::front
