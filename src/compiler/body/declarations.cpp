#include "compiler/body/declarations.h"

#include <algorithm>

namespace petrichor::compiler::body {

namespace {

std::string class_text(const base::ProjectTables &p_tables, const types::ClassRef &p_class) {
	if (p_class.origin == types::ClassRef::Origin::Engine) {
		return "engine:" + std::string(p_tables.names.text(p_class.engine));
	}
	return "script:" + base::decl_text(p_tables, p_class.script);
}

std::string name_text(const base::ProjectTables &p_tables, base::NameId p_name) {
	return p_name.is_valid() ? std::string(p_tables.names.text(p_name)) : std::string();
}

// The fingerprints of answers, made of what the answers name by their text.
class Answer {
public:
	Answer(const types::TypeTable &p_types, const base::ProjectTables &p_tables) :
			types_(p_types), tables_(p_tables) {}

	Answer &flag(bool p_value) {
		builder_.add_u8(p_value ? 1 : 0);
		return *this;
	}
	Answer &number(uint32_t p_value) {
		builder_.add_u32(p_value);
		return *this;
	}
	Answer &text(std::string_view p_text) {
		builder_.add_string(p_text);
		return *this;
	}
	Answer &name(base::NameId p_name) { return text(name_text(tables_, p_name)); }
	Answer &cls(const types::ClassRef &p_class) { return text(class_text(tables_, p_class)); }
	Answer &type(const std::optional<types::TypeId> &p_type) {
		flag(p_type.has_value());
		if (p_type) {
			builder_.add(types_.fingerprint(*p_type));
		}
		return *this;
	}
	base::Fingerprint finish() const { return builder_.finish(); }

private:
	const types::TypeTable &types_;
	const base::ProjectTables &tables_;
	base::FingerprintBuilder builder_;
};

} // namespace

void RecordingDeclarations::record(Dependency::Kind p_kind, const types::ClassRef &p_class, base::NameId p_name, std::string p_question, const base::Fingerprint &p_answer) {
	Dependency read;
	read.kind = p_kind;
	read.cls = p_class;
	read.name = p_name;
	read.answer = p_answer;
	reads_.push_back({ std::move(p_question), read });
}

Read<ClassFacts> RecordingDeclarations::class_facts(const types::ClassRef &p_class) {
	Read<ClassFacts> answer = inner_->class_facts(p_class);
	if (const ClassFacts *facts = std::get_if<ClassFacts>(&answer)) {
		Answer a(*types_, *tables_);
		a.cls(facts->cls).flag(facts->base.has_value());
		if (facts->base) {
			a.cls(*facts->base);
		}
		a.name(facts->native_base).flag(facts->holds).flag(facts->is_abstract).flag(facts->refused.has_value());
		if (facts->refused) {
			a.type(*facts->refused);
		}
		record(Dependency::Kind::ClassFacts, p_class, {}, "class " + class_text(*tables_, p_class), a.finish());
	}
	return answer;
}

Read<std::optional<Member>> RecordingDeclarations::member(const types::ClassRef &p_class, base::NameId p_name) {
	Read<std::optional<Member>> answer = inner_->member(p_class, p_name);
	if (const std::optional<Member> *found = std::get_if<std::optional<Member>>(&answer)) {
		Answer a(*types_, *tables_);
		a.flag(found->has_value());
		if (*found) {
			const Member &m = **found;
			a.number(uint32_t(m.kind)).cls(m.owner).text(m.decl.file.is_valid() ? base::decl_text(*tables_, m.decl) : "").type(m.type);
			a.number(uint32_t(m.signature.params.size()));
			for (const Param &param : m.signature.params) {
				a.name(param.name).type(param.type).flag(param.optional);
			}
			a.flag(m.signature.rest).type(m.signature.result).flag(m.signature.is_async).flag(m.signature.is_static);
			a.flag(m.is_static).flag(m.backing_slot).flag(m.is_virtual).number(m.hash).flag(m.non_null).text(m.call_gap);
		}
		record(Dependency::Kind::Member, p_class, p_name, "member " + class_text(*tables_, p_class) + " " + name_text(*tables_, p_name), a.finish());
	}
	return answer;
}

Read<std::optional<Global>> RecordingDeclarations::global(base::NameId p_name) {
	Read<std::optional<Global>> answer = inner_->global(p_name);
	if (const std::optional<Global> *found = std::get_if<std::optional<Global>>(&answer)) {
		Answer a(*types_, *tables_);
		a.flag(found->has_value());
		if (*found) {
			a.number(uint32_t((*found)->kind)).name((*found)->name);
			if ((*found)->kind == Global::Kind::Class) {
				a.cls((*found)->cls);
			}
		}
		record(Dependency::Kind::Global, {}, p_name, "global " + name_text(*tables_, p_name), a.finish());
	}
	return answer;
}

bool first_step_type(const types::TypeTable &p_types, types::TypeId p_type) {
	types::TypeId type = p_type;
	while (p_types.kind(type) == types::TypeKind::Task) {
		type = p_types.child(type, 0);
		if (p_types.kind(type) == types::TypeKind::Void) {
			return true;
		}
	}
	switch (p_types.kind(type)) {
		case types::TypeKind::Builtin:
			return p_types.builtin_of(type) == types::BuiltinType::Int || p_types.builtin_of(type) == types::BuiltinType::Bool;
		case types::TypeKind::Class:
		case types::TypeKind::Error:
			return true;
		default:
			return false;
	}
}

namespace {

std::string type_question(const types::TypeTable &p_types, types::TypeId p_type) {
	const base::Fingerprint &f = p_types.fingerprint(p_type);
	return std::to_string(f.high) + ":" + std::to_string(f.low);
}

} // namespace

Read<bool> RecordingDeclarations::keeps_value(types::TypeId p_from, types::TypeId p_to) {
	Read<bool> answer = inner_->keeps_value(p_from, p_to);
	if (const bool *kept = std::get_if<bool>(&answer)) {
		record(Dependency::Kind::Relation, {}, {}, "keeps " + type_question(*types_, p_from) + " " + type_question(*types_, p_to), Answer(*types_, *tables_).flag(*kept).finish());
	}
	return answer;
}

Read<std::optional<types::TypeId>> RecordingDeclarations::converts(types::TypeId p_from, types::TypeId p_to) {
	Read<std::optional<types::TypeId>> answer = inner_->converts(p_from, p_to);
	if (const auto *to = std::get_if<std::optional<types::TypeId>>(&answer)) {
		record(Dependency::Kind::Relation, {}, {}, "converts " + type_question(*types_, p_from) + " " + type_question(*types_, p_to), Answer(*types_, *tables_).type(*to).finish());
	}
	return answer;
}

Read<WrittenType> RecordingDeclarations::written_type(base::FileId p_file, syntax::NodeIndex p_type) {
	Read<WrittenType> answer = inner_->written_type(p_file, p_type);
	if (const WrittenType *written = std::get_if<WrittenType>(&answer)) {
		// The node is the body's: the body's fingerprint covers what is
		// written; the answer covers what it names.
		record(Dependency::Kind::WrittenType, {}, {}, "type " + std::string(tables_->paths.text(p_file)) + " " + std::to_string(p_type), Answer(*types_, *tables_).type(written->type).text(written->error).finish());
	}
	return answer;
}

BodyDeps RecordingDeclarations::take() {
	std::stable_sort(reads_.begin(), reads_.end(), [](const Asked &p_a, const Asked &p_b) { return p_a.question < p_b.question; });
	reads_.erase(std::unique(reads_.begin(), reads_.end(), [](const Asked &p_a, const Asked &p_b) { return p_a.question == p_b.question; }), reads_.end());
	BodyDeps deps;
	base::FingerprintBuilder builder;
	for (const Asked &asked : reads_) {
		builder.add_string(asked.question);
		builder.add(asked.read.answer);
		deps.reads.push_back(asked.read);
	}
	deps.fingerprint = builder.finish();
	reads_.clear();
	return deps;
}

} // namespace petrichor::compiler::body
