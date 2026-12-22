#include "compiler/base/decl_id.h"

#include "compiler/words.gen.h"

#include <algorithm>
#include <vector>

namespace petrichor::compiler::base {

const char *decl_kind_name(DeclKind p_kind) {
	switch (p_kind) {
		case DeclKind::FileClass:
			return "FileClass";
		case DeclKind::InnerClass:
			return "InnerClass";
		case DeclKind::Var:
			return "Var";
		case DeclKind::Const:
			return "Const";
		case DeclKind::Func:
			return "Func";
		case DeclKind::Signal:
			return "Signal";
		case DeclKind::Enum:
			return "Enum";
		case DeclKind::EnumValue:
			return "EnumValue";
		case DeclKind::Struct:
			return "Struct";
		case DeclKind::Interface:
			return "Interface";
		case DeclKind::Field:
			return "Field";
	}
	return "";
}

size_t DeclPathTable::StepHash::operator()(const DeclStep &p_step) const {
	uint64_t hash = p_step.parent.index();
	hash = hash * 0x9E3779B97F4A7C15ull + p_step.name.index();
	hash = hash * 0x9E3779B97F4A7C15ull + uint64_t(p_step.kind);
	hash = hash * 0x9E3779B97F4A7C15ull + p_step.ordinal;
	return size_t(hash ^ (hash >> 32));
}

DeclPathTable::DeclPathTable() {
	root_ = intern(DeclStep());
}

DeclPathId DeclPathTable::intern(const DeclStep &p_step) {
	std::lock_guard<std::mutex> lock(mutex_);
	const auto found = ids_.find(p_step);
	if (found != ids_.end()) {
		return DeclPathId(found->second);
	}
	const uint32_t index = steps_.append(p_step);
	ids_.emplace(p_step, index);
	return DeclPathId(index);
}

const DeclStep &DeclPathTable::step(DeclPathId p_path) const {
	return steps_[p_path.index()];
}

uint32_t DeclPathTable::depth(DeclPathId p_path) const {
	uint32_t depth = 0;
	for (DeclPathId at = p_path; step(at).parent.is_valid(); at = step(at).parent) {
		depth++;
	}
	return depth;
}

size_t DeclPathTable::heap_bytes() const {
	std::lock_guard<std::mutex> lock(mutex_);
	// The map's buckets and nodes, as the standard libraries lay them out
	// (a node links one or two pointers): an estimate.
	return steps_.heap_bytes() + ids_.bucket_count() * sizeof(void *) + ids_.size() * (sizeof(std::pair<const DeclStep, uint32_t>) + 2 * sizeof(void *));
}

ProjectTables::ProjectTables() {
	for (const std::string_view word : LANGUAGE_WORDS) {
		names.intern(word);
	}
	paths.intern("");
	const auto declare = [&](DeclPathId p_parent, const char *p_name, DeclKind p_kind) {
		return decl_paths.intern({ p_parent, names.intern(p_name), p_kind, 0 });
	};
	const DeclPathId error = declare(decl_paths.root(), "ConversionError", DeclKind::Struct);
	declare(error, "message", DeclKind::Field);
	const DeclPathId reason = declare(decl_paths.root(), "CancelReason", DeclKind::Enum);
	for (const char *name : { "REQUESTED", "OWNER_FREED", "AWAITED_FREED" }) {
		declare(reason, name, DeclKind::EnumValue);
	}
}

std::string decl_text(const ProjectTables &p_tables, DeclId p_id) {
	std::vector<DeclPathId> steps;
	for (DeclPathId at = p_id.path; p_tables.decl_paths.step(at).parent.is_valid(); at = p_tables.decl_paths.step(at).parent) {
		steps.push_back(at);
	}
	std::string text(p_tables.paths.text(p_id.file));
	for (auto at = steps.rbegin(); at != steps.rend(); ++at) {
		const DeclStep &step = p_tables.decl_paths.step(*at);
		text += "/";
		if (step.name.is_valid()) {
			text += p_tables.names.text(step.name);
		}
		text += "#";
		text += decl_kind_name(step.kind);
		text += "@" + std::to_string(step.ordinal);
	}
	return text;
}

} // namespace petrichor::compiler::base
