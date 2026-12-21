#include "ops/ops.h"

#include <algorithm>

namespace petrichor::ops {

namespace {

template <typename T, typename F>
const T *find(const T *p_rows, size_t p_count, F p_match) {
	const T *end = p_rows + p_count;
	const T *found = std::find_if(p_rows, end, p_match);
	return found == end ? nullptr : found;
}

} // namespace

const Fault *find_fault(std::string_view p_name) {
	return find(FAULTS, FAULTS_COUNT, [&](const Fault &f) { return p_name == f.name; });
}

const Prim *find_prim(std::string_view p_name) {
	return find(PRIMS, PRIMS_COUNT, [&](const Prim &p) { return p_name == p.name; });
}

const Operator *find_operator(std::string_view p_symbol, std::initializer_list<std::string_view> p_operands) {
	return find(OPERATORS, OPERATORS_COUNT, [&](const Operator &o) {
		return p_symbol == o.symbol && std::equal(p_operands.begin(), p_operands.end(), o.operands, o.operands + o.operand_count);
	});
}

const Storage *find_storage(std::string_view p_name) {
	return find(STORAGES, STORAGES_COUNT, [&](const Storage &s) { return p_name == s.name; });
}

const Holding *find_holding(std::string_view p_type) {
	return find(HOLDINGS, HOLDINGS_COUNT, [&](const Holding &h) { return p_type == h.type; });
}

const Request *find_request(std::string_view p_name) {
	return find(REQUESTS, REQUESTS_COUNT, [&](const Request &r) { return p_name == r.name; });
}

const Call *find_call(std::string_view p_key) {
	return find(CALLS, CALLS_COUNT, [&](const Call &c) { return p_key == c.key; });
}

const Whole *find_whole(std::string_view p_name) {
	return find(WHOLES, WHOLES_COUNT, [&](const Whole &w) { return p_name == w.name; });
}

const Method *find_method(std::string_view p_owner, std::string_view p_name) {
	return find(METHODS, METHODS_COUNT, [&](const Method &m) { return p_owner == m.owner && p_name == m.name; });
}

const TypeForm *find_type_form(std::string_view p_text) {
	return find(TYPE_FORMS, TYPE_FORMS_COUNT, [&](const TypeForm &t) { return p_text == t.text; });
}

const SigmaRow &sigma_row(SigmaRow::Table p_table, uint32_t p_row) {
	return *find(SIGMA_ROWS, SIGMA_ROWS_COUNT, [&](const SigmaRow &r) { return r.table == p_table && r.row == p_row; });
}

std::string sigma_name(const SigmaRow &p_row, std::string_view p_argument) {
	return *p_row.argument ? std::string(p_row.base) + "." + std::string(p_argument) : std::string(p_row.base);
}

std::string sigma_fill(const SigmaRow &p_row, std::string_view p_template, std::string_view p_argument, const std::vector<std::string> &p_types) {
	const std::string_view variables = p_row.variables;
	std::string text;
	for (size_t i = 0; i < p_template.size(); i++) {
		if (p_template[i] != '$' || i + 1 == p_template.size()) {
			text += p_template[i];
			continue;
		}
		const char next = p_template[++i];
		const size_t variable = variables.find(next);
		if (next == '@') {
			text += p_argument;
		} else if (variable != std::string_view::npos && variable < p_types.size()) {
			text += p_types[variable];
		} else {
			text += '$';
			text += next;
		}
	}
	return text;
}

std::string sigma_line(const SigmaRow &p_row, std::string_view p_argument, const std::vector<std::string> &p_types) {
	return sigma_fill(p_row, p_row.line, p_argument, p_types);
}

std::string engine_sigma_line(std::string_view p_class_dot_method, const std::vector<EngineType> &p_operands, const std::optional<EngineType> &p_result, bool p_non_null) {
	std::string line = "request " + std::string(ENGINE_CALL.name) + "." + std::string(p_class_dot_method) + "(";
	std::string borrows, pres;
	for (size_t i = 0; i < p_operands.size(); i++) {
		line += (i ? ", " : "") + p_operands[i].text;
		if (!p_operands[i].object) {
			continue;
		}
		if (ENGINE_CALL.borrow_objects) {
			borrows += (borrows.empty() ? "" : ", ") + std::to_string(i);
		}
		const std::string_view pre = ENGINE_CALL.object_pre_text;
		for (size_t at = 0; at < pre.size(); at++) {
			const bool position = pre.compare(at, 2, "$#") == 0;
			pres += position ? std::to_string(i) : std::string(1, pre[at]);
			at += position ? 1 : 0;
		}
	}
	line += ")";
	line += borrows.empty() ? "" : " borrow [" + borrows + "]";
	line += ENGINE_CALL.yields ? " yields" : "";
	line += pres + " { ok(";
	if (p_result) {
		const bool null_fault = p_result->object && p_non_null && ENGINE_CALL.null_fault >= 0;
		line += p_result->text + (p_result->object && !null_fault ? "?" : "") + ")";
		line += null_fault ? " null(Fault) fault" : "";
	} else {
		line += ")";
	}
	return line + " }";
}

std::optional<SigmaName> find_sigma_name(std::string_view p_name) {
	for (size_t i = 0; i < SIGMA_ROWS_COUNT; i++) {
		const SigmaRow &row = SIGMA_ROWS[i];
		const std::string_view base = row.base;
		if (row.table == SigmaRow::Table::CALL) {
			continue;
		}
		if (!*row.argument && p_name == base) {
			return SigmaName{ &row, {} };
		}
		if (*row.argument && p_name.size() > base.size() + 1 && p_name.substr(0, base.size()) == base && p_name[base.size()] == '.') {
			return SigmaName{ &row, p_name.substr(base.size() + 1) };
		}
	}
	const std::string_view engine = ENGINE_CALL.name;
	if (p_name.size() > engine.size() + 1 && p_name.substr(0, engine.size()) == engine && p_name[engine.size()] == '.') {
		return SigmaName{ nullptr, p_name.substr(engine.size() + 1) };
	}
	return std::nullopt;
}

} // namespace petrichor::ops
