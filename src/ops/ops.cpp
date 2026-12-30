#include "ops/ops.h"

#include "ops/bindings.h"
#include "ops/prims.gen.h"

#include <algorithm>
#include <iterator>
#include <type_traits>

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

std::string request_line(const RequestLine &p_line) {
	const auto list = [](const auto &p_items) {
		std::string text;
		for (size_t i = 0; i < p_items.size(); i++) {
			text += i ? ", " : "";
			if constexpr (std::is_same_v<std::decay_t<decltype(p_items[i])>, uint32_t>) {
				text += std::to_string(p_items[i]);
			} else {
				text += p_items[i];
			}
		}
		return text;
	};
	std::string line = "request " + p_line.name + "(" + list(p_line.args) + ")";
	line += p_line.takes.empty() ? "" : " take [" + list(p_line.takes) + "]";
	line += p_line.borrows.empty() ? "" : " borrow [" + list(p_line.borrows) + "]";
	line += p_line.yields ? " yields" : "";
	line += p_line.releases ? " releases" : "";
	line += p_line.fails.empty() ? "" : " fails " + p_line.fails;
	for (const std::string &pre : p_line.pres) {
		line += " " + pre;
	}
	line += " {";
	for (const RequestLine::Reply &reply : p_line.replies) {
		line += " " + reply.tag + "(" + list(reply.payload) + ")" + (reply.kind.empty() ? "" : " " + reply.kind);
	}
	return line + " }";
}

std::string sigma_template(const SigmaRow &p_row) {
	if (p_row.table != SigmaRow::Table::REQUEST) {
		return p_row.line;
	}
	const Request &request = REQUESTS[p_row.row];
	RequestLine line;
	line.name = std::string(p_row.base) + (*p_row.argument ? ".$@" : "");
	line.args.assign(p_row.args, p_row.args + request.arg_count);
	line.takes.assign(request.takes, request.takes + request.take_count);
	line.borrows.assign(request.borrows, request.borrows + request.borrow_count);
	line.yields = request.yields;
	line.releases = request.releases;
	line.fails = p_row.fails;
	line.pres.assign(p_row.pres, p_row.pres + request.pre_count);
	const char *const *payload = p_row.payloads;
	for (uint32_t i = 0; i < request.reply_count; i++) {
		const Reply &reply = request.replies[i];
		static const char *const KINDS[] = { "", "fault", "stop" };
		line.replies.push_back({ reply.tag, { payload, payload + reply.payload_count }, KINDS[uint32_t(reply.kind)] });
		payload += reply.payload_count;
	}
	return request_line(line);
}

std::string sigma_line(const SigmaRow &p_row, std::string_view p_argument, const std::vector<std::string> &p_types) {
	return sigma_fill(p_row, sigma_template(p_row), p_argument, p_types);
}

std::optional<IntRange> param_int_range(std::string_view p_class, std::string_view p_method, uint32_t p_index) {
	struct Parameter {
		const char *key;
		IntRange width;
	};
	static constexpr Parameter params[] = {
#include "ops/int_params.gen.inc"
	};
	const std::string key = std::string(p_class) + "." + std::string(p_method) + ":" + std::to_string(p_index);
	const Parameter *found = std::lower_bound(std::begin(params), std::end(params), key, [](const Parameter &row, const std::string &name) { return row.key < name; });
	return found == std::end(params) || key != found->key ? std::nullopt : std::optional<IntRange>(found->width);
}

const char *error_getter(std::string_view p_class_dot_method) {
	struct Report {
		std::string_view method;
		const char *getter;
	};
	static constexpr Report reports[] = {
#include "ops/error_getters.gen.inc"
	};
	const Report *row = find(reports, std::size(reports), [&](const Report &r) { return r.method == p_class_dot_method; });
	return row ? row->getter : nullptr;
}

Forward forwards_name(std::string_view p_method) {
	static constexpr struct {
		std::string_view name;
		Forward how;
	} methods[] = {
#include "ops/forwards.gen.inc"
	};
	const auto *row = find(methods, std::size(methods), [&](const auto &m) { return m.name == p_method; });
	return row ? row->how : Forward::NONE;
}

std::string engine_sigma_line(std::string_view p_class_dot_method, const std::vector<EngineType> &p_operands, const std::optional<EngineType> &p_result, EngineReply p_reply, bool p_held_alone) {
	RequestLine line;
	const bool tried = p_reply == EngineReply::TRIED;
	line.name = std::string(tried ? "engine.try" : ENGINE_CALL.name) + "." + std::string(p_class_dot_method);
	for (size_t i = 0; i < p_operands.size(); i++) {
		line.args.push_back(p_operands[i].text + (p_operands[i].null ? "?" : ""));
		if (p_operands[i].held || (p_operands[i].object && ENGINE_CALL.borrow_objects && !p_held_alone)) {
			line.borrows.push_back(uint32_t(i));
		}
		if (const auto &range = p_operands[i].range) {
			line.pres.push_back("pre fitsInt(#" + std::to_string(i) + ", " + std::to_string(range->first) + ", " + std::to_string(range->second) + ") else NarrowInt");
		}
		if (!pet_engine_needs_alive(p_operands[i].object, p_operands[i].null)) {
			continue;
		}
		const std::string_view pre = ENGINE_CALL.object_pre_text;
		std::string text;
		for (size_t at = 0; at < pre.size(); at++) {
			const bool position = pre.compare(at, 2, "$#") == 0;
			text += position ? std::to_string(i) : std::string(1, pre[at]);
			at += position ? 1 : 0;
		}
		line.pres.push_back(text);
	}
	line.yields = ENGINE_CALL.yields;
	RequestLine::Reply ok = { "ok", {}, "" };
	const bool null_fault = pet_engine_null_fault(tried, p_result && p_result->object, p_reply == EngineReply::ORDINARY);
	if (p_result) {
		ok.payload.push_back(tried ? "Result[" + p_result->text + ", int]" : p_result->text + (p_result->object && !null_fault ? "?" : ""));
	}
	line.replies.push_back(ok);
	const auto method = p_class_dot_method.substr(p_class_dot_method.rfind('.') + 1);
	if (tried || null_fault || forwards_name(method) != Forward::NONE) {
		line.replies.push_back({ null_fault ? "null" : "failed", { "Fault" }, "fault" });
	}
	return request_line(line);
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
	return engine_method_name(p_name);
}

std::optional<SigmaName> engine_method_name(std::string_view p_name) {
	const std::string_view engine = ENGINE_CALL.name;
	if (p_name.size() > engine.size() + 1 && p_name.substr(0, engine.size()) == engine && p_name[engine.size()] == '.') {
		return SigmaName{ nullptr, p_name.substr(engine.size() + 1) };
	}
	constexpr std::string_view tried = "engine.try.";
	if (p_name.substr(0, tried.size()) == tried) {
		const std::string_view method = p_name.substr(tried.size());
		if (const char *getter = error_getter(method)) {
			return SigmaName{ nullptr, method, getter };
		}
	}
	return std::nullopt;
}

} // namespace petrichor::ops
