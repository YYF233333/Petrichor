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

} // namespace petrichor::ops
