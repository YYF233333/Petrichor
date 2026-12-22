#include "compiler/base/diagnostic.h"

#include <algorithm>
#include <tuple>

namespace petrichor::compiler::base {

ErrorReported DiagnosticSink::error(Location p_location, std::string p_message, std::vector<Related> p_related, std::string p_code) {
	Diagnostic diagnostic;
	diagnostic.severity = Severity::Error;
	diagnostic.code = std::move(p_code);
	diagnostic.location = p_location;
	diagnostic.message = std::move(p_message);
	diagnostic.related = std::move(p_related);
	report(std::move(diagnostic));
	return ErrorReported();
}

void DiagnosticSink::warning(Location p_location, std::string p_name, std::string p_message) {
	Diagnostic diagnostic;
	diagnostic.severity = Severity::Warning;
	diagnostic.location = p_location;
	diagnostic.message = std::move(p_message);
	diagnostic.warning = std::move(p_name);
	report(std::move(diagnostic));
}

void DiagnosticSink::hint(Location p_location, std::string p_name, std::string p_message) {
	Diagnostic diagnostic;
	diagnostic.severity = Severity::Hint;
	diagnostic.location = p_location;
	diagnostic.message = std::move(p_message);
	diagnostic.warning = std::move(p_name);
	report(std::move(diagnostic));
}

std::optional<ErrorReported> DiagnosticSink::reported() const {
	if (error_count_ == 0) {
		return std::nullopt;
	}
	return ErrorReported();
}

void DiagnosticSink::report(Diagnostic p_diagnostic) {
	if (p_diagnostic.severity == Severity::Error) {
		error_count_++;
	}
	diagnostics_.push_back(std::move(p_diagnostic));
}

namespace {

// Path, offset and message decide the order. The other fields break the ties
// that are left, only so that no order of insertion shows through.
struct Order {
	const PathTable &paths;

	std::string_view path(const Location &p_location) const {
		return p_location.file.is_valid() ? paths.text(p_location.file) : std::string_view();
	}

	static auto rest(const Location &p_location) {
		return std::make_tuple(p_location.span.end, p_location.text.high, p_location.text.low);
	}

	static auto rest(const Diagnostic &p_diagnostic) {
		return std::tie(p_diagnostic.severity, p_diagnostic.warning, p_diagnostic.code);
	}

	bool operator()(const Diagnostic &p_a, const Diagnostic &p_b) const {
		const Location &a = p_a.location;
		const Location &b = p_b.location;
		if (path(a) != path(b)) {
			return path(a) < path(b);
		}
		if (std::tie(a.span.begin, p_a.message) != std::tie(b.span.begin, p_b.message)) {
			return std::tie(a.span.begin, p_a.message) < std::tie(b.span.begin, p_b.message);
		}
		if (rest(a) != rest(b)) {
			return rest(a) < rest(b);
		}
		if (rest(p_a) != rest(p_b)) {
			return rest(p_a) < rest(p_b);
		}
		for (size_t i = 0; i < p_a.related.size() && i < p_b.related.size(); i++) {
			const Related &x = p_a.related[i];
			const Related &y = p_b.related[i];
			if (path(x.location) != path(y.location)) {
				return path(x.location) < path(y.location);
			}
			const auto key = [](const Related &p_related) { return std::tuple_cat(std::make_tuple(p_related.location.span.begin), rest(p_related.location), std::tie(p_related.message)); };
			if (key(x) != key(y)) {
				return key(x) < key(y);
			}
		}
		return p_a.related.size() < p_b.related.size();
	}
};

} // namespace

void sort_for_output(const PathTable &p_paths, std::vector<Diagnostic> &r_diagnostics) {
	std::sort(r_diagnostics.begin(), r_diagnostics.end(), Order{ p_paths });
}

} // namespace petrichor::compiler::base
