#include "compiler/front/reports.h"

#include "compiler/front/input.h"

#include <algorithm>
#include <map>
#include <set>
#include <string>
#include <string_view>
#include <tuple>
#include <utility>

namespace petrichor::compiler::front {

using base::Diagnostic;
using base::Severity;
using base::Span;
using syntax::NO_NODE;
using syntax::NO_TOKEN;
using syntax::NodeIndex;
using syntax::NodeKind;
using syntax::SyntaxTree;
using syntax::TokenArray;
using syntax::TokenIndex;
using syntax::TokenKind;

namespace slot = syntax::slot;

namespace {

// The node from which the ids of a piece count.
NodeIndex root_of(const outline::Script &p_script, const wire::Piece &p_piece) {
	const auto *body = p_piece.if_is<wire::Piece::Body>();
	const uint32_t path = body ? body->b.owner.path : p_piece.if_is<wire::Piece::Decl>()->d.path;
	const uint32_t place = p_script.outline->find(path);
	if (place == outline::NONE) {
		return NO_NODE;
	}
	if (!body) {
		return p_script.outline->decls[place].node;
	}
	for (const Code &code : bodies_of(p_script, place)) {
		if (code.role == body->b.role) {
			return code.root;
		}
	}
	return NO_NODE;
}

NodeIndex child_of_kind(const SyntaxTree &p_tree, NodeIndex p_node, NodeKind p_kind) {
	for (const NodeIndex child : p_tree.children(p_node)) {
		if (p_tree.kind(child) == p_kind) {
			return child;
		}
	}
	return NO_NODE;
}

Span between(const TokenArray &p_tokens, TokenIndex p_first, TokenIndex p_last) {
	return { p_tokens.offset(p_first), p_tokens.end(p_last) };
}

TokenIndex next_syntax_token(const TokenArray &p_tokens, TokenIndex p_token) {
	do {
		p_token++;
	} while (syntax::is_trivia(p_tokens.kind(p_token)));
	return p_token;
}

// A node without the line breaks at its ends, which a block has.
std::optional<Span> span_of(const SyntaxTree &p_tree, const TokenArray &p_tokens, NodeIndex p_node) {
	if (p_tree.kind(p_node) == NodeKind::File) {
		// An error of a class without a name stands at what makes it a class, not at all
		// that is in it.
		for (const NodeKind clause : { NodeKind::ExtendsClause, NodeKind::ImplementsClause }) {
			const NodeIndex found = child_of_kind(p_tree, p_node, clause);
			if (found != NO_NODE) {
				return p_tree.span(p_tokens, found);
			}
		}
	}
	const auto blank = [&](TokenIndex p_token) { return syntax::is_trivia(p_tokens.kind(p_token)) || p_tokens.kind(p_token) == TokenKind::Newline; };
	TokenIndex first = p_tree.begin_token(p_node);
	TokenIndex end = p_tree.end_token(p_node);
	while (first < end && blank(first)) {
		first++;
	}
	while (first < end && blank(end - 1)) {
		end--;
	}
	if (first == end) {
		return p_tree.span(p_tokens, p_node);
	}
	return p_tree.kind(p_node) == NodeKind::File ? p_tokens.span(first) : between(p_tokens, first, end - 1);
}

// The name that a node writes (Syntax.Raw.name?).
std::optional<Span> name_of(const SyntaxTree &p_tree, const TokenArray &p_tokens, NodeIndex p_node) {
	TokenIndex token = NO_TOKEN;
	switch (p_tree.kind(p_node)) {
		case NodeKind::File: {
			const NodeIndex clause = child_of_kind(p_tree, p_node, NodeKind::ClassNameClause);
			token = clause == NO_NODE ? NO_TOKEN : name_token(p_tree, p_tokens, clause);
			break;
		}
		case NodeKind::Name:
		case NodeKind::TypeSegment:
			token = p_tree.begin_token(p_node);
			break;
		default:
			token = name_token(p_tree, p_tokens, p_node);
			break;
	}
	return token == NO_TOKEN ? std::nullopt : std::optional<Span>(p_tokens.span(token));
}

// An operator that a node writes (Syntax.Raw.operators), counted from 0.
std::optional<Span> operator_of(const SyntaxTree &p_tree, const TokenArray &p_tokens, NodeIndex p_node, uint32_t p_index) {
	const NodeKind kind = p_tree.kind(p_node);
	if (kind == NodeKind::BinaryChain) {
		uint32_t operands = 0;
		for (const NodeIndex child : p_tree.children(p_node)) {
			operands += p_tree.kind(child) != NodeKind::Error;
		}
		if (p_index + 1 >= operands) {
			return std::nullopt;
		}
		const TokenIndex first = binary_operator_token(p_tree, p_tokens, p_node, p_index + 1);
		const bool two = binary_operator(p_tree, p_tokens, p_node, p_index + 1) == syntax::BinaryOp::NotIn;
		return between(p_tokens, first, two ? next_syntax_token(p_tokens, first) : first);
	}
	if (p_index != 0) {
		return std::nullopt;
	}
	switch (kind) {
		case NodeKind::AssignStmt:
			return p_tokens.span(assign_operator_token(p_tree, p_tokens, p_node));
		case NodeKind::Unary:
			return p_tokens.span(lead_token(p_tree, p_tokens, p_node));
		case NodeKind::TypeTest: {
			const TokenIndex first = lead_token(p_tree, p_tokens, p_node);
			const bool two = p_tree.attrs(p_node) & syntax::attr::NEGATED;
			return between(p_tokens, first, two ? next_syntax_token(p_tokens, first) : first);
		}
		default:
			return std::nullopt;
	}
}

} // namespace

Places::Places(const base::ProjectTables &p_tables, const outline::DeclFacts &p_decls, const scene::SceneFacts *p_scenes) :
		tables_(&p_tables), decls_(&p_decls), scenes_(p_scenes) {}

std::optional<base::Location> Places::range(const wire::Stand &p_stand) const {
	if (const auto *saved = p_stand.if_is<wire::Stand::Saved>()) {
		return scenes_ ? scenes_->place(saved->file, saved->spot) : std::nullopt;
	}
	const auto *code = p_stand.if_is<wire::Stand::Code>();
	if (!code) {
		return std::nullopt;
	}
	const wire::Piece &piece = code->at_.piece;
	const auto *body = piece.if_is<wire::Piece::Body>();
	const outline::Script *script = decls_->script(body ? body->b.owner.file : piece.if_is<wire::Piece::Decl>()->d.file);
	const NodeIndex root = script ? root_of(*script, piece) : NO_NODE;
	if (root == NO_NODE) {
		return std::nullopt;
	}
	const SyntaxTree &tree = script->tree->tree;
	const TokenArray &tokens = script->tree->tokens;
	const uint32_t id = std::visit([](const auto &p_spot) { return p_spot.id; }, code->at_.spot.v);
	if (id >= tree.subtree_size(root)) {
		return std::nullopt;
	}
	const NodeIndex node = root + id;
	std::optional<Span> span;
	if (const auto *spot = code->at_.spot.if_is<wire::Spot::Operator>()) {
		span = operator_of(tree, tokens, node, spot->i);
	} else if (code->at_.spot.if_is<wire::Spot::Name>()) {
		span = name_of(tree, tokens, node);
	} else {
		span = span_of(tree, tokens, node);
	}
	if (!span) {
		return std::nullopt;
	}
	return base::Location{ script->tree->file, script->tree->text().fingerprint(), *span };
}

namespace {

bool holds(const Span &p_around, const Span &p_span) {
	return p_around.contains(p_span.begin);
}

bool meet(const Span &p_a, const Span &p_b) {
	return p_a.begin < std::max(p_b.end, p_b.begin + 1) && p_b.begin < std::max(p_a.end, p_a.begin + 1);
}

/* Directives */

const std::string UNUSED = "unused_ignore";

// One name in a directive, and what it covers.
struct Ignored {
	std::string code;
	Span at;
	Span reach;
	bool used = false;
};

// How far a `@warning_ignore` above a declaration or statement reaches: to the bodies of
// others in it (docs/spec 02 §2.5).
uint32_t end_of_reach(const SyntaxTree &p_tree, const TokenArray &p_tokens, NodeIndex p_node) {
	const auto until = [&](NodeIndex p_owner, uint8_t p_slot) {
		const NodeIndex inner = p_tree.slot(p_owner, p_slot);
		return inner == NO_NODE ? p_tree.span(p_tokens, p_node).end : p_tree.span(p_tokens, inner).begin;
	};
	switch (p_tree.kind(p_node)) {
		case NodeKind::ClassDecl:
			return until(p_node, slot::Class::Body);
		case NodeKind::StructDecl:
			return until(p_node, slot::Struct::Body);
		case NodeKind::InterfaceDecl:
			return until(p_node, slot::Interface::Body);
		case NodeKind::FuncDecl:
			return until(p_node, slot::Func::Body);
		case NodeKind::VarDecl:
			return until(p_node, slot::Var::Accessors);
		case NodeKind::WhileStmt:
			return until(p_node, slot::Branch::Body);
		case NodeKind::ForStmt:
			return until(p_node, slot::For::Body);
		case NodeKind::MatchStmt:
			return until(p_node, slot::Match::Branches);
		case NodeKind::IfStmt: {
			const NodeIndex first = child_of_kind(p_tree, p_node, NodeKind::IfBranch);
			return first == NO_NODE ? p_tree.span(p_tokens, p_node).end : until(first, slot::Branch::Body);
		}
		default:
			return p_tree.span(p_tokens, p_node).end;
	}
}

class Directives {
public:
	explicit Directives(const outline::Script &p_script) :
			file_(*p_script.tree), tree_(file_.tree), tokens_(file_.tokens) {
		std::vector<NodeIndex> parents;
		std::map<std::string, size_t> open; // The start of each region that has no end yet.
		for (NodeIndex node = 0; node < tree_.size(); node++) {
			if (tree_.kind(node) != NodeKind::Annotation) {
				continue;
			}
			const TokenIndex name_at = name_token(tree_, tokens_, node);
			const std::string_view name = name_at == NO_TOKEN ? std::string_view() : tokens_.text(name_at);
			const Span span = tree_.span(tokens_, node);
			if (name == "warning_ignore") {
				if (parents.empty()) {
					parents = parents_of(tree_);
				}
				const std::optional<Span> reach = reach_of(node, parents);
				for (auto &[code, at] : names_in(node)) {
					if (reach) {
						ignored_.push_back({ std::move(code), at, *reach });
					}
				}
			} else if (name == "warning_ignore_start") {
				for (auto &[code, at] : names_in(node)) {
					const auto [region, added] = open.emplace(code, ignored_.size());
					if (added) {
						ignored_.push_back({ std::move(code), at, { span.end, file_.text().size() } });
					} else {
						error(at, "\"" + code + "\" is ignored here already.", { { place(ignored_[region->second].at), "It is ignored from here on." } });
					}
				}
			} else if (name == "warning_ignore_restore") {
				for (const auto &[code, at] : names_in(node)) {
					const auto region = open.find(code);
					if (region == open.end()) {
						error(at, "\"" + code + "\" is not ignored here, so there is nothing to restore.", {});
					} else {
						ignored_[region->second].reach.end = span.begin;
						open.erase(region);
					}
				}
			}
		}
	}

	// Whether a warning or a hint is left out. Then every name that covers it is of use.
	bool cover(const Diagnostic &p_report) {
		bool covered = false;
		for (Ignored &name : ignored_) {
			if (name.code == p_report.warning && holds(name.reach, p_report.location.span)) {
				name.used = covered = true;
			}
		}
		return covered;
	}

	// The names that leave nothing out, where no error can be the reason. A hint about the
	// name `unused_ignore` itself would be left out by that name.
	std::vector<Diagnostic> unused(const std::vector<Diagnostic> &p_reports) const {
		std::vector<Diagnostic> hints;
		for (const Ignored &name : ignored_) {
			const bool wrong = std::any_of(p_reports.begin(), p_reports.end(), [&](const Diagnostic &p_report) {
				return p_report.severity == Severity::Error && p_report.location.file == file_.file && meet(name.reach, p_report.location.span);
			});
			if (!name.used && !wrong && name.code != UNUSED) {
				Diagnostic hint;
				hint.severity = Severity::Hint;
				hint.location = place(name.at);
				hint.message = "Nothing here is reported as \"" + name.code + "\", so there is nothing to ignore.";
				hint.warning = UNUSED;
				hints.push_back(std::move(hint));
			}
		}
		return hints;
	}

	std::vector<Diagnostic> &errors() { return errors_; }

private:
	base::Location place(Span p_span) const { return { file_.file, file_.text().fingerprint(), p_span }; }

	void error(Span p_at, std::string p_message, std::vector<base::Related> p_related) {
		Diagnostic error;
		error.location = place(p_at);
		error.message = std::move(p_message);
		error.code = "annotation";
		error.related = std::move(p_related);
		errors_.push_back(std::move(error));
	}

	// The names of warnings, each with its place. What is no text is an error of the
	// annotation, which Lean reports.
	std::vector<std::pair<std::string, Span>> names_in(NodeIndex p_annotation) const {
		std::vector<std::pair<std::string, Span>> names;
		for (const NodeIndex argument : tree_.children(p_annotation)) {
			const TokenIndex token = tree_.begin_token(argument);
			if (tree_.kind(argument) == NodeKind::Literal && tokens_.kind(token) == TokenKind::String) {
				names.emplace_back(string_value(tokens_, token), tokens_.span(token));
			}
		}
		return names;
	}

	// A member has its annotations in a list of its own, a statement after them in the
	// same block. None if nothing follows, which the parser reports.
	std::optional<Span> reach_of(NodeIndex p_annotation, const std::vector<NodeIndex> &p_parents) const {
		const NodeIndex parent = p_parents[p_annotation];
		NodeIndex target = p_annotation;
		if (tree_.kind(parent) == NodeKind::List) {
			target = p_parents[parent];
		} else {
			do {
				target += tree_.subtree_size(target);
				if (!tree_.contains(parent, target)) {
					return std::nullopt;
				}
			} while (tree_.kind(target) == NodeKind::Annotation || tree_.kind(target) == NodeKind::CommentString);
		}
		const uint32_t begin = std::min(tree_.span(tokens_, p_annotation).begin, tree_.span(tokens_, target).begin);
		return Span{ begin, end_of_reach(tree_, tokens_, target) };
	}

	const syntax::ParsedFile &file_;
	const SyntaxTree &tree_;
	const TokenArray &tokens_;
	std::vector<Ignored> ignored_;
	std::vector<Diagnostic> errors_;
};

/* Reports */

Severity severity_of(wire::Severity p_severity) {
	switch (p_severity) {
		case wire::Severity::Error:
			return Severity::Error;
		case wire::Severity::Warning:
			return Severity::Warning;
		case wire::Severity::Hint:
			break;
	}
	return Severity::Hint;
}

std::string autoload_text(const wire::Stand::Autoload &p_autoload, const Places &p_places) {
	const base::NameTable &names = p_places.tables().names;
	return "The autoload \"" + std::string(names.text(names.at(p_autoload.name))) + "\"";
}

Diagnostic diagnostic_of(const wire::Shown &p_shown, const base::Location &p_location, const Places &p_places) {
	Diagnostic report;
	report.severity = severity_of(p_shown.severity);
	report.location = p_location;
	report.message = p_shown.text;
	(report.severity == Severity::Error ? report.code : report.warning) = p_shown.code;
	for (const wire::Stand &also : p_shown.also) {
		if (const auto place = p_places.range(also)) {
			report.related.push_back({ *place, p_shown.note });
		} else if (const auto *autoload = also.if_is<wire::Stand::Autoload>()) {
			report.related.push_back({ {}, autoload_text(*autoload, p_places) + " in project.godot." });
		}
	}
	return report;
}

// The reports, each code once at a place: the first that comes.
class Collection {
public:
	Collection(const outline::Script &p_script, const Places &p_places, const outline::DeclFacts &p_decls) :
			script_(p_script), places_(p_places), decls_(p_decls) {}

	void add(Diagnostic p_report) {
		const Span span = p_report.location.span;
		std::string code = p_report.severity == Severity::Error ? p_report.code : p_report.warning;
		if (code == "internal") {
			code += p_report.message; // Two defects of the compiler are not one mistake.
		}
		if (seen_.emplace(p_report.location.file.index(), span.begin, span.end, code).second) {
			reports.push_back(std::move(p_report));
		}
	}

	// With `p_here` only those that stand in this file.
	void add(const std::vector<wire::Shown> &p_reports, bool p_here = false) {
		for (const wire::Shown &shown : p_reports) {
			std::optional<base::Location> location = places_.range(shown.at_);
			if (!location && shown.severity == wire::Severity::Error && (!p_here || file_of(shown.at_) == script_.tree->file.index())) {
				location = instead(shown.at_);
			}
			if (!location || (p_here && location->file != script_.tree->file)) {
				continue;
			}
			add(diagnostic_of(shown, *location, places_));
		}
	}

	std::vector<Diagnostic> reports;

private:
	static std::optional<wire::DeclId> owner_of(const wire::Stand &p_stand) {
		const auto *code = p_stand.if_is<wire::Stand::Code>();
		if (!code) {
			return std::nullopt;
		}
		const auto *body = code->at_.piece.if_is<wire::Piece::Body>();
		return body ? body->b.owner : code->at_.piece.if_is<wire::Piece::Decl>()->d;
	}

	static std::optional<uint32_t> file_of(const wire::Stand &p_stand) {
		const std::optional<wire::DeclId> owner = owner_of(p_stand);
		return owner ? std::optional<uint32_t>(owner->file) : std::nullopt;
	}

	// An error whose node is not there stands at its declaration, or at the start of the
	// file, so that no mistake in the numbers can hide it.
	base::Location instead(const wire::Stand &p_stand) const {
		if (const std::optional<wire::DeclId> owner = owner_of(p_stand)) {
			for (const wire::Spot &spot : { wire::Spot{ wire::Spot::Name{ 0 } }, wire::Spot{ wire::Spot::Node{ 0 } } }) {
				if (const auto found = places_.range({ wire::Stand::Code{ { { wire::Piece::Decl{ *owner } }, spot } } })) {
					return *found;
				}
			}
			if (const outline::Script *script = decls_.script(owner->file)) {
				return { script->tree->file, script->tree->text().fingerprint(), {} };
			}
		}
		return { script_.tree->file, script_.tree->text().fingerprint(), {} };
	}

	const outline::Script &script_;
	const Places &places_;
	const outline::DeclFacts &decls_;
	std::set<std::tuple<uint32_t, uint32_t, uint32_t, std::string>> seen_;
};

} // namespace

std::vector<Diagnostic> reports_of(uint32_t p_file, const Store &p_store, const Places &p_places, const outline::DeclFacts &p_decls) {
	const outline::Script *script = p_decls.script(p_file);
	if (!script) {
		return {};
	}
	Collection all(*script, p_places, p_decls);
	for (const Diagnostic &report : script->tree->diagnostics) {
		all.add(report);
	}
	const Result *file = p_store.file(p_file);
	if (file && file->checked != p_store.state()) {
		file = nullptr;
	}
	wire::FileSaid said;
	if (file && wire::decode(file->said, said)) {
		for (const auto &[decl, of_decl] : said.decls) {
			all.add(of_decl.reports);
		}
		for (const auto &[body, of_body] : said.bodies) {
			all.add(of_body.reports);
		}
		all.add(said.reports);
	}
	std::set<const Cycle *> cycles;
	for (const Result *result : p_store.items_of(p_file)) {
		const Result *speaks = result;
		if (result->cycle) {
			if (!cycles.insert(result->cycle.get()).second) {
				continue;
			}
			speaks = p_store.item(wire::encode(result->cycle->front()));
		}
		wire::ItemSaid of_item;
		if (speaks && wire::decode(speaks->said, of_item)) {
			// What is said of a cycle is said of all its files.
			all.add(of_item.reports, result->cycle != nullptr);
		}
	}

	Directives directives(*script);
	std::vector<Diagnostic> reports;
	const auto show = [&](Diagnostic &r_report) {
		if (r_report.severity == Severity::Error || r_report.location.file != script->tree->file || !directives.cover(r_report)) {
			reports.push_back(std::move(r_report));
		}
	};
	for (Diagnostic &report : all.reports) {
		show(report);
	}
	// What has to be ignored is known once all of the file has been checked: after its call,
	// and if that had nothing to leave out.
	if (file && std::none_of(reports.begin(), reports.end(), [](const Diagnostic &p_report) { return p_report.code == "internal"; })) {
		for (Diagnostic &hint : directives.unused(reports)) {
			show(hint);
		}
	}
	for (Diagnostic &error : directives.errors()) {
		show(error);
	}
	base::sort_for_output(p_places.tables().paths, reports);
	return reports;
}

std::vector<Diagnostic> reports_of_saved(std::optional<uint32_t> p_file, const Store &p_store, const Places &p_places) {
	const Result *result = p_store.saved(p_file);
	wire::SavedSaid said;
	if (!result || result->checked != p_store.state() || !wire::decode(result->said, said)) {
		return {};
	}
	std::vector<Diagnostic> reports;
	for (const wire::Shown &shown : said.reports) {
		if (const auto *autoload = shown.at_.if_is<wire::Stand::Autoload>()) {
			Diagnostic report = diagnostic_of(shown, {}, p_places);
			report.message = autoload_text(*autoload, p_places) + " in project.godot: " + report.message;
			reports.push_back(std::move(report));
			continue;
		}
		std::optional<base::Location> location = p_places.range(shown.at_);
		if (!location && p_file) {
			// No mistake about a place, and no file without a text, hides an error.
			location = base::Location{ p_places.tables().paths.at(*p_file), {}, {} };
		}
		if (location) {
			reports.push_back(diagnostic_of(shown, *location, p_places));
		}
	}
	if (p_file) {
		base::sort_for_output(p_places.tables().paths, reports);
	}
	return reports;
}

} // namespace petrichor::compiler::front
