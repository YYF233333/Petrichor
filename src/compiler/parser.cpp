#include "compiler/parser.h"

#include <algorithm>

namespace petrichor::compiler {

namespace {

constexpr uint32_t NO_OFFSET = UINT32_MAX;

bool is_layout(TokenKind p_kind) {
	return p_kind == TokenKind::Newline || p_kind == TokenKind::Indent || p_kind == TokenKind::Dedent;
}

// The annotations of each kind, with whether each takes arguments. Of the
// file's class (spec §2.1, §2.3, §4.8, §7.3).
using AnnotationNames = std::vector<std::pair<std::string, bool>>;
const AnnotationNames CLASS_ANNOTATIONS = { { "abstract", false }, { "icon", true }, { "owner", true }, { "parent", true }, { "static_unload", false }, { "tool", false } };
// Of a member besides the @export family, which the checker knows.
const AnnotationNames MEMBER_ANNOTATIONS = { { "abstract", false }, { "late", false }, { "onready", false }, { "rpc", true } };
// Standing alone among the members, as in GDScript.
const AnnotationNames GROUP_ANNOTATIONS = { { "export_category", true }, { "export_group", true }, { "export_subgroup", true } };
// Before a statement or a member, and the regions they open and close.
const AnnotationNames WARNING_ANNOTATIONS = { { "warning_ignore", true }, { "warning_ignore_restore", true }, { "warning_ignore_start", true } };

bool is_named(const AnnotationNames &p_names, const std::string &p_name) {
	return std::any_of(p_names.begin(), p_names.end(), [&](const auto &p_entry) { return p_entry.first == p_name; });
}

// Recovery works by line. An error sets `failed` and skips
// the rest of its line; what the line parsed is kept, a missing expression or
// type becomes an error node, and the next line break clears `failed`. Inside
// brackets the line ends at the next line break, where the lexer takes the
// brackets as closed: the parser asks for it in `reset` and is run again.
class Parser {
	const SourceFile &file;
	const std::vector<Token> &tokens;
	std::vector<Diagnostic> &errors;
	bool unclosed; // Brackets are open at the end of the file.
	const std::vector<uint32_t> &resets; // Those of earlier runs.
	size_t at = 0;
	// The last token consumed that can end a node: not a line break, an
	// indent, a dedent or a semicolon.
	uint32_t last = 0;
	bool failed = false;
	bool line_failed = false; // Whether the line the last line break ended had failed.
	std::vector<Annotation> warning_ignores; // For the class, wherever they are.
	// Lambdas whose statements are on one line, which the end of the
	// expression around them ends.
	int inline_lambdas = 0;
	// The last statement ended in a semicolon, and another follows on its line.
	bool semicolon = false;
	// Right after the block of a lambda, which ends the expression and the
	// statement it is in, as in GDScript, so the next line begins a statement
	// (modules/gdscript/gdscript_parser.cpp:2027-2045, 2820; 6b1d992);
	// cleared when that statement ends.
	uint32_t block_end = NO_OFFSET;
	int block_end_stops = 0;
	bool after_block() const { return at == block_end; }
	// In the operand of `await`, outside brackets: `await f()?` is
	// `(await f())?` (spec §8.2), so `?` ends the operand.
	bool awaiting = false;
	// The level of the statement, expression, type, pattern or inner class
	// being parsed, counting those around it and brackets (spec §2.7). Every
	// pass over the tree recurses as deep, its destructor too, so nothing
	// nested past bytecode::MAX_NESTING is built.
	int depth = 0;
	// The deepest level of what was parsed since the innermost Chain began,
	// as it lies now.
	int deepest = 0;
	// The level of the structure where nesting past the limit was reported,
	// or 0. Until the structure around that one ends, as the block or the
	// elif chain it is in, more nesting past the limit follows from the same
	// error.
	int reported_at = 0;

	// A structure `p_levels` deeper while it lives. Past the limit it is
	// reported and its line skipped; the caller builds none of it.
	class Nested {
		Parser &parser;
		const int levels;

	public:
		const uint32_t first;
		const bool too_deep;

		explicit Nested(Parser &r_parser, int p_levels = 1) :
				parser(r_parser), levels(p_levels), first(uint32_t(r_parser.at)), too_deep((r_parser.depth += p_levels) > bytecode::MAX_NESTING) {
			parser.deepest = std::max(parser.deepest, parser.depth);
			if (too_deep) {
				parser.nested_too_deep(parser.peek());
			}
		}
		~Nested() {
			parser.depth -= levels;
			if (parser.depth <= std::max(parser.reported_at - 2, 0)) {
				parser.reported_at = 0;
			}
		}
		Nested(const Nested &) = delete;
		Nested &operator=(const Nested &) = delete;
	};

	// Measures `deepest` over a node and the nodes that take it as their
	// first operand, as `a + b` takes `a`: each puts all of it a level deeper
	// (wrap()). With `p_own` false, the measure of the caller, which parsed
	// that operand, goes on.
	class Chain {
		Parser &parser;
		const int outer;
		const bool own;

	public:
		explicit Chain(Parser &r_parser, bool p_own = true) :
				parser(r_parser), outer(r_parser.deepest), own(p_own) {
			if (own) {
				parser.deepest = parser.depth;
			}
		}
		~Chain() {
			if (own) {
				parser.deepest = std::max(outer, parser.deepest);
			}
		}
		Chain(const Chain &) = delete;
		Chain &operator=(const Chain &) = delete;
	};

	// What was parsed since the innermost Chain began becomes the first
	// operand of a node at `depth`; false past the limit, reported at `p_at`.
	bool wrap(const Token &p_at) {
		if (deepest + 1 > bytecode::MAX_NESTING) {
			nested_too_deep(p_at);
			return false;
		}
		deepest++;
		return true;
	}

	void nested_too_deep(const Token &p_at) {
		if (!failed && reported_at == 0) {
			report(p_at, "Code nested more than " + std::to_string(bytecode::MAX_NESTING) + " levels deep would overflow the compiler's stack; split it up, as into variables or functions.");
			reported_at = depth;
		}
		failed = true;
		skip_line();
	}

	// After a line skipped: its line break and the block it opens, unparsed.
	void skip_block() {
		match(TokenKind::Newline);
		if (!check(TokenKind::Indent)) {
			return;
		}
		int open = 0;
		do {
			const TokenKind kind = advance().kind;
			open += kind == TokenKind::Indent ? 1 : (kind == TokenKind::Dedent ? -1 : 0);
		} while (open > 0 && !check(TokenKind::EndOfFile));
	}

	const Token &peek(size_t p_offset = 0) const {
		const size_t index = at + p_offset;
		return index < tokens.size() ? tokens[index] : tokens.back();
	}
	bool check(TokenKind p_kind) const { return peek().kind == p_kind; }
	const Token &advance() {
		const Token &token = peek();
		if (at < tokens.size() - 1) {
			if (token.kind == TokenKind::Newline) {
				line_failed = failed;
			}
			if (is_layout(token.kind)) {
				failed = false;
			} else if (token.kind != TokenKind::Semicolon) {
				last = uint32_t(at);
			}
			at++;
		}
		return token;
	}
	uint32_t index(const Token &p_token) const { return uint32_t(&p_token - tokens.data()); }
	// From `p_first` to the last token consumed. A node that consumed none,
	// such as what an error left empty at a line break, ends where it begins,
	// and the enclosing nodes reach it.
	TokenRange span(uint32_t p_first) {
		last = std::max(last, p_first);
		return { p_first, last };
	}
	bool match(TokenKind p_kind) {
		if (check(p_kind)) {
			advance();
			return true;
		}
		return false;
	}
	bool check_word(const char *p_word, size_t p_offset = 0) const { return is_word(peek(p_offset), p_word); }
	bool match_word(const char *p_word) {
		if (check_word(p_word)) {
			advance();
			return true;
		}
		return false;
	}

	void report(const Token &p_token, const std::string &p_message) {
		errors.push_back({ p_token.offset, p_token.end(), p_message });
	}
	// Reports an error, unless the line has one, and skips the rest of the line.
	void fail(const Token &p_token, const std::string &p_message) {
		if (!failed) {
			report(p_token, p_message);
		}
		failed = true;
		skip_line();
	}
	// Returns the token, or after an error the end of the line.
	const Token &expect(TokenKind p_kind, const char *p_what) {
		if (check(p_kind)) {
			return advance();
		}
		fail(peek(), std::string("Expected ") + p_what + ", found " + token_name(peek().kind) + ".");
		return peek();
	}
	// The name of a declaration that its bare name reaches, which a bare None
	// cannot, since it is always the empty Option (spec §2.2).
	const Token &declared_name(const char *p_what) {
		const Token &name = expect(TokenKind::Identifier, p_what);
		if (is_word(name, "None")) {
			report(name, std::string("None cannot be ") + p_what + ": a bare None is always the empty Option.");
		}
		return name;
	}

	// After an element of a list: takes the comma. When another element
	// follows without one, the missing comma is reported where it goes.
	bool comma() {
		if (match(TokenKind::Comma)) {
			return true;
		}
		if (!failed && begins_expression(peek().kind)) {
			const uint32_t end = tokens[last].end();
			errors.push_back({ end, end, "Missing \",\"." });
			failed = true;
			skip_line();
		}
		return false;
	}

	static bool begins_expression(TokenKind p_kind) {
		switch (p_kind) {
			case TokenKind::Identifier:
			case TokenKind::Int:
			case TokenKind::Float:
			case TokenKind::String:
			case TokenKind::StringName:
			case TokenKind::NodePath:
			case TokenKind::True:
			case TokenKind::False:
			case TokenKind::Null:
			case TokenKind::Self:
			case TokenKind::Super:
			case TokenKind::Await:
			case TokenKind::Not:
			case TokenKind::Bang:
			case TokenKind::Minus:
			case TokenKind::Tilde:
			case TokenKind::Dollar:
			case TokenKind::Percent:
			case TokenKind::ParenOpen:
			case TokenKind::BracketOpen:
			case TokenKind::BraceOpen:
			case TokenKind::Func:
				return true;
			default:
				return false;
		}
	}

	void skip_line() {
		while (!check(TokenKind::EndOfFile) && !is_layout(peek().kind)) {
			// The line ended with the block of a lambda. The statement around it
			// ends there; stopping is bounded so that recovery always moves on.
			if (after_block() && block_end_stops < 8) {
				block_end_stops++;
				failed = false;
				return;
			}
			if (unclosed && joined(at)) {
				const uint32_t offset = line_break(tokens[at - 1].end(), tokens[at].offset);
				if (!std::binary_search(resets.begin(), resets.end(), offset)) {
					// Ends this run.
					reset = offset;
					at = tokens.size() - 1;
					return;
				}
			}
			advance();
		}
	}

	// Whether the token begins a line that the lexer joined to the one
	// before, because brackets were open.
	bool joined(size_t p_index) const {
		return p_index > 0 && !is_layout(tokens[p_index - 1].kind) && line_break(tokens[p_index - 1].end(), tokens[p_index].offset) != NO_OFFSET;
	}

	// The first line break between two offsets that no backslash continues.
	uint32_t line_break(uint32_t p_from, uint32_t p_to) const {
		for (uint32_t i = p_from; i < p_to; i++) {
			if (file.text[i] != '\n') {
				continue;
			}
			const uint32_t end = i > p_from && file.text[i - 1] == '\r' ? i - 1 : i;
			const auto continuation = std::lower_bound(file.trivia.begin(), file.trivia.end(), end, [](const Token &p_trivia, uint32_t p_end) {
				return p_trivia.end() < p_end;
			});
			if (continuation == file.trivia.end() || continuation->end() != end || continuation->kind != TokenKind::LineContinuation) {
				return i;
			}
		}
		return NO_OFFSET;
	}

	TypeRef type_ref() {
		TypeRef ref;
		const uint32_t first = uint32_t(at);
		const Nested level(*this);
		if (level.too_deep) {
			ref.range = span(first);
			ref.name_token = first;
			return ref;
		}
		if (check(TokenKind::ParenOpen)) {
			// `(func(Enemy) -> bool)?`, where ? would otherwise belong to the return type (spec §2.4).
			advance();
			ref = type_ref();
			expect(TokenKind::ParenClose, "\")\"");
			ref.optional += questions();
			ref.range = span(first);
			return ref;
		}
		if (check(TokenKind::Func) || (check_word("async") && peek(1).kind == TokenKind::Func)) {
			ref.is_function = true;
			ref.is_async = match_word("async");
			ref.name = "func";
			ref.name_token = uint32_t(at);
			advance();
			expect(TokenKind::ParenOpen, "\"(\"");
			while (!failed && !check(TokenKind::ParenClose)) {
				ref.args.push_back(type_ref());
				if (match(TokenKind::Equal)) {
					expect(TokenKind::Ellipsis, "\"...\", as a function type has no default values");
					ref.optional_params++;
				} else if (ref.optional_params > 0) {
					report(tokens[ref.args.back().range.first], "Only the last parameters of a function type may be left out; write this one as `T = ...` too.");
				}
				if (!comma()) {
					break;
				}
			}
			expect(TokenKind::ParenClose, "\")\"");
			if (match(TokenKind::Arrow)) {
				ref.result.push_back(type_ref());
			} else if (check(TokenKind::Question)) {
				fail(peek(), "A function type that may be None is written in parentheses, as (func(int))?.");
			}
			ref.range = span(first);
			return ref;
		}
		if (!check(TokenKind::Identifier)) {
			// An error type, which has no name.
			fail(peek(), std::string("Expected a type name, found ") + token_name(peek().kind) + ".");
			ref.range = span(first);
			ref.name_token = ref.range.first;
			return ref;
		}
		ref.name = advance().text;
		ref.name_token = first;
		// A type declared in a class, such as Combat.Damageable.
		while (check(TokenKind::Period) && peek(1).kind == TokenKind::Identifier) {
			advance();
			ref.name += "." + advance().text;
		}
		if (match(TokenKind::BracketOpen)) {
			do {
				ref.args.push_back(type_ref());
			} while (comma());
			expect(TokenKind::BracketClose, "\"]\"");
		}
		ref.optional = questions();
		ref.range = span(first);
		return ref;
	}

	// The ?s after a type: T? or the nested T?? (spec §3.4).
	uint32_t questions() {
		uint32_t count = 0;
		while (match(TokenKind::Question)) {
			count++;
		}
		return count;
	}

	/* Expressions */

	std::unique_ptr<Expr> make(ExprKind p_kind, const Token &p_at) {
		auto expr = std::make_unique<Expr>();
		expr->kind = p_kind;
		expr->range = { index(p_at), index(p_at) };
		return expr;
	}

	std::unique_ptr<Expr> error_expr(uint32_t p_first) {
		auto expr = std::make_unique<Expr>();
		expr->kind = ExprKind::Error;
		expr->range = span(p_first);
		return expr;
	}

	std::unique_ptr<Expr> binary(const Token &p_op, std::unique_ptr<Expr> p_left, std::unique_ptr<Expr> p_right) {
		auto expr = make(ExprKind::Binary, p_op);
		expr->op = p_op.kind;
		expr->op_token = index(p_op);
		expr->range = { p_left->range.first, p_right->range.last };
		expr->left = std::move(p_left);
		expr->right = std::move(p_right);
		return expr;
	}

	// `as` binds loosest, then `a if c else b`, as in GDScript
	// (gdscript_parser.h:1435-1436). The cast is then the left operand of
	// what follows, as `x as int == 1` is `(x as int) == 1`
	// (modules/gdscript/gdscript_parser.cpp:2793-2810; ed1daf0).
	std::unique_ptr<Expr> expression() {
		const Nested level(*this);
		if (level.too_deep) {
			return error_expr(level.first);
		}
		const Chain chain(*this);
		const bool was_awaiting = awaiting;
		awaiting = false;
		auto expr = conditional();
		while (!after_block() && check(TokenKind::As) && wrap(peek())) {
			auto cast = make(ExprKind::Cast, advance());
			cast->cast_type = type_ref();
			cast->range = span(expr->range.first);
			cast->left = std::move(expr);
			expr = conditional(std::move(cast));
		}
		awaiting = was_awaiting;
		return expr;
	}

	std::unique_ptr<Expr> conditional(std::unique_ptr<Expr> p_first = nullptr) {
		const Chain chain(*this, !p_first);
		auto expr = operators(OR, std::move(p_first));
		if (after_block() || !check(TokenKind::If) || !wrap(peek())) {
			return expr;
		}
		auto result = make(ExprKind::Conditional, advance());
		result->op_token = result->range.first;
		const uint32_t first = expr->range.first;
		result->left = std::move(expr);
		{
			const Nested part(*this);
			result->base = conditional();
		}
		expect(TokenKind::Else, "\"else\"");
		{
			const Nested part(*this);
			result->right = conditional();
		}
		result->range = span(first);
		return result;
	}

	// How tightly the operators bind, loosest first, as in GDScript
	// (modules/gdscript/gdscript_parser.h:1437-1450; ed1daf0). The bitwise
	// operators bind tighter than comparisons, `in` and `not in` looser.
	enum Level {
		NONE,
		OR,
		AND,
		NOT, // `not` and `!`, as a prefix.
		CONTENT, // `in` and `not in`.
		COMPARISON,
		BIT_OR,
		BIT_XOR,
		BIT_AND,
		SHIFT,
		ADDITIVE,
		MULTIPLICATIVE,
		SIGN, // `-`, `+` and `~`, as a prefix.
		POWER,
	};

	// Of the binary operator that comes next, or NONE.
	Level binary_level() const {
		if (after_block()) {
			return NONE;
		}
		switch (peek().kind) {
			case TokenKind::Or:
				return OR;
			case TokenKind::And:
				return AND;
			case TokenKind::In:
				return CONTENT;
			case TokenKind::Not:
				return peek(1).kind == TokenKind::In ? CONTENT : NONE;
			case TokenKind::EqualEqual:
			case TokenKind::BangEqual:
			case TokenKind::Less:
			case TokenKind::LessEqual:
			case TokenKind::Greater:
			case TokenKind::GreaterEqual:
				return COMPARISON;
			case TokenKind::Pipe:
				return BIT_OR;
			case TokenKind::Caret:
				return BIT_XOR;
			case TokenKind::Ampersand:
				return BIT_AND;
			case TokenKind::ShiftLeft:
			case TokenKind::ShiftRight:
				return SHIFT;
			case TokenKind::Plus:
			case TokenKind::Minus:
				return ADDITIVE;
			case TokenKind::Star:
			case TokenKind::Slash:
			case TokenKind::Percent:
				return MULTIPLICATIVE;
			case TokenKind::StarStar:
				return POWER;
			default:
				return NONE;
		}
	}

	std::unique_ptr<Expr> unary_op(const Token &p_op, TokenKind p_kind, std::unique_ptr<Expr> p_operand, uint32_t p_first) {
		auto expr = make(ExprKind::Unary, p_op);
		expr->op = p_kind;
		expr->op_token = index(p_op);
		expr->left = std::move(p_operand);
		expr->range = span(p_first);
		return expr;
	}

	// Operators that bind at least as tightly as `p_level`, each binary one
	// left-associative, `**` too. `x not in c` is `not (x in c)`
	// (modules/gdscript/gdscript_parser.cpp:2942, 2981-2993, 3001; ed1daf0).
	// With `p_first`, the operand already parsed is the left of what follows.
	std::unique_ptr<Expr> operators(int p_level, std::unique_ptr<Expr> p_first = nullptr) {
		const Chain chain(*this, !p_first);
		std::unique_ptr<Expr> left = std::move(p_first);
		if (!left) {
			left = at_prefix() ? prefixed() : type_test();
		}
		for (int level = binary_level(); level >= p_level; level = binary_level()) {
			const Token &first = peek();
			const bool negated = first.kind == TokenKind::Not;
			if (!wrap(first) || (negated && !wrap(first))) {
				return left;
			}
			if (negated) {
				advance();
			}
			const Token &op = advance();
			const uint32_t start = left->range.first;
			std::unique_ptr<Expr> right;
			{
				const Nested operand(*this, negated ? 2 : 1);
				right = operators(level + 1);
			}
			left = binary(op, std::move(left), std::move(right));
			if (negated) {
				left = unary_op(first, TokenKind::Not, std::move(left), start);
			}
		}
		return left;
	}

	// A prefix operator comes next. GDScript takes one wherever an operand
	// starts, however tightly what is around it binds
	// (modules/gdscript/gdscript_parser.cpp:2799-2810; 6b1d992).
	bool at_prefix() const {
		return check(TokenKind::Not) || check(TokenKind::Bang) || check(TokenKind::Minus) || check(TokenKind::Plus) || check(TokenKind::Tilde);
	}

	// A prefix operator, which takes what follows by its own precedence, as
	// in GDScript: `not` up to an `and`, an `or` or a conditional, a sign and
	// `~` up to a `**` (modules/gdscript/gdscript_parser.cpp:2948-2990; 6b1d992).
	// So `a == not b == c` is `a == (not (b == c))`.
	std::unique_ptr<Expr> prefixed() {
		const Token &op = advance();
		std::unique_ptr<Expr> operand;
		{
			const Nested level(*this);
			operand = level.too_deep ? error_expr(level.first) : operators(op.kind == TokenKind::Not || op.kind == TokenKind::Bang ? NOT : SIGN);
		}
		if (op.kind == TokenKind::Not || op.kind == TokenKind::Bang) {
			// `!` is `not`, as in GDScript.
			return unary_op(op, TokenKind::Not, std::move(operand), index(op));
		}
		auto expr = unary_op(op, op.kind, std::move(operand), index(op));
		if (op.kind == TokenKind::Minus && expr->left->kind == ExprKind::IntLiteral && expr->left->int_overflows) {
			// -9223372036854775808 is the smallest int; its magnitude alone is not.
			auto literal = std::move(expr->left);
			literal->int_overflows = false;
			literal->range = expr->range;
			return literal;
		}
		return expr;
	}

	// `await` takes a prefix operator with what it takes, or a value with its
	// calls, members and subscripts; a `**` or an `is` after that applies to
	// what it gives (modules/gdscript/gdscript_parser.cpp:3226-3240; 6b1d992).
	std::unique_ptr<Expr> awaited() {
		auto expr = make(ExprKind::Await, advance());
		const bool was_awaiting = awaiting;
		awaiting = true;
		{
			const Nested operand(*this);
			expr->left = operand.too_deep ? error_expr(operand.first) : (at_prefix() ? prefixed() : (check(TokenKind::Await) ? awaited() : postfix()));
		}
		awaiting = was_awaiting;
		expr->range = span(expr->range.first);
		return awaiting ? std::move(expr) : postfix(std::move(expr));
	}

	// `x is T` and `x is not T` bind tighter than arithmetic, as in GDScript
	// (gdscript_parser.h:1451).
	std::unique_ptr<Expr> type_test() {
		const Chain chain(*this);
		auto expr = check(TokenKind::Await) ? awaited() : postfix();
		while (!after_block() && check(TokenKind::Is) && wrap(peek())) {
			auto test = make(ExprKind::TypeTest, advance());
			test->bool_value = match(TokenKind::Not);
			test->cast_type = type_ref();
			test->range = span(expr->range.first);
			test->left = std::move(expr);
			expr = std::move(test);
		}
		return expr;
	}

	void call_arguments(Expr &r_call) {
		expect(TokenKind::ParenOpen, "\"(\"");
		while (!failed && !check(TokenKind::ParenClose)) {
			std::string name;
			uint32_t name_token = 0;
			if (check(TokenKind::Identifier) && peek(1).kind == TokenKind::Equal) {
				name_token = uint32_t(at);
				name = advance().text;
				advance();
			}
			auto arg = expression();
			if (!name.empty() || !r_call.arg_names.empty()) {
				r_call.arg_names.resize(r_call.args.size());
				r_call.arg_names.push_back(name);
				r_call.arg_name_tokens.resize(r_call.args.size());
				r_call.arg_name_tokens.push_back(name_token);
			}
			r_call.args.push_back(std::move(arg));
			if (!comma()) {
				break;
			}
		}
		expect(TokenKind::ParenClose, "\")\"");
	}

	std::unique_ptr<Expr> postfix() {
		const Chain chain(*this);
		return postfix(primary());
	}

	// A call takes the place of the name or member it calls, at its level.
	std::unique_ptr<Expr> postfix(std::unique_ptr<Expr> p_expr) {
		auto expr = std::move(p_expr);
		while (!after_block()) {
			if ((check(TokenKind::Period) || check(TokenKind::BracketOpen) || (check(TokenKind::Question) && !awaiting)) && !wrap(peek())) {
				return expr;
			}
			if (check(TokenKind::ParenOpen) && (expr->kind == ExprKind::Name || expr->kind == ExprKind::Member)) {
				// `f(...)` or `base.f(...)`.
				auto call = make(ExprKind::Call, peek());
				call->name_token = expr->name_token;
				call->text = expr->text;
				call->base = std::move(expr->base);
				call_arguments(*call);
				call->range = span(expr->range.first);
				expr = std::move(call);
			} else if (check(TokenKind::Period)) {
				advance();
				auto member = std::make_unique<Expr>();
				member->kind = ExprKind::Member;
				const uint32_t name_at = uint32_t(at);
				// A keyword names a member too, as in GDScript, such as or() of T?
				// (modules/gdscript/gdscript_parser.cpp:3417-3419; ed1daf0).
				const Token &name = is_node_name(peek().kind) ? advance() : expect(TokenKind::Identifier, "a member name");
				member->text = name.text;
				member->name_token = failed ? span(name_at).first : index(name);
				member->range = span(expr->range.first);
				member->base = std::move(expr);
				expr = std::move(member);
			} else if (check(TokenKind::BracketOpen)) {
				auto subscript = make(ExprKind::Subscript, advance());
				subscript->right = expression();
				// `Dictionary[K, V]` names a type, as before `.try_from(v)` (spec §5.3).
				while (expr->kind == ExprKind::Name && expr->text == "Dictionary" && match(TokenKind::Comma)) {
					subscript->args.push_back(expression());
				}
				expect(TokenKind::BracketClose, "\"]\"");
				subscript->range = span(expr->range.first);
				subscript->base = std::move(expr);
				expr = std::move(subscript);
			} else if (check(TokenKind::Question) && !awaiting) {
				auto tried = make(ExprKind::Try, advance());
				tried->range = span(expr->range.first);
				tried->left = std::move(expr);
				expr = std::move(tried);
			} else {
				return expr;
			}
		}
		return expr;
	}

	// `$Head/Camera`, `$"../Level"`, `%Name` or `$%Name/Child` (spec §7.1).
	std::unique_ptr<Expr> get_node() {
		bool complete = false;
		const size_t end = node_path_end(tokens, at, complete);
		auto expr = make(ExprKind::GetNode, peek());
		for (std::string unique; at < end;) {
			const Token &token = advance();
			if (token.kind == TokenKind::Percent) {
				unique = "%";
			} else if (token.kind == TokenKind::Slash) {
				expr->text += "/";
			} else if (token.kind != TokenKind::Dollar) {
				expr->text += unique + token.text;
				unique.clear();
			}
		}
		if (!complete) {
			fail(peek(), std::string("Expected a node path after ") + token_name(tokens[last].kind) + ", found " + token_name(peek().kind) + ".");
		}
		expr->range = span(expr->range.first);
		return expr;
	}

	std::unique_ptr<Expr> primary() {
		if (failed) {
			return error_expr(uint32_t(at));
		}
		const Token &token = peek();
		switch (token.kind) {
			case TokenKind::Int: {
				advance();
				auto expr = make(ExprKind::IntLiteral, token);
				expr->int_value = token.int_value;
				expr->int_overflows = token.int_overflows;
				return expr;
			}
			case TokenKind::Float: {
				advance();
				auto expr = make(ExprKind::FloatLiteral, token);
				expr->float_value = token.float_value;
				return expr;
			}
			case TokenKind::String:
			case TokenKind::StringName:
			case TokenKind::NodePath: {
				advance();
				auto expr = make(ExprKind::StringLiteral, token);
				expr->text = token.text;
				expr->op = token.kind;
				return expr;
			}
			case TokenKind::True:
			case TokenKind::False: {
				advance();
				auto expr = make(ExprKind::BoolLiteral, token);
				expr->bool_value = token.kind == TokenKind::True;
				return expr;
			}
			case TokenKind::Identifier:
				if (is_word(token, "None")) {
					advance();
					return make(ExprKind::NoneLiteral, token);
				}
				if (is_word(token, "async") && peek(1).kind == TokenKind::Func) {
					return lambda();
				}
				[[fallthrough]];
			case TokenKind::Super: {
				advance();
				auto expr = make(ExprKind::Name, token);
				expr->text = token.text;
				expr->name_token = index(token);
				return expr;
			}
			case TokenKind::Self:
				advance();
				return make(ExprKind::Self, token);
			case TokenKind::Null: {
				advance();
				auto expr = make(ExprKind::NoneLiteral, token);
				expr->op = TokenKind::Null;
				return expr;
			}
			case TokenKind::Dollar:
			case TokenKind::Percent:
				return get_node();
			case TokenKind::BracketOpen: {
				auto expr = make(ExprKind::ArrayLiteral, advance());
				while (!failed && !check(TokenKind::BracketClose)) {
					expr->args.push_back(expression());
					if (!comma()) {
						break;
					}
				}
				expect(TokenKind::BracketClose, "\"]\"");
				expr->range = span(expr->range.first);
				return expr;
			}
			case TokenKind::BraceOpen:
				return dictionary_literal();
			case TokenKind::Func:
				return lambda();
			case TokenKind::ParenOpen: {
				advance();
				auto expr = expression();
				expect(TokenKind::ParenClose, "\")\"");
				expr->range = span(index(token));
				return expr;
			}
			// Spread arguments wait for a later version (spec §4.6, §14.2).
			case TokenKind::Ellipsis:
				fail(token, "Arguments cannot be spread with \"...\"; to pass those of an Array, use callv().");
				return error_expr(index(token));
			default:
				fail(token, std::string("Expected an expression, found ") + token_name(token.kind) + ".");
				return error_expr(index(token));
		}
	}

	// `func name(params) -> T: body`, the name and the return type optional
	// (spec §3.11). The body is an indented block, or statements on the same
	// line up to what ends the expression the lambda is in.
	std::unique_ptr<Expr> lambda() {
		const uint32_t first = uint32_t(at);
		auto expr = make(ExprKind::Lambda, peek());
		auto function = std::make_unique<FuncDecl>();
		function->is_lambda = true;
		function->is_async = match_word("async");
		function->name_token = uint32_t(at);
		expect(TokenKind::Func, "\"func\"");
		if (check(TokenKind::Identifier)) {
			function->name_token = uint32_t(at);
			function->name = advance().text;
		}
		expect(TokenKind::ParenOpen, "\"(\"");
		if (!failed) {
			function->params = params();
		}
		if (match(TokenKind::Arrow)) {
			function->return_type_ref = type_ref();
		}
		expect(TokenKind::Colon, "\":\"");
		if (!failed) {
			const bool indented = check(TokenKind::Newline);
			const int was_inline = inline_lambdas;
			inline_lambdas = indented ? 0 : inline_lambdas + 1;
			function->body = block();
			inline_lambdas = was_inline;
			if (indented) {
				// The statement around it ends with the block.
				block_end = uint32_t(at);
				block_end_stops = 0;
			}
		}
		function->range = span(first);
		expr->range = function->range;
		expr->function = std::move(function);
		return expr;
	}

	// What ends the statements of a lambda on one line.
	bool ends_inline() const {
		switch (peek().kind) {
			case TokenKind::Newline:
			case TokenKind::Dedent:
			case TokenKind::EndOfFile:
			case TokenKind::ParenClose:
			case TokenKind::BracketClose:
			case TokenKind::BraceClose:
			case TokenKind::Comma:
				return true;
			default:
				return false;
		}
	}

	// `{k: v}`, or `{name = v}` with names or strings as keys, one style per
	// literal, as in GDScript (modules/gdscript/gdscript_parser.cpp:3302-3342).
	std::unique_ptr<Expr> dictionary_literal() {
		auto expr = make(ExprKind::DictionaryLiteral, advance());
		while (!failed && !check(TokenKind::BraceClose)) {
			const Token &start = peek();
			std::unique_ptr<Expr> key;
			if (start.kind == TokenKind::Identifier && peek(1).kind == TokenKind::Equal) {
				const Nested level(*this);
				if (level.too_deep) {
					break;
				}
				key = make(ExprKind::StringLiteral, advance());
				key->text = start.text;
			} else {
				key = expression();
			}
			const bool lua = check(TokenKind::Equal);
			if (!expr->args.empty() && lua != expr->bool_value) {
				fail(peek(), "A dictionary is written with \":\" or \"=\" after every key, not both.");
			} else if (lua && key->kind != ExprKind::StringLiteral) {
				fail(start, "A key written with \"=\" is a name or a string, as in { key = value }.");
			}
			expr->bool_value = lua;
			if (!match(TokenKind::Equal)) {
				expect(TokenKind::Colon, "\":\" or \"=\" after the key");
			}
			expr->args.push_back(std::move(key));
			expr->args.push_back(expression());
			if (!comma()) {
				break;
			}
		}
		expect(TokenKind::BraceClose, "\"}\"");
		expr->range = span(expr->range.first);
		return expr;
	}

	/* Statements */

	// After a colon: the statements on the same line, which semicolons
	// separate, or an indented block, as in GDScript
	// (modules/gdscript/gdscript_parser.cpp:1966-2010; ed1daf0).
	Block block() {
		Block body;
		if (!check(TokenKind::Newline)) {
			do {
				semicolon = false;
				body.push_back(statement());
			} while (!failed && semicolon);
			semicolon = false;
			return body;
		}
		advance();
		if (!check(TokenKind::Indent)) {
			// A line that failed may have lost the colon that wanted a block.
			if (!line_failed) {
				missing_block("an indented block");
			}
			return body;
		}
		advance();
		statements(body);
		match(TokenKind::Dedent);
		// A statement that failed may not have reached the end of its line.
		semicolon = false;
		return body;
	}

	void statements(Block &r_body) {
		while (!check(TokenKind::Dedent) && !check(TokenKind::EndOfFile)) {
			if (check(TokenKind::Indent)) {
				auto stmt = std::make_unique<Stmt>();
				stmt->kind = StmtKind::Error;
				const uint32_t first = uint32_t(at);
				const Nested level(*this);
				if (level.too_deep) {
					skip_block();
				} else {
					stmt->body = stray_block();
				}
				stmt->range = span(first);
				r_body.push_back(std::move(stmt));
			} else if (check(TokenKind::At)) {
				statement_annotation();
			} else if (!match(TokenKind::Newline)) {
				r_body.push_back(statement());
			}
		}
	}

	// An indented block that nothing opens, whose statements are kept for the
	// tools. After a line that failed it is a consequence of that error, and
	// its own errors are not reported.
	Block stray_block() {
		const bool quiet = line_failed;
		const size_t reported = errors.size();
		if (!quiet) {
			report(peek(), "Unexpected indentation.");
		}
		advance();
		Block body;
		statements(body);
		match(TokenKind::Dedent);
		if (quiet) {
			errors.resize(reported);
		}
		return body;
	}

	// A stray block where declarations go, as the body of a function without a name.
	FuncDecl stray_function() {
		FuncDecl function;
		function.name_token = uint32_t(at);
		function.body = stray_block();
		function.range = span(function.name_token);
		return function;
	}

	void end_of_statement() {
		if (inline_lambdas > 0) {
			semicolon = match(TokenKind::Semicolon) && !ends_inline();
			if (!semicolon && !ends_inline() && !after_block()) {
				fail(peek(), std::string("Expected the end of the lambda, found ") + token_name(peek().kind) + ".");
			}
			return;
		}
		if (after_block()) {
			block_end = NO_OFFSET;
			return;
		}
		// `a = 1; b = 2`: the next statement follows on the same line.
		semicolon = match(TokenKind::Semicolon) && !check(TokenKind::Newline) && !check(TokenKind::Dedent) && !check(TokenKind::EndOfFile);
		if (semicolon) {
			return;
		}
		if (!check(TokenKind::Dedent) && !check(TokenKind::EndOfFile)) {
			expect(TokenKind::Newline, "a line break");
		}
	}

	// After the colon of a declaration with a block of its own: the line
	// break and the indent, false without them.
	bool open_block(const char *p_what) {
		if (!check(TokenKind::Newline)) {
			fail(peek(), std::string("Expected a line break, found ") + token_name(peek().kind) + ".");
		}
		if (!match(TokenKind::Newline)) {
			return false;
		}
		if (match(TokenKind::Indent)) {
			return true;
		}
		if (!line_failed) {
			missing_block(p_what);
		}
		return false;
	}

	// At the colon, as GDScript reports it after the line break
	// (modules/gdscript/gdscript_parser.cpp:238-240, 610, 1956), so that the
	// error is that of the declaration or statement without its block, which
	// other scripts then cannot use.
	void missing_block(const char *p_what) {
		report(tokens[last], std::string("Expected ") + p_what + ", found " + token_name(peek().kind) + ".");
	}

	std::unique_ptr<Stmt> make_stmt(StmtKind p_kind, const Token &p_at) {
		auto stmt = std::make_unique<Stmt>();
		stmt->kind = p_kind;
		stmt->range = { index(p_at), index(p_at) };
		return stmt;
	}

	std::unique_ptr<Stmt> if_statement(const Token &p_keyword) {
		auto stmt = make_stmt(StmtKind::If, p_keyword);
		stmt->condition = expression();
		expect(TokenKind::Colon, "\":\"");
		stmt->body = block();
		if (check(TokenKind::Elif)) {
			// Each `elif` is an `if` in the branch before it.
			const Nested branch(*this);
			if (!branch.too_deep) {
				const Token &elif = advance();
				stmt->else_body.push_back(if_statement(elif));
			} else {
				do {
					skip_line();
					skip_block();
				} while (match(TokenKind::Elif) || match(TokenKind::Else));
			}
		} else if (match(TokenKind::Else)) {
			expect(TokenKind::Colon, "\":\"");
			stmt->else_body = block();
		}
		stmt->range = span(index(p_keyword));
		return stmt;
	}

	// `match value:` and its branches (spec §5.6).
	std::unique_ptr<Stmt> match_statement(const Token &p_keyword) {
		auto stmt = make_stmt(StmtKind::Match, p_keyword);
		stmt->value = expression();
		expect(TokenKind::Colon, "\":\"");
		if (open_block("an indented block of patterns")) {
			while (!check(TokenKind::Dedent) && !check(TokenKind::EndOfFile)) {
				MatchBranch branch;
				const uint32_t first = uint32_t(at);
				if (check(TokenKind::Indent)) {
					// A branch without patterns, for the statements of the block.
					branch.body = stray_block();
				} else if (begins_statement_only(peek())) {
					// So is a statement where a pattern should be.
					report(peek(), std::string("Expected a pattern, found ") + token_name(peek().kind) + ".");
					branch.body.push_back(statement());
				} else {
					do {
						branch.patterns.push_back(pattern());
					} while (match(TokenKind::Comma));
					if (match_word("when")) {
						branch.guard = expression();
					}
					// A value on a line without a colon is a statement where a
					// pattern should be, as a line cut short leaves a branch's body.
					std::unique_ptr<Expr> statement_value;
					if (!failed && check(TokenKind::Newline) && branch.patterns.size() == 1 && !branch.guard) {
						Pattern &only = branch.patterns[0];
						statement_value = only.kind == PatternKind::Value ? std::move(only.value) : (only.kind == PatternKind::Constructor ? pattern_call(only) : nullptr);
					}
					expect(TokenKind::Colon, "\":\"");
					branch.body = block();
					if (statement_value) {
						auto stmt = std::make_unique<Stmt>();
						stmt->kind = StmtKind::Expression;
						stmt->range = statement_value->range;
						stmt->value = std::move(statement_value);
						branch.patterns.clear();
						branch.body.insert(branch.body.begin(), std::move(stmt));
					}
				}
				branch.range = span(first);
				stmt->branches.push_back(std::move(branch));
			}
			match(TokenKind::Dedent);
		}
		stmt->range = span(index(p_keyword));
		return stmt;
	}

	static bool begins_statement_only(const Token &p_token) {
		const TokenKind kind = p_token.kind;
		return kind == TokenKind::Return || kind == TokenKind::If || kind == TokenKind::While || kind == TokenKind::For ||
				is_word(p_token, "match") || kind == TokenKind::Pass || kind == TokenKind::Break || kind == TokenKind::Breakpoint || kind == TokenKind::Continue || kind == TokenKind::Const ||
				kind == TokenKind::Assert;
	}

	Pattern pattern() {
		Pattern result;
		const uint32_t first = uint32_t(at);
		const Nested level(*this);
		if (level.too_deep) {
			result.range = span(first);
			return result;
		}
		if (check(TokenKind::Identifier) && peek().text == "_") {
			advance();
		} else if (match(TokenKind::Var)) {
			result.kind = PatternKind::Bind;
			const Token &name = declared_name("a variable name");
			result.name = name.text;
			result.name_token = index(name);
		} else if (check(TokenKind::BracketOpen) || check(TokenKind::BraceOpen)) {
			const bool array = advance().kind == TokenKind::BracketOpen;
			result.kind = array ? PatternKind::Array : PatternKind::Dictionary;
			const TokenKind close = array ? TokenKind::BracketClose : TokenKind::BraceClose;
			while (!failed && !check(close)) {
				if (result.rest) {
					report(peek(), std::string("`..` ends ") + (array ? "an array" : "a dictionary") + " pattern.");
				}
				if (check(TokenKind::Period) && peek(1).kind == TokenKind::Period) {
					advance();
					advance();
					result.rest = true;
				} else if (array) {
					result.items.push_back(pattern());
				} else {
					const uint32_t entry = uint32_t(at);
					std::unique_ptr<Expr> key = expression();
					Pattern item = match(TokenKind::Colon) ? pattern() : Pattern();
					item.key = std::move(key);
					item.range = span(entry);
					result.items.push_back(std::move(item));
				}
				if (!match(TokenKind::Comma)) {
					break;
				}
			}
			expect(close, array ? "\"]\"" : "\"}\"");
		} else if (const int names = called_names()) {
			// `A.B(...)`, a constructor or a call, which the checker tells apart.
			result.kind = PatternKind::Constructor;
			{
				const Nested callee_level(*this);
				const Chain chain(*this);
				for (int i = 0; !callee_level.too_deep && i < names && (i == 0 || wrap(peek())); i++) {
					if (i > 0) {
						advance();
					}
					const Token &name = advance();
					auto callee = make(i == 0 ? ExprKind::Name : ExprKind::Member, name);
					callee->text = name.text;
					callee->name_token = index(name);
					callee->base = std::move(result.value);
					callee->range = span(first);
					result.value = std::move(callee);
				}
			}
			if (failed) {
				result.kind = PatternKind::Wildcard;
				result.value = nullptr;
				result.range = span(first);
				return result;
			}
			advance();
			while (!failed && !check(TokenKind::ParenClose)) {
				if (check(TokenKind::Period) && peek(1).kind == TokenKind::Period) {
					advance();
					advance();
					result.rest = true;
				} else {
					uint32_t field_token = 0;
					std::string field;
					if (check(TokenKind::Identifier) && peek(1).kind == TokenKind::Equal) {
						field_token = uint32_t(at);
						field = advance().text;
						advance();
					}
					result.items.push_back(pattern());
					result.items.back().field = field;
					result.items.back().field_token = field_token;
				}
				if (!match(TokenKind::Comma)) {
					break;
				}
			}
			expect(TokenKind::ParenClose, "\")\"");
		} else {
			result.kind = PatternKind::Value;
			result.value = expression();
		}
		result.range = span(first);
		return result;
	}

	// How many names `A.B.C(` has before its parenthesis, or 0 if it is not one.
	int called_names() const {
		int names = 0;
		size_t k = 0;
		while (peek(k).kind == TokenKind::Identifier) {
			names++;
			if (peek(k + 1).kind == TokenKind::ParenOpen) {
				return names;
			}
			if (peek(k + 1).kind != TokenKind::Period) {
				return 0;
			}
			k += 2;
		}
		return 0;
	}

	std::unique_ptr<Stmt> statement() {
		const Token &token = peek();
		const Nested level(*this);
		if (level.too_deep) {
			auto stmt = make_stmt(StmtKind::Error, token);
			stmt->range = span(level.first);
			skip_block();
			return stmt;
		}
		// Elsewhere a name, as in GDScript (modules/gdscript/gdscript_parser.cpp:2079).
		if (is_word(token, "match")) {
			advance();
			return match_statement(token);
		}
		switch (token.kind) {
			case TokenKind::Var:
			case TokenKind::Const: {
				advance();
				const bool is_const = token.kind == TokenKind::Const;
				auto stmt = make_stmt(is_const ? StmtKind::Const : StmtKind::Var, token);
				const Token &name = declared_name(is_const ? "a constant name" : "a variable name");
				stmt->name = name.text;
				stmt->name_token = index(name);
				if (match(TokenKind::Colon) && !check(TokenKind::Equal)) {
					stmt->declared_type = type_ref();
				}
				if (is_const) {
					expect(TokenKind::Equal, "\"=\"");
					stmt->value = expression();
				} else if (match(TokenKind::Equal)) {
					stmt->value = expression();
				}
				stmt->range = span(index(token));
				end_of_statement();
				return stmt;
			}
			case TokenKind::If:
				advance();
				return if_statement(token);
			case TokenKind::While: {
				advance();
				auto stmt = make_stmt(StmtKind::While, token);
				stmt->condition = expression();
				expect(TokenKind::Colon, "\":\"");
				stmt->body = block();
				stmt->range = span(index(token));
				return stmt;
			}
			case TokenKind::For: {
				advance();
				auto stmt = make_stmt(StmtKind::For, token);
				const Token &name = declared_name("a variable name");
				stmt->name = name.text;
				stmt->name_token = index(name);
				if (match(TokenKind::Colon)) {
					stmt->declared_type = type_ref();
				}
				expect(TokenKind::In, "\"in\"");
				stmt->value = expression();
				expect(TokenKind::Colon, "\":\"");
				stmt->body = block();
				stmt->range = span(index(token));
				return stmt;
			}
			case TokenKind::Return: {
				advance();
				auto stmt = make_stmt(StmtKind::Return, token);
				if (!check(TokenKind::Newline) && !check(TokenKind::Dedent) && !check(TokenKind::EndOfFile) && !(inline_lambdas > 0 && (ends_inline() || check(TokenKind::Semicolon)))) {
					stmt->value = expression();
				}
				stmt->range = span(index(token));
				end_of_statement();
				return stmt;
			}
			case TokenKind::Assert: {
				advance();
				auto stmt = make_stmt(StmtKind::Assert, token);
				expect(TokenKind::ParenOpen, "\"(\"");
				stmt->condition = expression();
				if (match(TokenKind::Comma) && !check(TokenKind::ParenClose)) {
					stmt->value = expression();
					match(TokenKind::Comma);
				}
				expect(TokenKind::ParenClose, "\")\"");
				stmt->range = span(index(token));
				end_of_statement();
				return stmt;
			}
			case TokenKind::Pass:
			case TokenKind::Break:
			case TokenKind::Breakpoint:
			case TokenKind::Continue: {
				advance();
				const StmtKind kind = token.kind == TokenKind::Pass ? StmtKind::Pass : (token.kind == TokenKind::Break ? StmtKind::Break : (token.kind == TokenKind::Breakpoint ? StmtKind::Breakpoint : StmtKind::Continue));
				auto stmt = make_stmt(kind, token);
				end_of_statement();
				return stmt;
			}
			default:
				break;
		}

		auto expr = expression();
		const TokenKind op = peek().kind;
		if (op == TokenKind::Equal || compound_operator(op) != TokenKind::Invalid) {
			advance();
			auto stmt = make_stmt(StmtKind::Assign, token);
			stmt->assign_op = op;
			stmt->target = std::move(expr);
			stmt->value = expression();
			stmt->range = span(index(token));
			end_of_statement();
			return stmt;
		}
		auto stmt = make_stmt(StmtKind::Expression, token);
		stmt->range = expr->range;
		stmt->value = std::move(expr);
		end_of_statement();
		return stmt;
	}

	/* Declarations */

	// After "(": parameters up to the ")". Those of a signal have no rest
	// parameter, as in GDScript.
	std::vector<ParamDecl> params(bool p_signal = false) {
		std::vector<ParamDecl> result;
		while (!failed && !check(TokenKind::ParenClose)) {
			ParamDecl param;
			const uint32_t first = uint32_t(at);
			if (!result.empty() && result.back().is_rest) {
				report(peek(), "The rest parameter must be the last.");
			}
			if (check(TokenKind::Ellipsis)) {
				if (p_signal) {
					report(peek(), "A signal cannot have a rest parameter.");
				}
				advance();
				param.is_rest = !p_signal;
			}
			const Token &param_name = p_signal ? expect(TokenKind::Identifier, "a parameter name") : declared_name("a parameter name");
			param.name = param_name.text;
			param.name_token = index(param_name);
			// `speed := 5.0` takes the type of its default value (spec §4.6), as
			// in GDScript (modules/gdscript/gdscript_parser.cpp:1523-1526; ed1daf0).
			if (match(TokenKind::Colon)) {
				param.infers_type = check(TokenKind::Equal);
				if (!param.infers_type) {
					param.declared_type = type_ref();
				}
			}
			if (check(TokenKind::Equal) && param.is_rest) {
				report(peek(), "The rest parameter cannot have a default value.");
			}
			if (match(TokenKind::Equal)) {
				if (check(TokenKind::Ellipsis)) {
					param.default_value = make(ExprKind::Error, advance()); // An interface method's (spec §3.9).
					param.default_value->op = TokenKind::Ellipsis;
				} else {
					param.default_value = expression();
				}
			}
			param.range = span(first);
			result.push_back(std::move(param));
			if (!comma()) {
				break;
			}
		}
		expect(TokenKind::ParenClose, "\")\"");
		return result;
	}

	// After "interface": the name, the interfaces it extends, and a block of
	// method signatures, properties and signals (spec §3.9).
	InterfaceDecl interface(bool p_is_pub, uint32_t p_first, ClassDecl &r_class) {
		InterfaceDecl decl;
		const Token &name = declared_name("an interface name");
		decl.name = name.text;
		decl.name_token = index(name);
		decl.is_pub = p_is_pub;
		if (match(TokenKind::Extends)) {
			do {
				decl.extends.push_back(type_ref());
			} while (match(TokenKind::Comma));
		}
		expect(TokenKind::Colon, "\":\"");
		if (open_block("an indented block")) {
			while (!check(TokenKind::Dedent) && !check(TokenKind::EndOfFile)) {
				if (check(TokenKind::Indent)) {
					r_class.functions.push_back(stray_function());
					continue;
				}
				if (match(TokenKind::Pass)) {
					end_of_statement();
					continue;
				}
				const uint32_t first = uint32_t(at);
				bool is_readonly = false;
				if (match(TokenKind::At)) {
					const Token &annotation = expect(TokenKind::Identifier, "an annotation name");
					if (!failed && on_annotation) {
						on_annotation(annotation, AnnotationPlace::Interface);
					}
					if (!failed && annotation.text != "readonly") {
						fail(annotation, "An interface property takes only @readonly.");
					}
					is_readonly = true;
					match(TokenKind::Newline);
				}
				if (match(TokenKind::Var)) {
					InterfaceProperty property;
					const Token &property_name = declared_name("a property name");
					property.name = property_name.text;
					property.name_token = index(property_name);
					property.is_readonly = is_readonly;
					expect(TokenKind::Colon, "\":\" and the property's type");
					property.type_ref = type_ref();
					property.range = span(first);
					end_of_statement();
					decl.properties.push_back(std::move(property));
					continue;
				}
				if (is_readonly) {
					fail(peek(), "@readonly is only for interface properties.");
				} else if (match(TokenKind::Signal)) {
					SignalDecl signal;
					const Token &signal_name = declared_name("a signal name");
					signal.name = signal_name.text;
					signal.name_token = index(signal_name);
					signal.is_pub = true;
					if (match(TokenKind::ParenOpen)) {
						signal.params = params(true);
					}
					signal.range = span(first);
					end_of_statement();
					decl.signals.push_back(std::move(signal));
					continue;
				}
				FuncDecl method;
				method.has_body = false;
				method.is_async = match_word("async");
				expect(TokenKind::Func, "\"func\"");
				if (failed) {
					end_of_statement();
					continue;
				}
				const Token &method_name = declared_name("a method name");
				method.name = method_name.text;
				method.name_token = index(method_name);
				method.is_pub = true;
				expect(TokenKind::ParenOpen, "\"(\"");
				method.params = params();
				if (match(TokenKind::Arrow)) {
					method.return_type_ref = type_ref();
				}
				if (check(TokenKind::Colon)) {
					fail(peek(), "Default methods of interfaces are not supported yet.");
				}
				method.range = span(first);
				end_of_statement();
				decl.methods.push_back(std::move(method));
			}
			match(TokenKind::Dedent);
		}
		decl.range = span(p_first);
		return decl;
	}

	// After "enum": the name, if any, and the values in braces, each `NAME` or
	// `NAME = value`, as in GDScript, or `NAME(field: Type, ...)` (spec §3.7).
	EnumDecl enumeration(bool p_is_pub, uint32_t p_first) {
		EnumDecl decl;
		decl.is_pub = p_is_pub;
		if (check(TokenKind::Identifier)) {
			const Token &name = declared_name("an enum name");
			decl.name = name.text;
			decl.name_token = index(name);
		}
		expect(TokenKind::BraceOpen, "\"{\"");
		while (!failed && !check(TokenKind::BraceClose)) {
			const uint32_t first = uint32_t(at);
			// Only the values of an enum without a name have bare names.
			const Token &name = decl.name.empty() ? declared_name("the name of a value") : expect(TokenKind::Identifier, "the name of a value");
			if (failed) {
				break;
			}
			EnumValueDecl value;
			value.name = name.text;
			value.name_token = index(name);
			if (match(TokenKind::ParenOpen)) {
				decl.has_payloads = true;
				do {
					VarDecl field;
					const Token &field_name = expect(TokenKind::Identifier, "the name of a field");
					field.name = field_name.text;
					field.name_token = index(field_name);
					expect(TokenKind::Colon, "\":\" and the field's type");
					if (!failed) {
						field.declared_type = type_ref();
					}
					field.range = span(index(field_name));
					value.fields.push_back(std::move(field));
				} while (!failed && match(TokenKind::Comma) && !check(TokenKind::ParenClose));
				expect(TokenKind::ParenClose, "\")\"");
			}
			if (match(TokenKind::Equal)) {
				value.value = expression();
			}
			value.range = span(first);
			decl.values.push_back(std::move(value));
			if (!comma()) {
				break;
			}
		}
		expect(TokenKind::BraceClose, "\"}\"");
		decl.range = span(p_first);
		end_of_statement();
		return decl;
	}

	// `extends Base`, which `implements A, B` may follow, or `implements A, B`
	// alone (spec §2.1, §3.9). The base is a class name, as `Other.Inner` for
	// an inner class (§4.1), or a script's path.
	void class_header(ClassDecl &r_class, bool &r_has_extends) {
		if (check(TokenKind::Extends)) {
			const Token &keyword = advance();
			if (r_has_extends) {
				fail(keyword, "The class already has a base class.");
				return;
			}
			r_class.extends_path = check(TokenKind::String);
			const Token &base = r_class.extends_path ? advance() : expect(TokenKind::Identifier, "a base class name or script path");
			r_class.extends = base.text;
			r_class.extends_token = index(base);
			r_has_extends = true;
			while (!r_class.extends_path && !failed && check(TokenKind::Period) && peek(1).kind == TokenKind::Identifier) {
				advance();
				r_class.extends += "." + advance().text;
			}
		}
		if (check_word("implements")) {
			const Token &keyword = advance();
			if (!r_class.implements.empty()) {
				fail(keyword, "The class already names the interfaces it implements.");
				return;
			}
			do {
				r_class.implements.push_back(type_ref());
			} while (match(TokenKind::Comma));
		}
	}

	// After "class": the name, the header and a block of members, which may
	// begin with `extends` and `implements` lines (spec §2.1, §4.1).
	std::unique_ptr<ClassDecl> inner_class(bool p_is_pub, bool p_is_abstract, uint32_t p_first) {
		auto decl = std::make_unique<ClassDecl>();
		const Nested level(*this);
		if (level.too_deep) {
			const Token &name = tokens[level.first];
			decl->name = name.kind == TokenKind::Identifier ? name.text : std::string();
			decl->name_token = level.first;
			skip_block();
			decl->range = span(p_first);
			return decl;
		}
		const Token &name = declared_name("a class name");
		decl->name = name.text;
		decl->name_token = index(name);
		decl->is_pub = p_is_pub;
		decl->is_abstract = p_is_abstract;
		bool has_extends = false;
		if (!failed) {
			class_header(*decl, has_extends);
		}
		expect(TokenKind::Colon, "\":\"");
		if (open_block("an indented block")) {
			bool seen_member = false;
			while (!check(TokenKind::Dedent) && !check(TokenKind::EndOfFile)) {
				if (match(TokenKind::Newline)) {
					continue;
				}
				if (check(TokenKind::Indent)) {
					decl->functions.push_back(stray_function());
					continue;
				}
				if (match(TokenKind::Pass)) {
					end_of_statement();
					continue;
				}
				// A string on a line of its own is a comment, as at the top level.
				if (check(TokenKind::String) && (peek(1).kind == TokenKind::Newline || peek(1).kind == TokenKind::Dedent)) {
					advance();
					continue;
				}
				if (check(TokenKind::ClassName)) {
					fail(peek(), "class_name belongs to the file's class.");
					continue;
				}
				if (check(TokenKind::Extends) || check_word("implements")) {
					if (seen_member) {
						fail(peek(), "\"" + peek().text + "\" belongs to the class header, before the members.");
						continue;
					}
					class_header(*decl, has_extends);
					end_of_statement();
					continue;
				}
				seen_member = true;
				member(*decl);
			}
			match(TokenKind::Dedent);
		}
		decl->range = span(p_first);
		return decl;
	}

	// After "struct": the name and a block of fields (spec §2.4, §3.6).
	StructDecl structure(bool p_is_pub, uint32_t p_first, ClassDecl &r_class) {
		StructDecl decl;
		const Token &name = declared_name("a struct name");
		decl.name = name.text;
		decl.name_token = index(name);
		decl.is_pub = p_is_pub;
		expect(TokenKind::Colon, "\":\"");
		if (open_block("an indented block")) {
			while (!check(TokenKind::Dedent) && !check(TokenKind::EndOfFile)) {
				if (check(TokenKind::Indent)) {
					r_class.functions.push_back(stray_function());
					continue;
				}
				if (match(TokenKind::Pass)) {
					end_of_statement();
					continue;
				}
				if (check(TokenKind::Func) || check(TokenKind::Static) || check_word("async")) {
					const uint32_t first = uint32_t(at);
					FuncDecl method;
					method.of_struct = true;
					method.is_static = match(TokenKind::Static);
					method.is_async = match_word("async");
					expect(TokenKind::Func, "\"func\"");
					// The names in its methods find the struct's own first (spec §3.6).
					const Token &method_name = declared_name("a method name");
					method.name = decl.name + "." + method_name.text;
					method.name_token = index(method_name);
					expect(TokenKind::ParenOpen, "\"(\"");
					method.params = params();
					if (match(TokenKind::Arrow)) {
						method.return_type_ref = type_ref();
					}
					expect(TokenKind::Colon, "\":\"");
					method.body = block();
					method.range = span(first);
					decl.methods.push_back(std::move(method));
					continue;
				}
				if (check_word("pub")) {
					fail(peek(), "A struct's fields and methods are visible wherever it is, so they take no pub.");
					end_of_statement();
					continue;
				}
				if (!check(TokenKind::Var)) {
					fail(peek(), std::string("Expected a field or a method, found ") + token_name(peek().kind) + ".");
					end_of_statement();
					continue;
				}
				const uint32_t first = uint32_t(at);
				advance();
				VarDecl field;
				const Token &field_name = declared_name("a field name");
				field.name = field_name.text;
				field.name_token = index(field_name);
				if (match(TokenKind::Colon) && !check(TokenKind::Equal)) {
					field.declared_type = type_ref();
				}
				if (match(TokenKind::Equal)) {
					field.initializer = expression();
				}
				if (check(TokenKind::Colon)) {
					fail(peek(), "A field has no setter or getter.");
				}
				field.range = span(first);
				end_of_statement();
				decl.fields.push_back(std::move(field));
			}
			match(TokenKind::Dedent);
		}
		decl.range = span(p_first);
		return decl;
	}

	// After `var x: T = v:`, the property's setter and getter (spec §4.4):
	// `set = f, get = g` on the same line, or a block of `set(value):` and
	// `get:`, which become the functions @set_x and @get_x, and of the named
	// forms.
	void accessors(VarDecl &r_decl, ClassDecl &r_class) {
		r_decl.accessor_token = uint32_t(at);
		if (!check(TokenKind::Newline)) {
			named_accessors(r_decl, false);
			end_of_statement();
			return;
		}
		if (!open_block("an indented block of set and get")) {
			return;
		}
		while (!check(TokenKind::Dedent) && !check(TokenKind::EndOfFile)) {
			if (check(TokenKind::Indent)) {
				r_class.functions.push_back(stray_function());
				continue;
			}
			if (peek(1).kind == TokenKind::Equal) {
				named_accessors(r_decl, true);
				end_of_statement();
				continue;
			}
			const bool is_async = match_word("async");
			const Token &keyword = expect(TokenKind::Identifier, "set or get");
			if (!failed && keyword.text != "set" && keyword.text != "get") {
				fail(keyword, "Expected set or get.");
			}
			if (failed) {
				end_of_statement();
				continue;
			}
			FuncDecl function;
			function.name_token = index(keyword);
			function.accessor_of = r_decl.name;
			function.is_static = r_decl.is_static;
			function.is_async = is_async;
			if (keyword.text == "set") {
				expect(TokenKind::ParenOpen, "\"(\"");
				const Token &param = declared_name("the parameter's name");
				ParamDecl value;
				value.name = param.text;
				value.name_token = index(param);
				value.range = span(value.name_token);
				expect(TokenKind::ParenClose, "\")\"");
				function.params.push_back(std::move(value));
				function.name = "@set_" + r_decl.name;
			} else {
				// `get():` too, as in GDScript (modules/gdscript/gdscript_parser.cpp:1437-1439).
				if (match(TokenKind::ParenOpen)) {
					expect(TokenKind::ParenClose, "\")\"");
				}
				function.name = "@get_" + r_decl.name;
			}
			if (!take_accessor(keyword.text == "set" ? r_decl.setter : r_decl.getter, function.name, keyword)) {
				end_of_statement();
				continue;
			}
			expect(TokenKind::Colon, "\":\"");
			function.body = block();
			function.range = span(function.name_token);
			r_class.functions.push_back(std::move(function));
		}
		match(TokenKind::Dedent);
	}

	// `set = f` or `get = g`, separated by commas, which in a block may end
	// a line, as in GDScript (modules/gdscript/gdscript_parser.cpp:1353-1360).
	void named_accessors(VarDecl &r_decl, bool p_in_block) {
		do {
			if (p_in_block) {
				match(TokenKind::Newline);
			}
			const Token &keyword = expect(TokenKind::Identifier, "set or get");
			if (!failed && keyword.text != "set" && keyword.text != "get") {
				fail(keyword, "Expected set or get.");
			}
			expect(TokenKind::Equal, "\"=\"");
			const Token &function = expect(TokenKind::Identifier, "a function name");
			if (failed || !take_accessor(keyword.text == "set" ? r_decl.setter : r_decl.getter, function.text, keyword)) {
				return;
			}
			(keyword.text == "set" ? r_decl.setter_token : r_decl.getter_token) = index(function);
		} while (match(TokenKind::Comma));
	}

	bool take_accessor(std::string &r_accessor, const std::string &p_function, const Token &p_at) {
		if (!r_accessor.empty()) {
			fail(p_at, "The property already has a " + p_at.text + "ter.");
			return false;
		}
		r_accessor = p_function;
		return true;
	}

	static bool is_group_annotation(const std::string &p_name) {
		return is_named(GROUP_ANNOTATIONS, p_name);
	}

	static bool is_class_annotation(const std::string &p_name) {
		return is_named(CLASS_ANNOTATIONS, p_name);
	}

	// Whether @abstract or @warning_ignore at the cursor is the class's: it is
	// when class_name, extends or an annotation only a class takes comes before
	// any member, as in GDScript (modules/gdscript/gdscript_parser.cpp:715-754,
	// 776-811); otherwise it is the member's after it, which the ## comment
	// above it documents.
	bool annotation_heads_class() const {
		size_t i = 0;
		while (true) {
			const TokenKind kind = peek(i).kind;
			if (kind == TokenKind::Newline) {
				i++;
				continue;
			}
			if (kind != TokenKind::At) {
				return kind == TokenKind::ClassName || kind == TokenKind::Extends || kind == TokenKind::EndOfFile;
			}
			const std::string &name = peek(i + 1).text;
			if (name == "tool" || name == "icon" || name == "static_unload") {
				return true;
			}
			i += 2;
			for (int depth = 0; peek(i).kind == TokenKind::ParenOpen || depth > 0; i++) {
				if (peek(i).kind == TokenKind::EndOfFile) {
					return false;
				}
				if (peek(i).kind == TokenKind::ParenOpen) {
					depth++;
				} else if (peek(i).kind == TokenKind::ParenClose) {
					depth--;
				}
			}
		}
	}

	// @warning_ignore_start and @warning_ignore_restore stand on a line of
	// their own, as in GDScript (modules/gdscript/gdscript_parser.cpp:183-184).
	static bool is_warning_region(const std::string &p_name) {
		return p_name != "warning_ignore" && is_named(WARNING_ANNOTATIONS, p_name);
	}

	// `@name` or `@name(args)`, at the "@"; false after a syntax error.
	bool annotation(Annotation &r_annotation, AnnotationPlace p_place) {
		const uint32_t at_sign = index(advance());
		const Token &name = expect(TokenKind::Identifier, "an annotation name");
		if (failed) {
			return false;
		}
		if (on_annotation) {
			on_annotation(name, p_place);
		}
		r_annotation.name = name.text;
		r_annotation.name_token = index(name);
		if (check(TokenKind::ParenOpen)) {
			Expr holder;
			call_arguments(holder);
			if (failed) {
				return false;
			}
			if (!holder.arg_names.empty()) {
				fail(name, "An annotation takes its arguments by position.");
				return false;
			}
			r_annotation.args = std::move(holder.args);
		}
		r_annotation.range = span(at_sign);
		return true;
	}

	// Before a statement only @warning_ignore, and the regions it can open
	// and close (modules/gdscript/gdscript_parser.cpp:2124-2134).
	void statement_annotation() {
		Annotation annotation;
		if (!this->annotation(annotation, AnnotationPlace::Statement)) {
			return;
		}
		const Token &name = tokens[annotation.name_token];
		const bool region = is_warning_region(annotation.name);
		if (!region && annotation.name != "warning_ignore") {
			fail(name, "A statement takes only @warning_ignore.");
			return;
		}
		warning_ignores.push_back(std::move(annotation));
		if (region) {
			end_of_statement();
		} else {
			match(TokenKind::Newline);
		}
	}

	// With `p_header`, the first member of the file's class, before which the
	// class's annotations end.
	void member(ClassDecl &r_class, bool p_header = false) {
		const uint32_t first = uint32_t(at);
		std::vector<Annotation> annotations;
		while (check(TokenKind::At)) {
			Annotation annotation;
			if (!this->annotation(annotation, p_header && at == first ? AnnotationPlace::Header : AnnotationPlace::Member)) {
				return;
			}
			const Token &name = tokens[annotation.name_token];
			if (is_group_annotation(annotation.name)) {
				// Stands alone, as in GDScript.
				r_class.groups.push_back({ std::move(annotation), r_class.members.size() });
				end_of_statement();
				return;
			}
			if (is_warning_region(annotation.name)) {
				warning_ignores.push_back(std::move(annotation));
				end_of_statement();
				return;
			}
			if (annotation.name == "warning_ignore") {
				warning_ignores.push_back(std::move(annotation));
				match(TokenKind::Newline);
				continue;
			}
			if (annotation.name == "readonly") {
				fail(name, "@readonly is only for interface properties.");
				return;
			}
			if (annotation.name == "abstract") {
				annotations.push_back(std::move(annotation));
				match(TokenKind::Newline);
				continue;
			}
			if (is_class_annotation(annotation.name)) {
				fail(name, "@" + annotation.name + (r_class.name.empty() ? " belongs to the class header, before the members." : " belongs to the file's class."));
				return;
			}
			// The checker knows the members of the @export family.
			if (annotation.name.rfind("export", 0) != 0 && !is_named(MEMBER_ANNOTATIONS, annotation.name)) {
				fail(name, "The annotation @" + annotation.name + " is not supported yet.");
				return;
			}
			annotations.push_back(std::move(annotation));
			match(TokenKind::Newline);
		}
		bool is_export = false;
		bool is_onready = false;
		for (const Annotation &annotation : annotations) {
			is_export = is_export || annotation.name.rfind("export", 0) == 0;
			is_onready = is_onready || annotation.name == "onready";
		}
		const bool is_pub = match_word("pub");
		const bool is_static = match(TokenKind::Static);
		const bool is_async = match_word("async");
		if (is_async && !check(TokenKind::Func)) {
			fail(peek(), "async must precede func.");
			return;
		}
		if (is_static && !check(TokenKind::Func) && !check(TokenKind::Var)) {
			fail(peek(), "Only variables and functions can be static.");
			return;
		}
		if (is_static && (is_export || is_onready)) {
			fail(peek(), std::string("@") + (is_onready ? "onready" : "export") + " cannot be applied to a static variable.");
			return;
		}

		for (const Annotation &annotation : annotations) {
			if ((annotation.name == "rpc" || annotation.name == "abstract") && !check(TokenKind::Func) && !(annotation.name == "abstract" && check(TokenKind::Class))) {
				fail(tokens[annotation.name_token], annotation.name == "rpc" ? "@rpc applies to functions." : "@abstract applies to classes and functions.");
				return;
			}
		}

		if (match(TokenKind::Class)) {
			for (const Annotation &annotation : annotations) {
				if (annotation.name != "abstract") {
					fail(tokens[annotation.name_token], "@" + annotation.name + " does not apply to classes.");
					return;
				}
			}
			r_class.classes.push_back(inner_class(is_pub, !annotations.empty(), first));
			return;
		}

		if (match(TokenKind::Var)) {
			VarDecl decl;
			const Token &name = declared_name("a variable name");
			decl.name = name.text;
			decl.name_token = index(name);
			// The engine sets an export by name, so it is pub unwritten (spec §4.2).
			decl.is_pub = is_pub || is_export;
			decl.is_export = is_export;
			decl.is_onready = is_onready;
			decl.is_late = std::any_of(annotations.begin(), annotations.end(), [](const Annotation &p_annotation) { return p_annotation.name == "late"; });
			decl.is_static = is_static;
			decl.annotations = std::move(annotations);
			// Without a type, the accessors may follow the colon, as in GDScript
			// (modules/gdscript/gdscript_parser.cpp:1249-1270).
			const bool untyped = check(TokenKind::Colon) && (peek(1).kind == TokenKind::Newline || is_word(peek(1), "set") || is_word(peek(1), "get"));
			if (!untyped && match(TokenKind::Colon)) {
				decl.infers_type = check(TokenKind::Equal);
				if (!decl.infers_type) {
					decl.declared_type = type_ref();
				}
			}
			if (match(TokenKind::Equal)) {
				decl.initializer = expression();
			}
			if (match(TokenKind::Colon)) {
				accessors(decl, r_class);
				decl.range = span(first);
			} else {
				decl.range = span(first);
				end_of_statement();
			}
			(is_static ? r_class.static_vars : r_class.members).push_back(std::move(decl));
			return;
		}

		const std::pair<bool, const char *> plain[] = { { check(TokenKind::Const), "A constant" }, { check_word("interface"), "An interface" }, { check_word("struct"), "A struct" }, { check(TokenKind::Enum), "An enum" }, { check(TokenKind::Signal), "A signal" } };
		for (const auto &[found, what] : plain) {
			if (found && (!annotations.empty() || is_static)) {
				advance();
				fail(peek(), std::string(what) + " takes no annotations and is not static.");
				return;
			}
		}

		if (match(TokenKind::Const)) {
			ConstDecl decl;
			const Token &name = declared_name("a constant name");
			decl.name = name.text;
			decl.name_token = index(name);
			decl.is_pub = is_pub;
			if (match(TokenKind::Colon) && !check(TokenKind::Equal)) {
				decl.declared_type = type_ref();
			}
			expect(TokenKind::Equal, "\"=\"");
			decl.initializer = expression();
			decl.range = span(first);
			end_of_statement();
			r_class.constants.push_back(std::move(decl));
			return;
		}

		if (match_word("interface")) {
			r_class.interfaces.push_back(interface(is_pub, first, r_class));
			return;
		}

		if (match_word("struct")) {
			r_class.structs.push_back(structure(is_pub, first, r_class));
			return;
		}

		if (match(TokenKind::Enum)) {
			r_class.enums.push_back(enumeration(is_pub, first));
			return;
		}

		if (match(TokenKind::Signal)) {
			SignalDecl decl;
			const Token &name = declared_name("a signal name");
			decl.name = name.text;
			decl.name_token = index(name);
			decl.is_pub = is_pub;
			// `signal died` has no arguments, as in GDScript.
			if (match(TokenKind::ParenOpen)) {
				decl.params = params(true);
			}
			decl.range = span(first);
			end_of_statement();
			r_class.signals.push_back(std::move(decl));
			return;
		}

		if (check(TokenKind::Func)) {
			bool is_abstract = false;
			bool is_rpc = false;
			for (const Annotation &annotation : annotations) {
				if (annotation.name != "rpc" && annotation.name != "abstract") {
					fail(peek(), "@" + annotation.name + " applies to variables.");
					return;
				}
				is_abstract = is_abstract || annotation.name == "abstract";
				is_rpc = is_rpc || annotation.name == "rpc";
			}
			advance();
			FuncDecl decl;
			const Token &name = declared_name("a function name");
			decl.name = name.text;
			decl.name_token = index(name);
			// Other peers call it by name, so it is pub unwritten (spec §4.2).
			decl.is_pub = is_pub || is_rpc;
			decl.is_static = is_static;
			decl.is_async = is_async;
			decl.annotations = std::move(annotations);
			decl.is_abstract = is_abstract;
			expect(TokenKind::ParenOpen, "\"(\"");
			decl.params = params();
			if (match(TokenKind::Arrow)) {
				decl.return_type_ref = type_ref();
			}
			// An abstract function has no colon and no body, as in GDScript
			// (modules/gdscript/gdscript_parser.cpp:1773-1774).
			if (is_abstract && !check(TokenKind::Colon)) {
				decl.has_body = false;
				decl.range = span(first);
				end_of_statement();
				r_class.functions.push_back(std::move(decl));
				return;
			}
			expect(TokenKind::Colon, "\":\"");
			decl.body = block();
			decl.range = span(first);
			r_class.functions.push_back(std::move(decl));
			return;
		}

		fail(peek(), std::string("Expected a declaration, found ") + token_name(peek().kind) + ".");
	}

public:
	// Where the lexer should take open brackets as closed before parsing
	// again, or NO_OFFSET.
	uint32_t reset = NO_OFFSET;
	std::function<void(const Token &, AnnotationPlace)> on_annotation;

	Parser(const SourceFile &p_file, std::vector<Diagnostic> &r_errors, bool p_unclosed, const std::vector<uint32_t> &p_resets) :
			file(p_file), tokens(p_file.tokens), errors(r_errors), unclosed(p_unclosed), resets(p_resets) {}

	// An expression that is the whole source.
	std::unique_ptr<Expr> single_expression() {
		auto expr = expression();
		match(TokenKind::Newline);
		if (!check(TokenKind::EndOfFile)) {
			fail(peek(), std::string("Expected the end of the expression, found ") + token_name(peek().kind) + ".");
		}
		return expr;
	}

	ClassDecl run(bool p_header_only) {
		ClassDecl result;
		bool has_class_name = false;
		bool has_extends = false;
		bool has_icon = false;
		bool seen_member = false;
		while (!check(TokenKind::EndOfFile)) {
			// Dedents balance indents; one that a block ending early left is skipped.
			if (match(TokenKind::Newline) || match(TokenKind::Dedent)) {
				continue;
			}
			if (check(TokenKind::Indent)) {
				if (p_header_only) {
					break;
				}
				result.functions.push_back(stray_function());
				continue;
			}
			// A string on a line of its own is a comment, as in GDScript
			// (modules/gdscript/gdscript_parser.cpp:798-806, 1182-1190).
			if (check(TokenKind::String)) {
				advance();
				if (!check(TokenKind::Newline) && !check(TokenKind::EndOfFile)) {
					fail(peek(), "Expected a line break after a comment string.");
				}
				continue;
			}
			// A region of ignored warnings also opens or closes in the header,
			// as in GDScript (modules/gdscript/gdscript_parser.cpp:741-743), and
			// @warning_ignore comes before it too (182, 719-722, 776).
			if (check(TokenKind::At) && (is_warning_region(peek(1).text) || (!seen_member && peek(1).text == "warning_ignore" && annotation_heads_class()))) {
				statement_annotation();
				continue;
			}
			// Class annotations open the header (spec §2.1, §2.3).
			if (!seen_member && check(TokenKind::At) && is_class_annotation(peek(1).text) && (peek(1).text != "abstract" || annotation_heads_class())) {
				advance();
				const Token &name = advance();
				if (name.text == "abstract") {
					if (result.is_abstract) {
						report(name, "The class already has @abstract.");
					}
					result.is_abstract = true;
					match(TokenKind::Newline);
					continue;
				}
				if (name.text == "owner" || name.text == "parent") {
					std::optional<TypeRef> &required = name.text == "owner" ? result.owner_ref : result.parent_ref;
					if (required) {
						fail(name, "The class already has @" + name.text + ".");
						continue;
					}
					expect(TokenKind::ParenOpen, "\"(\"");
					required = type_ref();
					expect(TokenKind::ParenClose, "\")\"");
					end_of_statement();
					continue;
				}
				// The editor's icon of the class, which the runtime reads from the
				// header. GDScript takes a string literal, and only once
				// (modules/gdscript/gdscript_parser.cpp:4422-4440, 4465-4473).
				if (name.text == "icon") {
					expect(TokenKind::ParenOpen, "\"(\"");
					const Token &path = expect(TokenKind::String, "the path to the icon");
					if (!failed && has_icon) {
						report(name, "The class already has @icon.");
					} else if (!failed && path.text.empty()) {
						report(path, "@icon takes the path to the icon.");
					} else if (!failed) {
						result.icon = path.text;
					}
					has_icon = true;
					expect(TokenKind::ParenClose, "\")\"");
					match(TokenKind::Newline);
					continue;
				}
				// The class may unload with its static variables when nothing
				// uses it (spec §4.8).
				if (name.text == "static_unload") {
					result.static_unload = true;
					match(TokenKind::Newline);
					continue;
				}
				if (result.is_tool) {
					report(name, "The class already has @tool.");
				}
				result.is_tool = true;
				match(TokenKind::Newline);
				continue;
			}
			// The class header comes before the members (spec §2.1).
			if ((check(TokenKind::ClassName) || check(TokenKind::Extends) || check_word("implements")) && seen_member) {
				fail(peek(), "\"" + peek().text + "\" belongs to the class header, before the members.");
				continue;
			}
			if (check(TokenKind::ClassName)) {
				const Token &keyword = advance();
				if (has_class_name) {
					fail(keyword, "The class already has a name.");
					continue;
				}
				const Token &name = declared_name("a class name");
				result.class_name = name.text;
				result.class_name_token = index(name);
				has_class_name = true;
				if (!check(TokenKind::Extends) && !check_word("implements")) {
					end_of_statement();
					continue;
				}
			}
			if (check(TokenKind::Extends) || check_word("implements")) {
				class_header(result, has_extends);
				end_of_statement();
				continue;
			}
			if (p_header_only) {
				break;
			}
			member(result, !seen_member);
			seen_member = true;
		}
		result.warning_ignores = std::move(warning_ignores);
		return result;
	}
};

} // namespace

std::vector<std::pair<std::string, bool>> annotation_names(AnnotationPlace p_place) {
	AnnotationNames names = WARNING_ANNOTATIONS;
	switch (p_place) {
		case AnnotationPlace::Header:
			names.insert(names.end(), CLASS_ANNOTATIONS.begin(), CLASS_ANNOTATIONS.end());
			[[fallthrough]];
		case AnnotationPlace::Member:
			names.insert(names.end(), MEMBER_ANNOTATIONS.begin(), MEMBER_ANNOTATIONS.end());
			names.insert(names.end(), GROUP_ANNOTATIONS.begin(), GROUP_ANNOTATIONS.end());
			break;
		case AnnotationPlace::Statement:
			break;
		case AnnotationPlace::Interface:
			return { { "readonly", false } };
	}
	return names;
}

namespace {

// Whether the error comes right after a string that spans lines, as one
// that lacks its closing quote goes on through the code after it; it then
// names the line the string starts on (spec §2.2).
bool after_lines_of_string(const SourceFile &p_file, Diagnostic &r_error) {
	const std::vector<Token> &tokens = p_file.tokens;
	const auto next = std::lower_bound(tokens.begin(), tokens.end(), r_error.begin, [](const Token &p_token, uint32_t p_at) { return p_token.offset < p_at; });
	if (next == tokens.begin()) {
		return false;
	}
	const Token &string = *std::prev(next);
	const bool literal = string.kind == TokenKind::String || string.kind == TokenKind::StringName || string.kind == TokenKind::NodePath;
	if (!literal || string.end() > r_error.begin || p_file.text.find('\n', string.offset) >= string.end()) {
		return false;
	}
	r_error.message += " The string before it starts on line " + std::to_string(p_file.position(string.offset).line) + ".";
	return true;
}

} // namespace

ClassDecl parse(std::string p_source, std::vector<Diagnostic> &r_errors, bool p_header_only, const std::function<void(const Token &, AnnotationPlace)> &p_on_annotation) {
	const auto file = std::make_shared<SourceFile>();
	file->text = std::move(p_source);
	std::vector<Diagnostic> lexed;
	const std::vector<uint32_t> unclosed = lex(*file, {}, {}, lexed);
	std::vector<uint32_t> resets;
	ClassDecl result;
	while (true) {
		std::vector<std::pair<uint32_t, uint32_t>> recovered;
		if (!unclosed.empty()) {
			lexed.clear();
			lex(*file, resets, unclosed, lexed, &recovered);
		}
		std::vector<Diagnostic> parsed;
		Parser parser(*file, parsed, !unclosed.empty(), resets);
		parser.on_annotation = p_on_annotation;
		result = parser.run(p_header_only);
		if (p_header_only) {
			return result;
		}
		if (parser.reset != NO_OFFSET) {
			resets.insert(std::upper_bound(resets.begin(), resets.end(), parser.reset), parser.reset);
			continue;
		}
		// One error for one cause: what the parser finds wrong inside a
		// bracket that is never closed, or on a line with an error of the
		// lexer, follows from that error. Right after a string that spans
		// lines, it follows from the string, as an unterminated one after
		// it on the line does.
		std::vector<int> lexed_lines;
		for (Diagnostic &error : lexed) {
			lexed_lines.push_back(file->position(error.begin).line);
			after_lines_of_string(*file, error);
		}
		r_errors.insert(r_errors.end(), lexed.begin(), lexed.end());
		for (Diagnostic &error : parsed) {
			const bool inside = std::any_of(recovered.begin(), recovered.end(), [&](const std::pair<uint32_t, uint32_t> &p_range) {
				return error.begin >= p_range.first && error.begin <= p_range.second;
			});
			const bool after_string = after_lines_of_string(*file, error);
			if (!inside && (after_string || std::find(lexed_lines.begin(), lexed_lines.end(), file->position(error.begin).line) == lexed_lines.end())) {
				r_errors.push_back(error);
			}
		}
		const auto set_source = [&](ClassDecl &r_class, const auto &p_self) -> void {
			r_class.source = file;
			for (std::unique_ptr<ClassDecl> &inner : r_class.classes) {
				p_self(*inner, p_self);
			}
		};
		set_source(result, set_source);
		return result;
	}
}

std::unique_ptr<Expr> parse_expression(const std::string &p_source, std::vector<Diagnostic> &r_errors) {
	const size_t errors = r_errors.size();
	const std::shared_ptr<const SourceFile> file = tokenize(p_source, r_errors);
	const std::vector<uint32_t> no_resets;
	std::unique_ptr<Expr> expr = Parser(*file, r_errors, false, no_resets).single_expression();
	return r_errors.size() == errors ? std::move(expr) : nullptr;
}

} // namespace petrichor::compiler
