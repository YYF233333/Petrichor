// Expressions, types and patterns: the PARSE-EXPR half of the parser
// (parser_internal.h). The grammar, its messages and its count of the levels of
// spec §2.7 are the old parser's (src/compiler/parser.cpp:325-944, 1164-1277);
// what differs is the shape of the tree (parser.h) and that one call of
// nested() parses every binary level of an expression in one frame.

#include "compiler/syntax/parser_internal.h"

#include <algorithm>
#include <array>
#include <optional>
#include <string>

namespace petrichor::compiler::syntax {

namespace {

using Done = TreeBuilder::Done;
using Marker = TreeBuilder::Marker;

constexpr uint8_t bit(uint8_t p_slot) {
	return uint8_t(1u << p_slot);
}

// How tightly the operators bind, loosest first, as in GDScript
// (modules/gdscript/gdscript_parser.h:1437-1450; ed1daf0). The bitwise
// operators bind tighter than comparisons, `in` and `not in` looser. NOT and
// SIGN are prefix only: they say where the operand of `not` and of a sign
// ends (old parser.cpp:478-496).
enum Precedence : uint8_t {
	NONE,
	OR,
	AND,
	NOT,
	CONTENT,
	COMPARISON,
	BIT_OR,
	BIT_XOR,
	BIT_AND,
	SHIFT,
	ADDITIVE,
	MULTIPLICATIVE,
	SIGN,
	POWER,
};
// The binary ones, which are at most the chains open in one frame.
constexpr size_t BINARY_PRECEDENCES = POWER - OR + 1 - 2;

// What one call of Grammar::nested() parses, one level deeper.
enum class Frame : uint8_t {
	Expression, // with `as` and the ternary (old expression())
	Condition, // a ternary's condition: without `as` (old conditional())
	NotOperand, // after `not` or `!` (old operators(NOT))
	SignOperand, // after `-`, `+` or `~` (old operators(SIGN))
	AwaitOperand, // after `await` (old awaited())
	Type,
	Pattern,
};

// The private state of the parser that this half shares with PARSE-STMT, as
// the two halves agreed on 12-18 (report of PARSE-EXPR): what the old parser
// kept in `depth`, `deepest`, `failed`, `inline_lambdas`, `block_end` and
// `block_end_stops` (parser.cpp:40-75), its comma(), and hold_report(), which
// keeps a report of nesting past the limit until a structure ends.
struct Inside {
	const uint32_t &level;
	uint32_t &deepest;
	bool &line_failed;
	uint32_t &inline_lambdas;
	TokenIndex &line_end;
	TokenIndex &block_end;
	uint32_t &block_end_stops;
	bool (Parser::*comma)();
	void (Parser::*hold_report)(uint32_t);
};

// Of a binary operator, which `p_after` follows, or NONE.
Precedence binary_precedence(TokenKind p_kind, TokenKind p_after) {
	switch (p_kind) {
		case TokenKind::Or:
		case TokenKind::PipePipe:
			return OR;
		case TokenKind::And:
		case TokenKind::AmpersandAmpersand:
			return AND;
		case TokenKind::In:
			return CONTENT;
		case TokenKind::Not:
			return p_after == TokenKind::In ? CONTENT : NONE;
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

// The token after the brackets that open at `p_token`, NO_TOKEN where they do
// not close on their logical line.
TokenIndex after_brackets(const TokenArray &p_tokens, TokenIndex p_token) {
	uint32_t open = 0;
	TokenIndex token = p_token;
	do {
		const TokenKind kind = p_tokens.kind(token);
		if (is_layout(kind)) {
			return NO_TOKEN;
		}
		open += is_opening(kind);
		open -= is_closing(kind);
		token = p_tokens.next_syntax(token);
	} while (open > 0);
	return token;
}

// Whether a function type begins here in two or more parentheses, all of which
// close right after it.
bool at_wrapped_function_type(const TokenArray &p_tokens, TokenIndex p_token) {
	return p_tokens.kind(p_tokens.next_syntax(p_token)) == TokenKind::ParenOpen && after_function_type(p_tokens, p_token) != NO_TOKEN;
}

class Grammar {
public:
	Grammar(Parser &r_parser, const Inside &p_inside) :
			p_(r_parser), in_(p_inside) {}

	Done nested(uint32_t p_levels, Frame p_frame, bool p_awaiting = false);
	Done expression() { return nested(1, Frame::Expression); }
	Done call_arguments();
	Done type_path(bool p_options);

private:
	// One level deeper (Parser::Level) with a chain measure of its own: a
	// link of a chain inside it counts from this level, and what the measure
	// reaches is kept for the chains around it (old Nested and Chain,
	// parser.cpp:79-127, whose resets of `deepest` all follow a Nested).
	class Nest {
	public:
		Nest(Grammar &r_grammar, uint32_t p_levels) :
				grammar_(r_grammar), guard_(r_grammar.p_, p_levels), saved_(r_grammar.in_.deepest) {
			r_grammar.in_.deepest = r_grammar.in_.level;
		}
		~Nest() { grammar_.in_.deepest = std::max(saved_, grammar_.in_.deepest); }
		Nest(const Nest &) = delete;
		Nest &operator=(const Nest &) = delete;
		bool too_deep() const { return guard_.too_deep(); }

	private:
		Grammar &grammar_;
		Parser::Level guard_;
		uint32_t saved_;
	};

	// The ternary chain of a frame: its value parts after the first, and the
	// level of the one being parsed.
	struct Ternary {
		Marker marker;
		bool open = false;
		uint32_t parts = 0;
		bool past = false; // a link passed the limit: the parts go on flat
		std::optional<Nest> part;
	};

	Done climb(Precedence p_min, bool p_ternary, bool p_cast, bool p_awaiting);
	Done ternary_link(Ternary &r_ternary, Done p_value, uint32_t p_frame);
	Done close_ternary(Ternary &r_ternary);
	Done operand(bool p_awaiting);
	Done prefixed(bool p_awaiting);
	Done awaited(bool p_awaiting);
	Done postfix(Done p_base, bool p_awaiting);
	void subscript(bool p_named);
	bool holds_types() const;
	Done primary();
	Done get_node();
	Done array_literal();
	Done dictionary_literal();
	Done lambda();
	Done type_body();
	void type_segment();
	void type_list();
	Done function_type();
	uint8_t questions();
	Done pattern_body();
	Done container_pattern();
	Done constructor_pattern(uint32_t p_names);
	uint32_t called_names() const;
	void rest_pattern(TokenKind p_closing);
	// `is T` or `is not T` after the node before it.
	Done type_test(Done p_operand);

	bool at_prefix() const;
	// Right after the block of a lambda, which ends the expression and the
	// statement it is in, as in GDScript (old parser.cpp:53-59).
	bool after_block() const { return p_.at() == in_.block_end; }
	// Where a production would take no token: a wrapper node opened here would
	// be empty, which only Missing nodes may be.
	bool nothing_to_take() const { return p_.line_failed() || p_.at_line_end() || after_block(); }
	bool link() { return p_.chain_link(in_.deepest); }
	void refuse();
	bool comma() { return (p_.*in_.comma)(); }

	Marker open() { return p_.builder().open(); }
	Done close(Marker p_marker, NodeKind p_kind, uint8_t p_slots = 0, uint8_t p_attrs = 0) { return p_.builder().close(p_marker, p_kind, p_slots, p_attrs); }
	Marker precede(Done p_done) { return p_.builder().precede(p_done); }
	Done leaf(NodeKind p_kind);
	Done fail_missing(const std::string &p_message);

	Parser &p_;
	Inside in_;
	// The last node parsed that a call may follow: a Name, a chain ending in a
	// MemberLink, or parentheses around one, by its event in the builder.
	uint32_t callable_ = Marker().event;
};

Done Grammar::nested(uint32_t p_levels, Frame p_frame, bool p_awaiting) {
	const Nest nest(*this, p_levels);
	if (nest.too_deep()) {
		return p_.skip_too_deep();
	}
	switch (p_frame) {
		case Frame::Expression:
			return climb(OR, true, true, false);
		case Frame::Condition:
			return climb(OR, true, false, false);
		case Frame::NotOperand:
			return climb(NOT, false, false, p_awaiting);
		case Frame::SignOperand:
			return climb(SIGN, false, false, p_awaiting);
		case Frame::AwaitOperand:
			if (at_prefix()) {
				return prefixed(true);
			}
			return p_.at_kind(TokenKind::Await) ? awaited(true) : postfix(primary(), true);
		case Frame::Type:
			return type_body();
		case Frame::Pattern:
			return pattern_body();
	}
	return p_.builder().missing();
}

// Past the limit a link would wrap what is parsed in one more node, and the
// tree would get deeper than MAX_TREE_DEPTH: the rest of the line is skipped
// instead, as the old parser skipped it (parser.cpp:140-147), and fail()
// reports nothing on a line that has failed. A link that only lengthens a
// chain (a list) adds no depth and goes on.
void Grammar::refuse() {
	in_.line_failed = true;
	p_.fail(p_.at(), std::string());
}

// The binary operators of the frame and, for an expression, the ternary and
// `as`, with an explicit stack where the old parser recursed into
// operators(level + 1) for each right operand (parser.cpp:555-583): each open
// chain holds the level and the measure of its current right operand.
Done Grammar::climb(Precedence p_min, bool p_ternary, bool p_cast, bool p_awaiting) {
	struct Chain {
		Marker marker;
		Precedence precedence = NONE;
		std::optional<Nest> operand;
	};
	std::array<Chain, BINARY_PRECEDENCES> chains;
	size_t count = 0;
	const auto close_chain = [&]() {
		Chain &chain = chains[--count];
		chain.operand.reset();
		return close(chain.marker, NodeKind::BinaryChain);
	};
	Ternary ternary;
	const uint32_t frame = in_.level;
	Done current = operand(p_awaiting);
	while (!after_block()) {
		const Precedence precedence = binary_precedence(p_.peek(), p_.peek(1));
		if (precedence != NONE && precedence >= p_min) {
			while (count > 0 && chains[count - 1].precedence > precedence) {
				current = close_chain();
			}
			const bool lengthens = count > 0 && chains[count - 1].precedence == precedence;
			if (lengthens) {
				chains[count - 1].operand.reset();
			}
			// `not in` was two nodes, `not (a in b)` (old parser.cpp:563-580).
			const bool negated = p_.at_kind(TokenKind::Not);
			bool fits = link();
			if (negated) {
				fits = link() && fits;
			}
			if (!lengthens) {
				if (!fits) {
					refuse();
					break;
				}
				chains[count].marker = precede(current);
				chains[count].precedence = precedence;
				count++;
			}
			Chain &chain = chains[count - 1];
			p_.advance();
			if (negated) {
				p_.advance();
			}
			chain.operand.emplace(*this, negated ? 2 : 1);
			current = chain.operand->too_deep() ? p_.skip_too_deep() : operand(p_awaiting);
			continue;
		}
		while (count > 0) {
			current = close_chain();
		}
		if (p_ternary && p_.at_kind(TokenKind::If)) {
			current = ternary_link(ternary, current, frame);
			continue;
		}
		// `as` binds loosest, then the ternary, as in GDScript
		// (gdscript_parser.h:1435-1436); the cast is then the first operand of
		// what follows, as `x as int == 1` is `(x as int) == 1`
		// (modules/gdscript/gdscript_parser.cpp:2793-2810; ed1daf0).
		if (p_cast && p_.at_kind(TokenKind::As)) {
			if (ternary.open) {
				current = close_ternary(ternary);
			}
			if (!link()) {
				refuse();
				break;
			}
			const Marker cast = precede(current);
			p_.advance();
			nested(1, Frame::Type);
			current = close(cast, NodeKind::Cast, bit(slot::Typed::Operand) | bit(slot::Typed::Type));
			continue;
		}
		// An `is` after any other operand is taken with it.
		if (p_cast && p_.at_kind(TokenKind::Is)) {
			if (!link()) {
				refuse();
				break;
			}
			current = type_test(current);
			continue;
		}
		break;
	}
	while (count > 0) {
		current = close_chain();
	}
	if (ternary.open) {
		current = close_ternary(ternary);
	}
	return current;
}

// `v if c else w`: the chain so far is the value, and `w` may go on with
// another `if`. In the old tree each part after an `else` was a ternary of
// its own inside the one before (spec §2.7), so the condition and the value
// of the k-th link are k levels deeper than the first value, until a link
// passes the limit; then the chain, which is a list here, goes on flat, and
// the report of the limit holds for all of it: the old parser skipped the
// rest of the line (parser.cpp:131-147), so it reported nothing more there.
Done Grammar::ternary_link(Ternary &r_ternary, Done p_value, uint32_t p_frame) {
	const bool fits = link();
	if (!fits) {
		(p_.*in_.hold_report)(p_frame);
	}
	if (!r_ternary.open) {
		if (!fits) {
			refuse();
			return p_value;
		}
		r_ternary.marker = precede(p_value);
		r_ternary.open = true;
	}
	r_ternary.past = r_ternary.past || !fits;
	r_ternary.part.reset();
	p_.advance();
	const uint32_t levels = r_ternary.past ? 1 : r_ternary.parts + 1;
	nested(levels, Frame::Condition);
	if (!p_.expect(TokenKind::Else, "\"else\"")) {
		return p_.builder().missing();
	}
	r_ternary.parts++;
	r_ternary.part.emplace(*this, levels);
	return r_ternary.part->too_deep() ? p_.skip_too_deep() : operand(false);
}

Done Grammar::close_ternary(Ternary &r_ternary) {
	r_ternary.part.reset();
	r_ternary.open = false;
	r_ternary.parts = 0;
	r_ternary.past = false;
	return close(r_ternary.marker, NodeKind::TernaryChain);
}

// A prefix operator with what it takes, or a value with its calls, members,
// subscripts and `?`, then `is` tests, which bind tighter than any binary
// operator (old parser.cpp:555-560, 634-648; gdscript_parser.h:1451).
Done Grammar::operand(bool p_awaiting) {
	if (at_prefix()) {
		return prefixed(p_awaiting);
	}
	Done current = p_.at_kind(TokenKind::Await) ? awaited(p_awaiting) : postfix(primary(), p_awaiting);
	while (!after_block() && p_.at_kind(TokenKind::Is)) {
		if (!link()) {
			refuse();
			break;
		}
		current = type_test(current);
	}
	return current;
}

Done Grammar::type_test(Done p_operand) {
	const Marker test = precede(p_operand);
	p_.advance();
	const uint8_t attrs = p_.match(TokenKind::Not) ? attr::NEGATED : 0;
	nested(1, Frame::Type);
	return close(test, NodeKind::TypeTest, bit(slot::Typed::Operand) | bit(slot::Typed::Type), attrs);
}

// GDScript takes a prefix operator wherever an operand starts, and the
// operator takes what follows by its own precedence: `not` up to an `and`, an
// `or` or a ternary, a sign and `~` up to a `**`, so `a == not b == c` is
// `a == (not (b == c))` (modules/gdscript/gdscript_parser.cpp:2799-2810,
// 2948-2990; 6b1d992). `!` stays `!` in the tree.
Done Grammar::prefixed(bool p_awaiting) {
	const Marker unary = open();
	const bool logical = p_.at_kind(TokenKind::Not) || p_.at_kind(TokenKind::Bang);
	p_.advance();
	nested(1, logical ? Frame::NotOperand : Frame::SignOperand, p_awaiting);
	return close(unary, NodeKind::Unary, bit(slot::Single::Value));
}

// `await` takes a prefix operator with what it takes, or a value with its
// calls, members and subscripts; a `**` or an `is` after that applies to what
// it gives (modules/gdscript/gdscript_parser.cpp:3226-3240; 6b1d992). Outside
// brackets `?` ends its operand, so `await f()?` is `(await f())?` (spec
// §8.2), unless an `await` around it takes the `?` instead.
Done Grammar::awaited(bool p_awaiting) {
	const Marker node = open();
	p_.advance();
	nested(1, Frame::AwaitOperand, true);
	const Done done = close(node, NodeKind::Await, bit(slot::Single::Value));
	return p_awaiting ? done : postfix(done, false);
}

// A call takes the place of the name or member it calls (old
// parser.cpp:680-730): it follows only a Name or a MemberLink, brackets after
// one, which may hold type arguments, or parentheses around one, so `(int)(x)`
// is `int(x)` as in GDScript, while `f()()` and `a[0][1](x)` are not calls. A
// call does not put the chain a level deeper.
Done Grammar::postfix(Done p_base, bool p_awaiting) {
	bool callable = p_base.kind == NodeKind::Name || p_base.event == callable_;
	// Brackets right after a name may hold its type arguments (spec 01 §1.4.2).
	bool named = p_base.kind == NodeKind::Name;
	Marker chain;
	bool chained = false;
	while (!after_block()) {
		const TokenKind kind = p_.peek();
		const bool call = kind == TokenKind::ParenOpen && callable;
		if (kind == TokenKind::ParenOpen && !call) {
			p_.fail(p_.at(), "\"(\" calls only a name, a member or what has type arguments; a function value is called with .call(...).");
			break;
		}
		if (!call && kind != TokenKind::Period && kind != TokenKind::BracketOpen && (kind != TokenKind::Question || p_awaiting)) {
			break;
		}
		const bool fits = call || link();
		if (!chained) {
			if (!fits) {
				refuse();
				break;
			}
			chain = precede(p_base);
			chained = true;
		}
		if (call) {
			call_arguments();
		} else if (kind == TokenKind::Period) {
			const Marker member = open();
			p_.advance();
			// A keyword names a member too, as in GDScript, such as or() of T?
			// (modules/gdscript/gdscript_parser.cpp:3417-3419; ed1daf0).
			p_.expect_name("a member name", true);
			close(member, NodeKind::MemberLink);
		} else if (kind == TokenKind::BracketOpen) {
			subscript(named);
		} else {
			leaf(NodeKind::TryLink);
		}
		callable = kind == TokenKind::Period || (kind == TokenKind::BracketOpen && named);
		named = kind == TokenKind::Period;
	}
	const Done done = chained ? close(chain, NodeKind::PostfixChain) : p_base;
	if (callable) {
		callable_ = done.event;
	}
	return done;
}

void Grammar::subscript(bool p_named) {
	const Marker node = open();
	const bool types = p_named && holds_types();
	p_.advance();
	if (types) {
		type_list();
		close(node, NodeKind::TypeArgsLink);
		return;
	}
	expression();
	p_.expect(TokenKind::BracketClose, "\"]\"");
	close(node, NodeKind::SubscriptLink, bit(slot::Single::Value));
}

// Whether the brackets that open at the cursor, after a name, can only hold
// types: several items, a comma after the last, or a function type (spec 01
// §1.4.2).
bool Grammar::holds_types() const {
	const TokenArray &tokens = p_.tokens();
	if (at_function_type(tokens, tokens.next_syntax(p_.at()))) {
		return true;
	}
	uint32_t open = 0;
	for (TokenIndex token = p_.at(); !is_layout(tokens.kind(token)); token = tokens.next_syntax(token)) {
		const TokenKind kind = tokens.kind(token);
		if (is_opening(kind)) {
			open++;
		} else if (is_closing(kind) && --open == 0) {
			return false;
		} else if (kind == TokenKind::Comma && open == 1) {
			return true;
		}
	}
	return false;
}

Done Grammar::call_arguments() {
	const Marker call = open();
	p_.expect(TokenKind::ParenOpen, "\"(\"");
	bool by_name = false;
	while (!p_.line_failed() && !p_.at_kind(TokenKind::ParenClose)) {
		if (p_.at_kind(TokenKind::Identifier) && p_.peek(1) == TokenKind::Equal) {
			const Marker named = open();
			p_.advance();
			p_.advance();
			expression();
			close(named, NodeKind::NamedArg, bit(slot::Single::Value));
			by_name = true;
		} else {
			if (by_name) {
				p_.report(p_.at(), "An argument without a name comes before the named ones.", code::PARAM_ORDER);
			}
			expression();
		}
		if (!comma()) {
			break;
		}
	}
	p_.expect(TokenKind::ParenClose, "\")\"");
	return close(call, NodeKind::CallLink);
}

Done Grammar::primary() {
	if (p_.line_failed()) {
		return p_.builder().missing();
	}
	switch (p_.peek()) {
		case TokenKind::Int:
		case TokenKind::Float:
		case TokenKind::String:
		case TokenKind::StringName:
		case TokenKind::NodePath:
		case TokenKind::True:
		case TokenKind::False:
		case TokenKind::Null:
			return leaf(NodeKind::Literal);
		case TokenKind::Identifier:
			if (p_.at_word("None")) {
				return leaf(NodeKind::Literal);
			}
			if (p_.at_word("async") && p_.peek(1) == TokenKind::Func) {
				return lambda();
			}
			return leaf(NodeKind::Name);
		case TokenKind::Super: {
			// `super(...)` or `super.m(...)`, either with type arguments.
			const TokenArray &tokens = p_.tokens();
			TokenIndex call = tokens.next_syntax(p_.at());
			if (tokens.kind(call) == TokenKind::Period && is_name_like(tokens.kind(tokens.next_syntax(call)))) {
				call = tokens.next_syntax(tokens.next_syntax(call));
			}
			if (tokens.kind(call) == TokenKind::BracketOpen) {
				call = after_brackets(tokens, call);
			}
			const Done name = leaf(NodeKind::Name);
			if (call != NO_TOKEN && tokens.kind(call) != TokenKind::ParenOpen && tokens.kind(call) != TokenKind::Period) {
				p_.report(call, std::string("Expected \"(\", as super only calls a method, found ") + token_name(tokens.kind(call)) + ".");
			}
			return name;
		}
		case TokenKind::Self:
			return leaf(NodeKind::SelfExpr);
		case TokenKind::Dollar:
		case TokenKind::Percent:
			return get_node();
		case TokenKind::BracketOpen:
			return array_literal();
		case TokenKind::BraceOpen:
			return dictionary_literal();
		case TokenKind::Func:
			return lambda();
		case TokenKind::ParenOpen: {
			const Marker paren = open();
			if (at_function_type(p_.tokens(), p_.tokens().next_syntax(p_.at())) || at_wrapped_function_type(p_.tokens(), p_.at())) {
				// `(func(int) -> bool)?` or `((func()))`, with every `?` after it.
				nested(1, Frame::Type);
				return close(paren, NodeKind::TypeOperand, bit(slot::Single::Value));
			}
			p_.advance();
			const Done inner = expression();
			p_.expect(TokenKind::ParenClose, "\")\"");
			const Done done = close(paren, NodeKind::Paren, bit(slot::Single::Value));
			if (inner.event == callable_) {
				callable_ = done.event;
			}
			return done;
		}
		case TokenKind::Ellipsis:
			// Spread arguments wait for a later version (spec §4.6, §14.2).
			return fail_missing("Arguments cannot be spread with \"...\"; to pass those of an Array, use callv().");
		default:
			return fail_missing(std::string("Expected an expression, found ") + token_name(p_.peek()) + ".");
	}
}

// `$Head/Camera`, `$"../Level"`, `%Name` or `$%Name/Child` (spec §7.1), with
// any whitespace between the parts.
Done Grammar::get_node() {
	const Marker node = open();
	bool complete = false;
	const TokenIndex last = node_path_last(p_.tokens(), p_.at(), complete);
	TokenKind taken = p_.peek();
	while (p_.at() <= last && !p_.at_line_end()) {
		taken = p_.peek();
		p_.advance();
	}
	const Done done = close(node, NodeKind::GetNode);
	if (!complete || p_.at() <= last) {
		p_.fail(p_.at(), std::string("Expected a node path after ") + token_name(taken) + ", found " + token_name(p_.peek()) + ".");
	}
	return done;
}

Done Grammar::array_literal() {
	const Marker array = open();
	p_.advance();
	while (!p_.line_failed() && !p_.at_kind(TokenKind::BracketClose)) {
		expression();
		if (!comma()) {
			break;
		}
	}
	p_.expect(TokenKind::BracketClose, "\"]\"");
	return close(array, NodeKind::ArrayLiteral);
}

// `{k: v}`, or `{name = v}` and `{"name" = v}`, one style per literal (spec 01
// §1.4.2).
Done Grammar::dictionary_literal() {
	const Marker dictionary = open();
	p_.advance();
	bool first = true;
	bool lua_style = false;
	while (!p_.line_failed() && !p_.at_kind(TokenKind::BraceClose)) {
		if (nothing_to_take()) {
			expression();
			break;
		}
		const TokenIndex start = p_.at();
		const Marker entry = open();
		const bool named = (p_.at_kind(TokenKind::Identifier) || p_.at_kind(TokenKind::String)) && p_.peek(1) == TokenKind::Equal;
		if (named) {
			p_.advance();
		} else {
			expression();
		}
		const bool lua = p_.at_kind(TokenKind::Equal);
		if (!first && lua != lua_style) {
			p_.fail(p_.at(), "A dictionary is written with \":\" or \"=\" after every key, not both.", code::DICT_STYLE);
		} else if (lua && !named) {
			p_.fail(start, "A key written with \"=\" is a name or a string, as in { key = value }.");
		} else if (lua) {
			p_.advance();
		} else {
			p_.expect(TokenKind::Colon, "\":\" or \"=\" after the key");
		}
		first = false;
		lua_style = lua;
		expression();
		if (named) {
			close(entry, NodeKind::NamedEntry, bit(slot::Single::Value));
		} else {
			close(entry, NodeKind::DictEntry, bit(slot::Entry::Key) | bit(slot::Entry::Value));
		}
		if (!comma()) {
			break;
		}
	}
	p_.expect(TokenKind::BraceClose, "\"}\"");
	return close(dictionary, NodeKind::DictLiteral);
}

// `[async] func [name](params) [-> T]: body`, the name and the return type
// optional (spec 01 §1.2 item 4). The body is an indented block, or statements
// to the end of the line, or up to the comma or bracket that ends the
// expression the lambda is in; an indented one ends the expression and the
// statement around it.
Done Grammar::lambda() {
	const Marker node = open();
	uint8_t attrs = 0;
	if (p_.at_word("async")) {
		p_.advance();
		attrs |= attr::ASYNC;
	}
	p_.expect(TokenKind::Func, "\"func\"");
	if (p_.at_kind(TokenKind::Identifier)) {
		p_.expect_name("a function name");
	}
	uint8_t slots = bit(slot::Func::Params) | bit(slot::Func::Body);
	p_.check_optional(p_.params(), true);
	if (p_.match(TokenKind::Arrow)) {
		nested(1, Frame::Type);
		slots |= bit(slot::Func::Return);
	}
	if (p_.expect(TokenKind::Colon, "\":\"") && !p_.line_failed()) {
		const bool indented = p_.at_kind(TokenKind::Newline);
		const uint32_t was_inline = in_.inline_lambdas;
		const TokenIndex was_end = in_.line_end;
		in_.inline_lambdas = indented ? 0 : was_inline + 1;
		in_.line_end = indented ? NO_TOKEN : p_.end_of_line_body(p_.at());
		p_.function_body();
		in_.inline_lambdas = was_inline;
		in_.line_end = was_end;
		if (indented) {
			in_.block_end = p_.at();
			in_.block_end_stops = 0;
		}
	} else {
		p_.builder().missing();
	}
	return close(node, NodeKind::Lambda, slots, attrs);
}

Done Grammar::type_body() {
	if (p_.at_kind(TokenKind::ParenOpen)) {
		// `(func(Enemy) -> bool)?`, where ? would otherwise belong to the
		// return type (spec §2.4).
		const Marker paren = open();
		p_.advance();
		nested(1, Frame::Type);
		p_.expect(TokenKind::ParenClose, "\")\"");
		const uint8_t options = questions();
		return close(paren, NodeKind::ParenType, bit(slot::Single::Value), options);
	}
	if (p_.at_kind(TokenKind::Func) || (p_.at_word("async") && p_.peek(1) == TokenKind::Func)) {
		return function_type();
	}
	if (!p_.at_kind(TokenKind::Identifier)) {
		return fail_missing(std::string("Expected a type name, found ") + token_name(p_.peek()) + ".");
	}
	return type_path(true);
}

// `Cache[int, String].Entry`, each segment with its arguments (spec 01
// §1.4.1), the `?`s after it only where `p_options`.
Done Grammar::type_path(bool p_options) {
	const Marker path = open();
	type_segment();
	while (p_.match(TokenKind::Period)) {
		if (!is_name_like(p_.peek())) {
			fail_missing(std::string("Expected a type name, found ") + token_name(p_.peek()) + ".");
			break;
		}
		type_segment();
	}
	return close(path, NodeKind::TypeName, 0, p_options ? questions() : 0);
}

void Grammar::type_segment() {
	const Marker segment = open();
	p_.advance();
	if (p_.match(TokenKind::BracketOpen)) {
		type_list();
	}
	close(segment, NodeKind::TypeSegment);
}

// The types after a `[` and the bracket that closes them; a comma may follow
// the last.
void Grammar::type_list() {
	do {
		nested(1, Frame::Type);
	} while (comma() && !p_.at_kind(TokenKind::BracketClose));
	p_.expect(TokenKind::BracketClose, "\"]\"");
}

// `[async] func(T, U = ..., ...V) -> R` (spec 01 §1.4.1 items 3 and 4): only
// the last parameters may be left out, and `...V` comes after them.
Done Grammar::function_type() {
	const Marker function = open();
	uint8_t attrs = 0;
	if (p_.at_word("async")) {
		p_.advance();
		attrs = attr::ASYNC;
	}
	p_.advance();
	if (p_.at_kind(TokenKind::ParenOpen)) {
		const Marker params = open();
		p_.advance();
		bool elided = false;
		bool after_rest = false;
		while (!p_.line_failed() && !p_.at_kind(TokenKind::ParenClose)) {
			if (nothing_to_take()) {
				nested(1, Frame::Type);
				break;
			}
			const TokenIndex first = p_.at();
			const Marker param = open();
			if (after_rest) {
				p_.report(first, "The rest parameter must be the last.", code::PARAM_ORDER);
			}
			after_rest = p_.match(TokenKind::Ellipsis);
			nested(1, Frame::Type);
			uint8_t param_attrs = after_rest ? attr::REST : 0;
			if (after_rest) {
				if (p_.at_kind(TokenKind::Equal)) {
					p_.report(p_.at(), "The rest parameter cannot have a default value.", code::MISPLACED);
					const Marker value = open();
					p_.advance();
					p_.match(TokenKind::Ellipsis);
					close(value, NodeKind::Error);
				}
			} else if (p_.match(TokenKind::Equal)) {
				if (p_.expect(TokenKind::Ellipsis, "\"...\", as a function type has no default values")) {
					param_attrs = attr::ELIDED;
				}
				elided = true;
			} else if (elided) {
				p_.report(first, "Only the last parameters of a function type may be left out; write this one as `T = ...` too.", code::PARAM_ORDER);
			}
			close(param, NodeKind::FuncTypeParam, bit(slot::Single::Value), param_attrs);
			if (!comma()) {
				break;
			}
		}
		p_.expect(TokenKind::ParenClose, "\")\"");
		close(params, NodeKind::List);
	} else {
		p_.builder().missing();
		p_.expect(TokenKind::ParenOpen, "\"(\"");
	}
	uint8_t slots = bit(slot::FuncType::Params);
	if (p_.match(TokenKind::Arrow)) {
		nested(1, Frame::Type);
		slots |= bit(slot::FuncType::Return);
	} else if (p_.at_kind(TokenKind::Question)) {
		p_.fail(p_.at(), "A function type that may be None is written in parentheses, as (func(int))?.");
	}
	return close(function, NodeKind::FuncType, slots, attrs);
}

// The ?s after a type: T? or the nested T?? (spec §3.4), as many as the
// attribute byte holds (cst.h).
uint8_t Grammar::questions() {
	uint32_t count = 0;
	while (p_.at_kind(TokenKind::Question)) {
		if (count == 255) {
			p_.report(p_.at(), "A type takes at most 255 \"?\".");
		}
		p_.advance();
		count++;
	}
	return uint8_t(std::min<uint32_t>(count, 255));
}

// A pattern of `match` (spec §5.6).
Done Grammar::pattern_body() {
	if (p_.at_word("_")) {
		return leaf(NodeKind::WildcardPattern);
	}
	if (p_.at_kind(TokenKind::Var)) {
		const Marker bind = open();
		p_.advance();
		p_.expect_name("a variable name");
		return close(bind, NodeKind::BindPattern);
	}
	if (p_.at_kind(TokenKind::BracketOpen) || p_.at_kind(TokenKind::BraceOpen)) {
		return container_pattern();
	}
	if (const uint32_t names = called_names()) {
		return constructor_pattern(names);
	}
	// A value pattern's expression is a level deeper than the pattern.
	if (nothing_to_take()) {
		return expression();
	}
	const Marker value = open();
	expression();
	return close(value, NodeKind::ValuePattern, bit(slot::Single::Value));
}

Done Grammar::container_pattern() {
	const bool array = p_.at_kind(TokenKind::BracketOpen);
	const TokenKind closing = array ? TokenKind::BracketClose : TokenKind::BraceClose;
	const Marker container = open();
	p_.advance();
	while (!p_.line_failed() && !p_.at_kind(closing)) {
		if (p_.at_kind(TokenKind::PeriodPeriod)) {
			rest_pattern(closing);
		} else if (array) {
			nested(1, Frame::Pattern);
		} else if (nothing_to_take()) {
			expression();
			break;
		} else {
			const Marker entry = open();
			expression();
			uint8_t slots = bit(slot::Entry::Key);
			if (p_.match(TokenKind::Colon)) {
				nested(1, Frame::Pattern);
				slots |= bit(slot::Entry::Value);
			}
			close(entry, NodeKind::DictPatternEntry, slots);
		}
		if (!p_.match(TokenKind::Comma)) {
			break;
		}
	}
	p_.expect(closing, array ? "\"]\"" : "\"}\"");
	return close(container, array ? NodeKind::ArrayPattern : NodeKind::DictPattern);
}

// `A.B(...)`, a constructor or a call, which the checker tells apart. The
// callee is a level deeper, and each `.` in it a link.
Done Grammar::constructor_pattern(uint32_t p_names) {
	Marker pattern;
	{
		const Nest callee(*this, 1);
		if (callee.too_deep()) {
			return p_.skip_too_deep();
		}
		pattern = open();
		for (uint32_t i = 1; i < p_names; i++) {
			link();
		}
		type_path(false);
	}
	const uint8_t slots = bit(slot::Constructor::Type) | bit(slot::Constructor::Parts);
	if (!p_.at_kind(TokenKind::ParenOpen)) {
		// An error in the type arguments took the rest of the line.
		p_.builder().missing();
		return close(pattern, NodeKind::ConstructorPattern, slots);
	}
	const Marker parts = open();
	p_.advance();
	while (!p_.line_failed() && !p_.at_kind(TokenKind::ParenClose)) {
		if (p_.at_kind(TokenKind::PeriodPeriod)) {
			rest_pattern(TokenKind::ParenClose);
		} else if (p_.at_kind(TokenKind::Identifier) && p_.peek(1) == TokenKind::Equal) {
			const Marker field = open();
			p_.advance();
			p_.advance();
			nested(1, Frame::Pattern);
			close(field, NodeKind::FieldPattern, bit(slot::Single::Value));
		} else {
			nested(1, Frame::Pattern);
		}
		if (!p_.match(TokenKind::Comma)) {
			break;
		}
	}
	p_.expect(TokenKind::ParenClose, "\")\"");
	close(parts, NodeKind::List);
	return close(pattern, NodeKind::ConstructorPattern, slots);
}

// How many names `A.B[T].C(...)` has before its parenthesis, or 0 if it is not
// one, or if the call is only the first operand of an expression.
uint32_t Grammar::called_names() const {
	const TokenArray &tokens = p_.tokens();
	if (!p_.at_kind(TokenKind::Identifier)) {
		return 0;
	}
	const TokenIndex end = after_type_path(tokens, p_.at());
	if (end == NO_TOKEN || tokens.kind(end) != TokenKind::ParenOpen) {
		return 0;
	}
	const TokenIndex after = after_brackets(tokens, end);
	if (after != NO_TOKEN) {
		const TokenKind next = tokens.kind(after);
		if (next == TokenKind::Period || next == TokenKind::BracketOpen || next == TokenKind::Question || next == TokenKind::Is || next == TokenKind::As || next == TokenKind::If || (next != TokenKind::EndOfFile && binary_precedence(next, tokens.kind(tokens.next_syntax(after))) != NONE)) {
			return 0;
		}
	}
	uint32_t names = 1;
	uint32_t open = 0;
	for (TokenIndex token = p_.at(); token < end; token++) {
		const TokenKind kind = tokens.kind(token);
		open += is_opening(kind);
		open -= is_closing(kind);
		names += open == 0 && kind == TokenKind::Period;
	}
	return names;
}

// `..`, which only ends the parts that `p_closing` closes (spec 01 §1.6);
// where parts follow it, an Error node.
void Grammar::rest_pattern(TokenKind p_closing) {
	const bool last = p_.peek(1) != TokenKind::Comma || p_.peek(2) == p_closing;
	if (!last) {
		p_.report(p_.at(), std::string("`..` ends ") + (p_closing == TokenKind::BracketClose ? "an array" : (p_closing == TokenKind::BraceClose ? "a dictionary" : "a constructor")) + " pattern.", code::REST_PLACE);
	}
	leaf(last ? NodeKind::RestPattern : NodeKind::Error);
}

bool Grammar::at_prefix() const {
	switch (p_.peek()) {
		case TokenKind::Not:
		case TokenKind::Bang:
		case TokenKind::Minus:
		case TokenKind::Plus:
		case TokenKind::Tilde:
			return true;
		default:
			return false;
	}
}

Done Grammar::leaf(NodeKind p_kind) {
	const Marker node = open();
	p_.advance();
	return close(node, p_kind);
}

// A required part the source lacks, at the token that should have begun it,
// which the error then skips with the rest of the line.
Done Grammar::fail_missing(const std::string &p_message) {
	const Done missing = p_.builder().missing();
	p_.fail(p_.at(), p_message);
	return missing;
}

} // namespace

bool Parser::run_expression() {
	const TreeBuilder::Marker file = builder_.open();
	expression();
	match(TokenKind::Newline);
	if (!at_kind(TokenKind::EndOfFile)) {
		fail(at(), std::string("Expected the end of the expression, found ") + token_name(peek()) + ".");
		// Lines after the one that failed.
		if (!at_kind(TokenKind::EndOfFile)) {
			const TreeBuilder::Marker rest = builder_.open();
			while (!at_kind(TokenKind::EndOfFile)) {
				advance();
			}
			builder_.close(rest, NodeKind::Error);
		}
	}
	builder_.consume_until(tokens().size());
	builder_.close(file, NodeKind::File);
	return !stopped();
}

TreeBuilder::Done Parser::expression() {
	return Grammar(*this, { level_, deepest_, line_failed_, inline_lambdas_, line_end_, block_end_, block_end_stops_, &Parser::comma, &Parser::hold_report }).expression();
}

TreeBuilder::Done Parser::expression_or_target() {
	return expression();
}

TreeBuilder::Done Parser::annotation_argument() {
	if (!at_function_type(tokens(), cursor_)) {
		return expression();
	}
	const TreeBuilder::Marker operand = builder_.open();
	type();
	return builder_.close(operand, NodeKind::TypeOperand, bit(slot::Single::Value));
}

TreeBuilder::Done Parser::type() {
	return Grammar(*this, { level_, deepest_, line_failed_, inline_lambdas_, line_end_, block_end_, block_end_stops_, &Parser::comma, &Parser::hold_report }).nested(1, Frame::Type);
}

TreeBuilder::Done Parser::type_path() {
	return Grammar(*this, { level_, deepest_, line_failed_, inline_lambdas_, line_end_, block_end_, block_end_stops_, &Parser::comma, &Parser::hold_report }).type_path(false);
}

TokenIndex after_type_path(const TokenArray &p_tokens, TokenIndex p_token) {
	TokenIndex token = p_tokens.next_syntax(p_token);
	while (true) {
		if (p_tokens.kind(token) == TokenKind::BracketOpen) {
			token = after_brackets(p_tokens, token);
			if (token == NO_TOKEN) {
				return NO_TOKEN;
			}
		}
		if (p_tokens.kind(token) != TokenKind::Period || !is_name_like(p_tokens.kind(p_tokens.next_syntax(token)))) {
			return token;
		}
		token = p_tokens.next_syntax(p_tokens.next_syntax(token));
	}
}

// The token after a type at `p_token` that is a function type, perhaps in
// parentheses, or NO_TOKEN. What its own brackets hold is not looked at.
TokenIndex after_function_type(const TokenArray &p_tokens, TokenIndex p_token) {
	TokenIndex token = p_token;
	uint32_t parens = 0;
	bool function = false;
	// Each turn is a function type, which the one before gives.
	while (true) {
		for (; p_tokens.kind(token) == TokenKind::ParenOpen; token = p_tokens.next_syntax(token)) {
			parens++;
		}
		if (p_tokens.is_word(token, "async")) {
			token = p_tokens.next_syntax(token);
		}
		if (p_tokens.kind(token) != TokenKind::Func || p_tokens.kind(p_tokens.next_syntax(token)) != TokenKind::ParenOpen) {
			break;
		}
		function = true;
		token = after_brackets(p_tokens, p_tokens.next_syntax(token));
		if (token == NO_TOKEN || p_tokens.kind(token) != TokenKind::Arrow) {
			break;
		}
		token = p_tokens.next_syntax(token);
	}
	const auto options = [&]() {
		while (token != NO_TOKEN && p_tokens.kind(token) == TokenKind::Question) {
			token = p_tokens.next_syntax(token);
		}
	};
	if (!function || token == NO_TOKEN) {
		return NO_TOKEN;
	}
	if (p_tokens.kind(token) == TokenKind::Identifier) {
		token = after_type_path(p_tokens, token);
		options();
	}
	for (; parens > 0 && token != NO_TOKEN; parens--) {
		if (p_tokens.kind(token) != TokenKind::ParenClose) {
			return NO_TOKEN;
		}
		token = p_tokens.next_syntax(token);
		options();
	}
	return token;
}

bool at_function_type(const TokenArray &p_tokens, TokenIndex p_token) {
	if (p_tokens.kind(p_token) == TokenKind::ParenOpen) {
		return false;
	}
	const TokenIndex after = after_function_type(p_tokens, p_token);
	// Before anything else a colon is missing.
	return after != NO_TOKEN && (is_closing(p_tokens.kind(after)) || p_tokens.kind(after) == TokenKind::Comma || p_tokens.kind(after) == TokenKind::Question);
}

TreeBuilder::Done Parser::pattern() {
	return Grammar(*this, { level_, deepest_, line_failed_, inline_lambdas_, line_end_, block_end_, block_end_stops_, &Parser::comma, &Parser::hold_report }).nested(1, Frame::Pattern);
}

TreeBuilder::Done Parser::call_arguments() {
	return Grammar(*this, { level_, deepest_, line_failed_, inline_lambdas_, line_end_, block_end_, block_end_stops_, &Parser::comma, &Parser::hold_report }).call_arguments();
}

} // namespace petrichor::compiler::syntax
