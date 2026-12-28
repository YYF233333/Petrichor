#pragma once

#include "compiler/base/diagnostic.h"
#include "compiler/syntax/cst.h"
#include "compiler/syntax/lexer.h"
#include "compiler/syntax/lines.h"
#include "compiler/syntax/parser.h"
#include "compiler/syntax/token.h"
#include "compiler/syntax/tree_builder.h"

#include <cstdint>
#include <string>
#include <string_view>
#include <vector>

namespace petrichor::compiler::syntax {

// What a block of members belongs to, which decides what may stand in it.
enum class Members : uint8_t { Class,
	Struct,
	Interface };

// What parser_expr.cpp reads and writes of the parser.
class Parser;
struct Inside {
	const uint32_t &level;
	uint32_t &deepest;
	bool &line_failed;
	const bool &in_method;
	uint32_t &lambda;
	void (Parser::*hold_report)(uint32_t);
};

// Parses the tokens of one text, in which it tells the line breaks that end a
// logical line from those that do not.
class Parser {
public:
	// `p_lines`: whether the text is a file, and not one expression.
	Parser(base::FileId p_file, LexResult &r_lexed, bool p_lines = true);

	void run_file();
	void run_expression();
	Lines &lines() { return lines_; }
	SyntaxTree take_tree() { return builder_.finish(); }
	std::vector<base::Diagnostic> take_diagnostics();

	// Advancing also sends the intervening trivia to the tree builder.
	TokenIndex at() const { return lines_.at(); } // the current syntax token
	// Of the token at the cursor, or what the start of a line is there
	// (lines.h), or of a later syntax token.
	TokenKind peek() const { return lines_.peek(); }
	TokenKind peek(uint32_t p_ahead) const { return kind(ahead(p_ahead)); }
	bool at_kind(TokenKind p_kind) const { return peek() == p_kind; }
	bool at_word(const char *p_word) const { return !lines_.at_edge() && tokens().is_word(at(), p_word); } // a contextual keyword (spec §2.2)
	// Newline, Indent, Dedent or EndOfFile, or what ends the body of a lambda in
	// brackets.
	bool at_line_end() const { return is_layout(peek()) || at_outer(); }
	TokenIndex advance(); // consumes the current token, returns it
	bool match(TokenKind p_kind); // consumes it if it is there
	// Failure leaves the cursor at the end of the logical line.
	bool expect(TokenKind p_kind, const char *p_what);
	std::string found(const std::string &p_expected) const;
	bool expect_name(const char *p_what, bool p_keywords = false);

	// After an error in brackets the parser goes on after their next comma, or
	// after the bracket that closes them. A construct in brackets is
	//   const TokenIndex open = open_brackets(...);
	//   while (at_item(open)) { ...; if (!comma(open)) { break; } }
	//   close_brackets(open);
	// where an item may leave the cursor anywhere, also after a failure.
	// The opening bracket at the cursor, or NO_TOKEN after an error.
	TokenIndex open_brackets(TokenKind p_open);
	// Whether an item may begin at the cursor, and not a closing bracket.
	bool at_item(TokenIndex p_open) const { return in_brackets(p_open) && !line_failed_ && !is_closing(peek()); }
	// After an item: takes the comma, or reports "Missing ","." where it goes
	// when another item follows without one.
	bool comma(TokenIndex p_open);
	// Takes the closing bracket and what is left before it. False where the text
	// has none.
	bool close_brackets(TokenIndex p_open);
	// How many errors there were after which tokens were skipped or missing.
	uint32_t failures() const { return failures_; }

	// Reports at `p_token` unless this line has already failed.
	void report(TokenIndex p_token, std::string p_message, const char *p_code = code::EXPECTED, TokenIndex p_related = NO_TOKEN);
	// Reports, then takes the rest of the logical line, or of the item in the
	// brackets around, into an Error node under the innermost open node, so that
	// the productions unwinding after it take nothing and fill their required
	// parts with Missing.
	void fail(TokenIndex p_token, std::string p_message, const char *p_code = code::EXPECTED, TokenIndex p_related = NO_TOKEN);
	bool line_failed() const { return line_failed_; }
	// Goes on after an error that was reported, and reports no other on the line.
	void go_on();

	// One level deeper while the guard lives; `too_deep()` says the limit is
	// passed, which the caller answers by making a TooDeep node (skip_too_deep)
	// unless it is a chain. Also counts tree depth against MAX_TREE_DEPTH.
	class Level {
	public:
		Level(Parser &p_parser, uint32_t p_levels = 1);
		~Level();
		bool too_deep() const { return too_deep_; }

	private:
		Parser &parser_;
		uint32_t levels_;
		bool too_deep_;
	};
	// A link of a chain puts the chain so far one level deeper (the old
	// wrap()): call after each link with the chain's starting level.
	bool chain_link(uint32_t &r_chain_depth);
	// Reports the nesting error once for the structure and takes the
	// construct at the cursor, up to its end, into a TooDeep node.
	TreeBuilder::Done skip_too_deep();

	TreeBuilder::Done file_items(); // File
	TreeBuilder::Done members(Members p_members); // a Block
	TreeBuilder::Done member(bool p_texts); // one class item, annotations first
	// The annotations before a member of a `p_members`: a List of Annotation, or
	// None where each of them had an error. Dropped where no member goes on after
	// them, which leaves those parsed to the node around: the caller then closes it
	// as an Error or abandons it.
	enum class Annotated : uint8_t { None,
		List,
		Dropped };
	Annotated annotations(Members p_members, bool p_texts = false);
	// The first `...` and the first default value in a list of parameters, by
	// token, NO_TOKEN without one.
	struct Optional {
		TokenIndex elided = NO_TOKEN;
		TokenIndex value = NO_TOKEN;
	};
	// From `(` at the cursor, the parameters up to `)`: a List of Param that
	// owns both. Without `(` it fails as expect() does and gives a Missing node.
	Optional params();
	void check_optional(const Optional &p_optional, bool p_body);
	// An `else` may follow that of an `if` or `elif`, and that of a function of a
	// class or struct has more in it than directives.
	enum class Body : uint8_t { Plain,
		If,
		Function };
	// A Block after a colon: inline or indented.
	TreeBuilder::Done block(Body p_body = Body::Plain);
	bool type_params(); // `[T: A & B]` at the cursor, a List; false without it
	// Of a lambda, at the colon or where it lacks one.
	TreeBuilder::Done lambda_body();
	TreeBuilder::Done statement();

	// An expression: `as`, ternary, binary levels, prefix operators, `is`,
	// `await`, postfix chains, primaries, lambdas (whose parameters and body
	// it parses with params() and block()). All binary levels are handled in
	// one frame with an explicit stack of open chains (precedence climbing
	// that wraps with TreeBuilder::precede()); it recurses only into real
	// nesting: brackets, arguments, elements, indices, prefix and `await`
	// operands, lambda bodies. So one nesting level costs one frame of
	// this function and its callees, which the stack budget tests measure.
	TreeBuilder::Done expression();
	TreeBuilder::Done type();
	TreeBuilder::Done type_path(); // the cursor at its first name, or at the path of a file before it
	TreeBuilder::Done pattern();

	TreeBuilder &builder() { return builder_; }
	const TokenArray &tokens() const { return lexed_->tokens; }

	// ---- Tokens further on, which are looked at and not taken (lines.h). ----
	Ahead ahead(uint32_t p_ahead = 0) const;
	TokenKind kind(const Ahead &p_at) const { return tokens().kind(p_at.at()); }
	bool is_word(const Ahead &p_at, const char *p_word) const { return tokens().is_word(p_at.at(), p_word); }
	// From the first name of a type path `A[T, U].B`, past it; false where a
	// bracket in it never closes. What the brackets hold is not looked at.
	bool skip_type_path(Ahead &r_at) const;
	// Past a function type, perhaps in parentheses; false where none stands.
	bool skip_function_type(Ahead &r_at) const;
	// Whether a function type stands at `p_at`: `[async] func(...)`, then
	// `-> T` or not, without the colon that makes it a lambda (spec 01 §1.4.2).
	// Among arguments or in parentheses, `p_enclosed` also takes one in more
	// parentheses.
	bool at_function_type(Ahead p_at, bool p_enclosed = false) const;
	// Whether `A.B[T](` stands there: a constructor pattern or a call.
	bool calls(Ahead p_at) const;

private:
	// A node being built and where the builder stood when it began, which
	// tells whether it has taken any token: only Missing nodes are empty.
	struct Start {
		TreeBuilder::Marker marker;
		TokenIndex from;
	};
	// What the header of the class being parsed has declared so far, by its
	// first token.
	struct ClassHeader {
		TokenIndex extends = NO_TOKEN;
		TokenIndex implements = NO_TOKEN;
	};
	// The same of the file's class, whose header has more parts.
	struct FileHeader {
		TokenIndex class_name = NO_TOKEN;
		TokenIndex abstract = NO_TOKEN;
		TokenIndex tool = NO_TOKEN;
		TokenIndex icon = NO_TOKEN;
		TokenIndex owner = NO_TOKEN;
		TokenIndex parent = NO_TOKEN;
	};

	// Building nodes.
	Start start() { return { builder_.open(), builder_.position() }; }
	bool took(const Start &p_start) const { return builder_.position() != p_start.from; }
	TreeBuilder::Done finish(const Start &p_start, NodeKind p_kind, uint8_t p_slots = 0, uint8_t p_attrs = 0) { return builder_.close(p_start.marker, p_kind, p_slots, p_attrs); }
	// For a required part: a Missing node where the node took no token.
	TreeBuilder::Done finish_or_missing(const Start &p_start, NodeKind p_kind, uint8_t p_slots = 0, uint8_t p_attrs = 0);
	// For an element of a list: nothing where the node took no token.
	void finish_or_drop(const Start &p_start, NodeKind p_kind, uint8_t p_slots = 0, uint8_t p_attrs = 0);
	// A construct that failed before it was what it began as: an Error node
	// when it has tokens of its own, else its parts go to its parent.
	TreeBuilder::Done unfinished(const Start &p_start, bool p_own);
	// An iteration of a loop over items took nothing: takes the token, so
	// that every such loop ends.
	void make_progress(TokenIndex p_before);

	// The cursor.
	std::string_view text_ahead(uint32_t p_ahead) const { return tokens().text(ahead(p_ahead).at()); }
	// Before the colon of a branch a comma stands between its patterns.
	bool at_outer() const { return lines_.at_outer() && !(patterns_ && lines_.peek() == TokenKind::Comma); }
	static bool begins_expression(TokenKind p_kind);
	bool at_match_statement() const;
	bool at_clause(const Ahead &p_at) const; // of the header of a class
	bool at_clause() const { return !lines_.at_edge() && at_clause(ahead()); }
	bool begins_statement_only() const;

	// Recovery.
	void error(base::Span p_span, std::string p_message, const char *p_code = code::EXPECTED, TokenIndex p_related = NO_TOKEN);
	bool in_brackets(TokenIndex p_open) const { return p_open != NO_TOKEN && lines_.brackets() == p_open; }
	// Whether nothing is reported at the token, as an error before it was.
	bool told(TokenIndex p_token) const { return line_failed_ || p_token < told_until_; }
	const char *closing_of(TokenIndex p_open) const; // as messages name it
	void skip_rest();
	void take_rest();

	// Levels.
	void lower_level(uint32_t p_level);
	void hold_report(uint32_t p_level);
	void too_deep_error(TokenIndex p_token);
	TreeBuilder::Done take_too_deep_block();

	// Statements and blocks.
	void end_of_statement();
	bool semicolons();
	void end_of_line();
	bool open_block();
	bool begin_block(bool p_flat = false);
	bool block_ends();
	void close_block();
	bool at_branch(TokenKind p_kind);
	TreeBuilder::Done block_body(Body p_body);
	void missing_block();
	TokenIndex statements();
	TreeBuilder::Done stray_block();
	TreeBuilder::Done if_statement(const Start &p_node);
	TreeBuilder::Done match_statement();
	void match_branch();
	bool call_line() const;

	// Declarations.
	TreeBuilder::Done annotation(TokenIndex &r_name);
	void lone_annotation();
	void lone_member_annotation(Members p_members);
	void ignore_annotation(const char *p_wrong);
	void annotations_in_line();
	void nothing_follows(TokenIndex p_name, const char *p_wanted);
	void end_of_items(const char *p_items);
	void misplaced_clause();
	bool begins_declaration() const;
	void class_annotation(FileHeader &r_header);
	bool skip_annotation(Ahead &r_at) const;
	void skip_line_breaks(Ahead &r_at) const;
	bool abstract_is_members(Ahead p_at) const;
	bool ignore_is_members() const;
	bool annotation_heads_class() const;
	bool head_clause(FileHeader *r_file, bool p_drop);
	void comment_string();
	bool other_item(Members p_members);
	void item(Members p_members, bool p_texts = false);
	bool ends_header() const;
	void member_in_line(Members p_members);
	void opens_on_next_line(TokenKind p_open);
	void fields(bool p_signal);
	void type_and_value(bool p_const, uint8_t &r_slots, uint8_t &r_attrs);
	TreeBuilder::Done member_var(const Start &p_decl, uint8_t p_slots, uint8_t p_attrs);
	TreeBuilder::Done member_const(const Start &p_decl, uint8_t p_slots, uint8_t p_attrs);
	// `p_abstract`: the name of its @abstract, or NO_TOKEN.
	TreeBuilder::Done member_func(const Start &p_decl, uint8_t p_slots, uint8_t p_attrs, TokenIndex p_abstract);
	TreeBuilder::Done signal_decl(const Start &p_decl, uint8_t p_slots, uint8_t p_attrs);
	TreeBuilder::Done accessors(bool &r_inline);
	void accessor(TokenIndex &r_setter, TokenIndex &r_getter);
	void named_accessors(bool p_in_block, TokenIndex &r_setter, TokenIndex &r_getter);
	TreeBuilder::Done inner_class(const Start &p_decl, uint8_t p_slots, uint8_t p_attrs);
	TreeBuilder::Done enumeration(const Start &p_decl, uint8_t p_slots, uint8_t p_attrs);
	TreeBuilder::Done structure(const Start &p_decl, uint8_t p_slots, uint8_t p_attrs);
	void struct_member();
	void drop_value();
	TreeBuilder::Done interface_decl(const Start &p_decl, uint8_t p_slots, uint8_t p_attrs);
	void interface_member();

	Inside inside() { return { level_, deepest_, line_failed_, in_method_, lambda_, &Parser::hold_report }; }

	base::FileId file_;
	LexResult *lexed_;
	Lines lines_;
	TreeBuilder builder_;
	std::vector<base::Diagnostic> diagnostics_;
	// The last token consumed that can end a node: not a layout token or a
	// semicolon. A missing comma or block is reported after it.
	TokenIndex last_ = 0;
	// A layout token clears the error state.
	bool line_failed_ = false;
	uint32_t failures_ = 0;
	uint32_t silent_ = 0; // In how many blocks that follow from an error before them.
	// Where the parser goes on in a line with an error, the first token after that
	// line.
	TokenIndex told_until_ = 0;
	bool previous_line_failed_ = false;
	uint32_t level_ = 0;
	// Maximum nesting since the innermost chain began.
	uint32_t deepest_ = 0;
	// The level at which nesting past the limit was reported, or 0: until the
	// structure around it ends, more nesting past the limit follows from the
	// same error.
	uint32_t reported_level_ = 0;
	// The last @warning_ignore whose statement or branch has not come yet.
	TokenIndex pending_ = NO_TOKEN;
	// In a method or an accessor with a body, where `super(...)` can stand.
	bool in_method_ = false;
	// The last parentheses around a lambda alone, by their event in the builder.
	uint32_t lambda_ = TreeBuilder::Done().event;
	// In the patterns or the guard of a branch.
	bool patterns_ = false;
	// How many `if`s have the cursor in a body on one line, each of which could
	// take the `else` of the next line (spec 01 §1.2 item 3).
	uint32_t open_ifs_ = 0;
	// The last statement ended in a semicolon, and another follows on its line.
	bool semicolon_ = false;
	ClassHeader *class_ = nullptr;
	// Inner classes around the cursor: their annotations belong to the file's
	// class, not to their header.
	uint32_t inner_classes_ = 0;
	// The names of the annotations annotations() took, @warning_ignore aside.
	std::vector<TokenIndex> annotated_;
};

} // namespace petrichor::compiler::syntax
