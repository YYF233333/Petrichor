#pragma once

// The parser's insides, shared by the two halves of the parser that two
// writers implement (chunks.md: PARSE-STMT owns this header, the cursor,
// recovery, levels, declarations and statements; PARSE-EXPR owns
// expressions, types and patterns). Not for use outside src/compiler/syntax/.

#include "compiler/base/diagnostic.h"
#include "compiler/syntax/cst.h"
#include "compiler/syntax/lexer.h"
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

// The token after the type path `A[T, U].B` whose first name is `p_token`, or
// NO_TOKEN where a bracket in it does not close on its logical line. What the
// brackets hold is not looked at.
TokenIndex after_type_path(const TokenArray &p_tokens, TokenIndex p_token);
// Whether a function type begins at `p_token`: `[async] func(...)`, then
// `-> T` or not, without the colon that makes it a lambda (spec 01 §1.4.2).
bool at_function_type(const TokenArray &p_tokens, TokenIndex p_token);
TokenIndex after_function_type(const TokenArray &p_tokens, TokenIndex p_token);

// One run of the parser over one lexing of the file. parse() (parser.h) runs
// it, and runs it again with more lex hints while it asks for a reset.
class Parser {
public:
	// PARSE-STMT, like every member not marked otherwise.
	Parser(base::FileId p_file, const LexResult &p_lexed);

	// Parses the whole file (PARSE-STMT). False when the run must be
	// repeated after adding reset() to the lex hints.
	bool run_file();
	// Parses one expression as the whole input (PARSE-EXPR); parse_expression()
	// in parser.cpp (PARSE-STMT) drives it as parse() drives run_file().
	bool run_expression();
	uint32_t reset() const { return reset_; }
	SyntaxTree take_tree() { return builder_.finish(); }
	std::vector<base::Diagnostic> take_diagnostics(); // PARSE-STMT

	// ---- Cursor (PARSE-STMT). Reads syntax tokens; trivia is passed
	// into the builder as the cursor moves. ----
	TokenIndex at() const; // the current syntax token
	TokenKind peek(uint32_t p_ahead = 0) const; // kind of a later syntax token
	bool at_kind(TokenKind p_kind) const { return peek() == p_kind; }
	bool at_word(const char *p_word) const; // a contextual keyword (spec §2.2)
	bool at_line_end() const; // Newline, Indent, Dedent or EndOfFile
	TokenIndex advance(); // consumes the current token, returns it
	bool match(TokenKind p_kind); // consumes it if it is there
	// Consumes the token if it is there. Otherwise fails at the current token
	// with "Expected {p_what}, found {token}." (old parser.cpp:206-224): the
	// message is reported unless the line has failed already, the rest of the
	// logical line goes into an Error node as fail() takes it, and the result
	// is false with the cursor at the line's end.
	bool expect(TokenKind p_kind, const char *p_what);
	// The name after a keyword: consumes an identifier (or, where
	// `p_keywords`, any name-like token) and reports "Expected {p_what}…"
	// otherwise. Also reports a bare `None` as a name where spec §2.2 forbids
	// it (old parser.cpp:230).
	bool expect_name(const char *p_what, bool p_keywords = false);

	// ---- Recovery (PARSE-STMT). ----
	// Reports at `p_token` unless this logical line has already failed.
	void report(TokenIndex p_token, std::string p_message, const char *p_code = code::EXPECTED, TokenIndex p_related = NO_TOKEN);
	// Reports, then takes the rest of the logical line into an Error node
	// under the innermost open node, so that the productions unwinding after
	// it find the line's end and fill their required parts with Missing.
	// When that skip would cross a line break the lexer joined into an open
	// bracket, it ends the run instead and asks for a reset there (old
	// parser.cpp:280-300).
	void fail(TokenIndex p_token, std::string p_message, const char *p_code = code::EXPECTED, TokenIndex p_related = NO_TOKEN);
	bool line_failed() const { return line_failed_; }
	bool stopped() const { return reset_ != NO_OFFSET; }

	// ---- Levels of spec §2.7 (PARSE-STMT). ----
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

	// ---- Productions: declarations and statements (PARSE-STMT). ----
	TreeBuilder::Done class_items(bool p_file); // File or a class Block
	TreeBuilder::Done member(); // one class item, annotations first
	// The annotations before a member of a `p_members`: a List of Annotation.
	// After an error in them, or before an annotation that stands alone (an
	// export group, a warning region), no node: the result is TreeBuilder::Done{}
	// (its event 0xFFFFFFFF), and the annotations parsed are left to the node
	// around, which the caller then closes as an Error or abandons.
	TreeBuilder::Done annotations(Members p_members);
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
	// A Block after a colon: inline or indented. `p_if`: of an `if` or `elif`.
	TreeBuilder::Done block(bool p_if = false);
	TreeBuilder::Done function_body(); // the same, of which a statement must run
	bool type_params(); // `[T: A & B]` at the cursor, a List; false without it
	// The first token after the line of a lambda's body that began at `p_from`,
	// where brackets around the lambda join the next line; NO_TOKEN elsewhere.
	TokenIndex end_of_line_body(TokenIndex p_from) const;
	TreeBuilder::Done statement();

	// ---- Productions: expressions, types and patterns (PARSE-EXPR). ----
	// An expression: `as`, ternary, binary levels, prefix operators, `is`,
	// `await`, postfix chains, primaries, lambdas (whose parameters and body
	// it parses with params() and block()). All binary levels are handled in
	// one frame with an explicit stack of open chains (precedence climbing
	// that wraps with TreeBuilder::precede()); it recurses only into real
	// nesting: brackets, arguments, elements, indices, prefix and `await`
	// operands, lambda bodies. So one level of spec §2.7 costs one frame of
	// this function and its callees, which the stack budget tests measure.
	TreeBuilder::Done expression();
	// An assignment target or an expression statement's expression: the
	// same, then statement() decides by the next token.
	TreeBuilder::Done expression_or_target();
	TreeBuilder::Done annotation_argument(); // an expression or a function type
	TreeBuilder::Done type();
	TreeBuilder::Done type_path(); // the cursor at its first name
	TreeBuilder::Done pattern();
	TreeBuilder::Done call_arguments(); // a CallLink, cursor at `(`

	TreeBuilder &builder() { return builder_; }
	const TokenArray &tokens() const { return lexed_->tokens; }

private:
	static constexpr uint32_t NO_OFFSET = 0xFFFFFFFFu;

	// parse() runs the parser with the hints of the lexing it parses, which
	// the protocol of unclosed brackets reads (old parser.cpp:2376-2398).
	friend std::shared_ptr<const ParsedFile> parse(base::FileId p_file, std::shared_ptr<const base::SourceText> p_text);
	Parser(base::FileId p_file, const LexResult &p_lexed, const LexHints &p_hints);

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
	TokenIndex ahead(uint32_t p_ahead) const;
	std::string_view text_ahead(uint32_t p_ahead) const { return tokens().text(ahead(p_ahead)); }
	bool after_block() const { return cursor_ == block_end_; }
	bool ends_inline() const;
	static bool begins_expression(TokenKind p_kind);
	bool at_match_statement() const;
	bool begins_statement_only() const;

	// Recovery.
	void error(base::Span p_span, std::string p_message, const char *p_code = code::EXPECTED, TokenIndex p_related = NO_TOKEN);
	// After an element of a list: takes the comma, or reports "Missing ","."
	// where it goes when another element follows without one (old
	// parser.cpp:235-248).
	bool comma();
	void skip_line();
	// One token of what recovery skips; false where it stops short: at the end
	// of a lambda's block, or where the run ends for a reset.
	bool skip_step();
	bool joined(TokenIndex p_token) const;
	uint32_t line_break(TokenIndex p_previous, TokenIndex p_next) const;
	void drop_diagnostics_from(size_t p_count);

	// Levels.
	void lower_level(uint32_t p_level);
	void hold_report(uint32_t p_level);
	void too_deep_error(TokenIndex p_token);
	TreeBuilder::Done take_too_deep_block();

	// Statements and blocks.
	void end_of_statement();
	bool open_block(const char *p_what);
	TreeBuilder::Done block_body();
	void missing_block(const char *p_what);
	void statements();
	TreeBuilder::Done stray_block();
	TreeBuilder::Done if_statement(const Start &p_node);
	TreeBuilder::Done match_statement();
	void match_branch();
	bool calls(TokenIndex p_token) const;
	bool call_line() const;

	// Declarations.
	TreeBuilder::Done annotation(TokenIndex &r_name);
	void lone_annotation(bool p_statement, bool p_inline = false);
	void class_annotation(FileHeader &r_header);
	bool abstract_is_members() const;
	bool annotation_heads_class() const;
	bool head_clause(FileHeader *r_file, bool p_drop);
	bool plain_member(Members p_members);
	void fields(bool p_signal);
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

	base::FileId file_;
	const LexResult *lexed_;
	TreeBuilder builder_;
	base::DiagnosticSink sink_;
	TokenIndex cursor_ = 0;
	// The last token consumed that can end a node: not a layout token or a
	// semicolon (old `last`). A missing comma or block is reported after it.
	TokenIndex last_ = 0;
	// The old `failed`: set by fail(), cleared when a layout token is consumed.
	bool line_failed_ = false;
	// Whether the line the last line break ended had failed (old `line_failed`).
	bool previous_line_failed_ = false;
	uint32_t level_ = 0;
	// The deepest level reached since the innermost chain began (old
	// `deepest`): Level raises it, PARSE-EXPR saves and lowers it around each
	// chain and passes it to chain_link().
	uint32_t deepest_ = 0;
	// The level at which nesting past the limit was reported, or 0: until the
	// structure around it ends, more nesting past the limit follows from the
	// same error (old `reported_at`).
	uint32_t reported_level_ = 0;
	uint32_t reset_ = NO_OFFSET;
	// Brackets were left open at the end of the first lexing, and the line
	// breaks at which earlier runs had the lexer close them.
	bool unclosed_ = false;
	std::vector<uint32_t> resets_;
	// Lambdas whose statements are on one line, which the end of the
	// expression around them ends; the token right after the block of a
	// lambda, which ends the expression and the statement it is in, as in
	// GDScript (gdscript_parser.cpp:2027-2045, 2820; 6b1d992), until that
	// statement ends; and how often recovery has stopped there. PARSE-EXPR
	// sets them around block() (old parser.cpp:874-885).
	uint32_t inline_lambdas_ = 0;
	// The cursor reads a line break here: where the body of a lambda on one
	// line ends, though brackets around it join the next line to it.
	TokenIndex line_end_ = NO_TOKEN;
	// How many `if`s have the cursor in a body on one line, each of which could
	// take the `else` of the next line (spec 01 §1.2 item 3).
	uint32_t open_ifs_ = 0;
	// Statements so far that do something: not strings alone or regions of
	// ignored warnings, the last of which is `note_`.
	uint32_t statements_ = 0;
	TokenIndex note_ = NO_TOKEN;
	TokenIndex block_end_ = NO_TOKEN;
	uint32_t block_end_stops_ = 0;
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
