#pragma once

// Lines, blocks and brackets (spec 01 §1.1, §1.2). The lexer ends every line of
// code in a Newline token; what it means depends on what the parser is in, and
// Lines keeps that as a stack of layers. The innermost alone reads a line
// break:
// - a Block, whose lines have one indentation: the break ends the logical line,
//   and the next line belongs to the block or is indented more or less;
// - a Line, the body of a lambda from its colon on: the break ends the body, and
//   is then read again by the layer around it. Where a lambda or a compound
//   statement at the end of a Line opens a block, the Line ends with the block;
// - Brackets: the break is no more than a space.
// The parser enters and leaves Lines and Blocks where the grammar has them;
// Brackets follow the tokens taken.

#include "compiler/syntax/lexer.h"
#include "compiler/syntax/token.h"

#include <cstdint>
#include <vector>

namespace petrichor::compiler::syntax {

class Lines;

// Reads on from the cursor without taking a token. A line break is nothing in
// the brackets that the cursor is in, nor in those that open on the way.
class Ahead {
public:
	Ahead(const Lines &p_lines, TokenIndex p_token) :
			lines_(p_lines), token_(p_token) {}

	TokenIndex at() const { return token_; }
	Ahead &next();
	// At an opening bracket: past the one that closes it; false where none does.
	bool skip_brackets();

private:
	const Lines &lines_;
	TokenIndex token_;
	uint32_t open_ = 0; // How many brackets opened on the way are open.
};

class Lines {
public:
	// `p_lines`: whether the text is lines of code, and not one expression.
	Lines(base::FileId p_file, LexResult &r_lexed, bool p_lines);

	TokenIndex at() const { return cursor_; }
	// The kind of the token at the cursor, or what the start of the line there
	// is instead: Indent or Dedent where it is indented more than its block or
	// ends it, Newline where a block ended the logical line.
	TokenKind peek() const { return edge_ == NO_EDGE ? tokens_.kind(cursor_) : edge_; }
	bool at_edge() const { return edge_ != NO_EDGE; }
	// The bracket that closes `p_open`, or NO_TOKEN.
	TokenIndex closing(TokenIndex p_open) const;

	// Takes the token at the cursor, or the end of a logical line that a block
	// ended. False where there is nothing to take: at an Indent or Dedent, at
	// the end of a Line, which is not its own, and at the end of the text.
	bool advance();

	bool in_line() const { return layers_.back().reads == Reads::Line; }
	// The bracket that opened the innermost layer, NO_TOKEN if that is no
	// Brackets.
	TokenIndex brackets() const { return layers_.back().reads == Reads::Brackets ? layers_.back().brackets->open : NO_TOKEN; }
	size_t depth() const { return layers_.size(); }
	// Whether brackets opened since the innermost Block began.
	bool enclosed() const;
	void enter_line();
	void leave_line();

	// Whether the line after the one that ends at `p_newline` would begin a block
	// here: it is indented more than the lines of the block around.
	bool opens_block(TokenIndex p_newline) const;
	// At the Newline after a header: whether a block begins, which the cursor is
	// then in, still at the Newline. In a `p_flat` one deeper lines are like the
	// others.
	bool enter_block(bool p_flat = false);
	// At an Indent: a block of the lines that are indented so.
	void enter_stray_block();
	void leave_block();
	// At an Indent: whether the line is so indented by mistake for one of the
	// blocks around, which it reports.
	bool check_misaligned();
	// Whether what ends the body here, though no line ends: a closing bracket or
	// a comma that belongs to the brackets around a lambda.
	bool at_outer() const;
	// After a block ended the logical line: goes on with it at the next line,
	// if that is a line of the block around that begins with `p_kind`.
	bool resume(TokenKind p_kind);
	// Where a line ends, the first token of the next if that is a line of the
	// block around, else NO_TOKEN; `resume_line` goes on with a Line there.
	TokenIndex next_line() const;
	TokenIndex resume_line();

	// At an error, which stands at the start of a line in parentheses that the
	// text never closes: goes back to the end of the line before, where they are
	// taken as closed, since this line is not theirs.
	bool give_up_line();
	// While the parser skips tokens after an error.
	void set_recovering(bool p_recovering) { recovering_ = p_recovering; }

	std::vector<base::Diagnostic> take_errors() { return std::move(errors_); }
	// From each bracket that is never closed to where it was taken as closed.
	// Other errors there follow from that one.
	const std::vector<base::Span> &recovered() const { return recovered_; }
	// How many tokens were looked at, for the tests of the time a parse takes.
	uint64_t reads() const { return reads_; }

private:
	friend class Ahead;
	static constexpr TokenKind NO_EDGE = TokenKind::EndOfFile;

	enum class Reads : uint8_t { Block,
		Line,
		Brackets };
	struct Layer {
		Reads reads = Reads::Block;
		// Of a Block's lines, or of the line of code that a bracket the text never
		// closes stands on.
		uint32_t width = 0;
		uint32_t least = 0; // A line indented less ends the Block.
		bool flat = false; // A Block in which deeper lines are like the others.
		const Bracket *brackets = nullptr;
		bool unclosed() const { return brackets != nullptr && brackets->close == NO_TOKEN; }
	};

	void error(base::Span p_span, std::string p_message, const char *p_code);
	uint32_t indentation(TokenIndex p_token) const;
	uint32_t line_indentation();
	uint32_t base_width() const; // Of the lines of the innermost Block.
	bool ends_outside(TokenKind p_kind) const;
	TokenIndex line_after(TokenIndex p_newline) const;
	TokenIndex take_line_break();
	void push_brackets(TokenIndex p_open);
	void settle();
	static bool begins_statement(TokenKind p_kind);
	size_t first_ended(TokenIndex p_newline, TokenIndex p_first) const;
	void give_up(size_t p_layer, uint32_t p_offset);
	void set_edge();
	void check_indentation();

	base::FileId file_;
	TokenArray &tokens_;
	const std::vector<Bracket> &pairs_;
	size_t pair_ = 0; // The first bracket not taken yet.
	std::vector<Layer> layers_;
	uint32_t brackets_ = 0; // Layers that are Brackets.
	TokenIndex cursor_ = 0;
	TokenKind edge_ = NO_EDGE;
	bool line_start_ = false; // The cursor is at the first token of a line, after a Newline taken.
	uint32_t width_ = 0; // The indentation of that line.
	bool over_ = false; // A block ended the logical line, which no token does.
	bool ended_deeper_ = false; // A block with deeper lines ended at the cursor.
	bool recovering_ = false;
	char indent_char_ = 0;
	TokenIndex checked_ = NO_TOKEN;
	TokenIndex line_first_ = 0; // The first token of the line of code at the cursor.
	TokenIndex measured_ = NO_TOKEN; // That whose indentation line_width_ is.
	uint32_t line_width_ = 0;
	std::vector<base::Diagnostic> errors_;
	std::vector<base::Span> recovered_;
	mutable uint64_t reads_ = 0;
};

} // namespace petrichor::compiler::syntax
