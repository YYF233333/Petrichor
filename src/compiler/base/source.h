#pragma once

// Source text, files and byte ranges. Every later product names a place in a
// file by these, never by a pointer into a buffer or by line and column, which
// are computed on demand.

#include "compiler/base/fingerprint.h"
#include "compiler/base/interner.h"

#include <cstdint>
#include <memory>
#include <string>
#include <string_view>
#include <vector>

namespace petrichor::compiler::base {

// A file of the project by its path as the engine names it ("res://a/b.pet"),
// interned in the project's PathTable (interner.h). The same path is the same
// FileId for the life of the project service, in every snapshot and view, so
// that results keyed by it survive edits. A FileId is an in-memory handle:
// whatever is written to disk or compared across processes writes the path.
using FileId = Interned<struct FileTag>;

// The largest file the compiler reads. Offsets are 32 bits and UINT32_MAX
// stays free as "no offset". The snapshot builder records a larger file as
// unreadable (snapshot.h) rather than making a SourceText of it.
inline constexpr uint32_t MAX_SOURCE_BYTES = 0xFFFFFFFEu;
inline constexpr std::string_view BYTE_ORDER_MARK = "\xEF\xBB\xBF";

// A half-open byte range [begin, end) of one file's text. Empty ranges are
// legal: a missing token, a zero-width synthetic token, the caret of a
// completion request.
struct Span {
	uint32_t begin = 0;
	uint32_t end = 0;

	uint32_t size() const { return end - begin; }
	bool contains(uint32_t p_offset) const { return begin <= p_offset && p_offset < end; }
	bool operator==(const Span &p_other) const { return begin == p_other.begin && end == p_other.end; }
	bool operator!=(const Span &p_other) const { return !(*this == p_other); }
};

// A range in a named file. Offsets refer to one version of the file's text;
// whoever keeps a FileSpan past that version also keeps the fingerprint of the
// text it refers to (diagnostic.h), and re-derives it from a later version
// only through stable identities (DeclId, BodyId), never by shifting offsets.
struct FileSpan {
	FileId file;
	Span span;
};

// One version of a file's text, immutable once made and shared by every
// snapshot, token array and tree made from it. Its fingerprint is of the
// bytes alone, so equal texts have equal fingerprints whatever their path.
class SourceText {
public:
	// Null when `p_text` is longer than MAX_SOURCE_BYTES. Without the byte-order
	// mark a file may begin with (spec 01 §1.1), as the engine reads it.
	static std::shared_ptr<const SourceText> make(std::string p_text);

	std::string_view text() const { return text_; }
	// Whether the file begins with a byte-order mark, which is not in the text.
	bool has_mark() const { return has_mark_; }
	uint32_t size() const { return uint32_t(text_.size()); }
	const Fingerprint &fingerprint() const { return fingerprint_; }
	size_t heap_bytes() const;

private:
	SourceText(std::string p_text, bool p_has_mark, Fingerprint p_fingerprint);

	std::string text_;
	bool has_mark_;
	Fingerprint fingerprint_;
};

// A place as diagnostics print it: lines and columns from 1, columns in code
// points (spec §8.4 messages; the old lexer.h:176-185 counts the same).
struct SourcePosition {
	uint32_t line = 0;
	uint32_t column = 0;
};

// A place as the Language Server Protocol counts it: lines from 0, which
// "\n", "\r\n" and "\r" end, and columns in UTF-16 code units (LSP 3.17,
// Position).
struct Utf16Position {
	uint32_t line = 0;
	uint32_t character = 0;
};

// Where the lines of one text begin. Lines end at "\n"; "\r\n" ends one line
// (the "\r" belongs to it), as spec §2.2 counts the line break inside strings.
// A lone "\r" does not end a line here; utf16_* follow LSP, which counts it.
class LineTable {
public:
	LineTable() = default; // of an empty text: one line
	explicit LineTable(std::string_view p_text);

	uint32_t line_count() const { return uint32_t(starts_.size()); }
	// The offset of the first byte of line `p_line` (from 0).
	uint32_t line_start(uint32_t p_line) const { return starts_[p_line]; }
	// The line (from 0) that byte `p_offset` is on; the last line for the
	// offset one past the end.
	uint32_t line_of(uint32_t p_offset) const;
	SourcePosition position(std::string_view p_text, uint32_t p_offset) const;
	size_t heap_bytes() const;

private:
	std::vector<uint32_t> starts_{ 0 };
};

// Where each byte offset of `p_offsets`, which ascend, is in `p_text`, in one
// pass.
std::vector<Utf16Position> utf16_positions(std::string_view p_text, const std::vector<uint32_t> &p_offsets);
// The byte offset of `p_position` in `p_text`. Past the end of its line, it
// is the line's end; past the last line, the text's end (LSP 3.17, Position).
uint32_t utf16_offset(std::string_view p_text, Utf16Position p_position);

// The length in bytes of the UTF-8 character that `p_text`, which is not
// empty, begins with; 0 where its first bytes are none.
size_t utf8_character(std::string_view p_text);

} // namespace petrichor::compiler::base
