#pragma once

// The lines of a program's source, for the errors that it reports while it runs.
//
// An artifact names the place of a step by a node (lean/CoreK/Loc.lean), which stays the
// same when other code in the file moves. So the lines are in a table of their own beside
// the artifact, `<artifact>.lines`, made from the text that was compiled. A program
// without its table, or with one of another artifact, runs the same: the texts of its
// errors name the place by the node and not by the line.
//
// The table: the body_hash of its artifact (kformat.gen.h Header), then for each piece
// that the artifact names the text of the piece, as print_loc() writes it before the
// `_`, and its places in ascending order with their lines.

#include "exec/kformat.gen.h"

#include <cstddef>
#include <cstdint>
#include <string>
#include <vector>

namespace petrichor::exec {

struct PlaceLine {
	uint32_t node = 0;
	// Of an operator its number from 1 on, or 0: for the node, and for the name that it
	// writes.
	uint32_t operator_ = 0;
	uint32_t line = 0; // From 1 on.
};

struct PieceLines {
	std::string piece;
	std::vector<PlaceLine> places;
};

// The places of an artifact, each once and without lines yet, for whoever makes its
// table.
std::vector<PieceLines> places_of(const k::Artifact &p_artifact);
std::vector<uint8_t> write_lines(uint64_t p_body_hash, const std::vector<PieceLines> &p_pieces);

class Lines {
public:
	// False, and without any line, if the bytes are no table or one of another artifact.
	bool read(const uint8_t *p_data, size_t p_size, uint64_t p_body_hash);
	// 0 if it is not there.
	uint32_t line(const k::Artifact &p_artifact, const k::Loc &p_loc) const;

private:
	std::vector<PieceLines> pieces_; // By their texts.
};

} // namespace petrichor::exec
