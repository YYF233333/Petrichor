#include "exec/lines.h"

#include "exec/print.h"

#include <algorithm>
#include <map>
#include <optional>
#include <set>
#include <tuple>
#include <utility>

namespace petrichor::exec {

namespace {

// The table in words of 32 bits, the low byte first: the hash in two, the count of the
// pieces, and of each piece the length of its text in bytes, the text filled up to a whole
// word, the count of its places, and each place in three words as PlaceLine has it.
constexpr size_t PLACE_WORDS = 3;

struct Place {
	std::string piece;
	uint32_t node = 0;
	uint32_t operator_ = 0;
};

// None for a step that no source writes.
std::optional<Place> place_of(const k::Artifact &p_artifact, const k::Loc &p_loc) {
	const k::Loc::Code *at = p_loc.if_is<k::Loc::Code>();
	if (!at) {
		return std::nullopt;
	}
	Place place;
	place.piece = print_loc(p_artifact, p_loc);
	place.piece.resize(place.piece.find('_', place.piece.rfind('#')));
	if (const k::Spot::Node *node = at->spot.if_is<k::Spot::Node>()) {
		place.node = node->id;
	} else if (const k::Spot::Name *name = at->spot.if_is<k::Spot::Name>()) {
		place.node = name->id;
	} else {
		const k::Spot::Operator &found = at->spot.as<k::Spot::Operator>();
		place.node = found.id;
		place.operator_ = found.i + 1;
	}
	return place;
}

bool before(const PlaceLine &p_a, const PlaceLine &p_b) {
	return std::tie(p_a.node, p_a.operator_) < std::tie(p_b.node, p_b.operator_);
}

void put_word(std::vector<uint8_t> &r_bytes, uint32_t p_word) {
	for (int shift = 0; shift < 32; shift += 8) {
		r_bytes.push_back(uint8_t(p_word >> shift));
	}
}

struct Reader {
	const uint8_t *data;
	size_t left; // In bytes.

	bool word(uint32_t &r_word) {
		if (left < 4) {
			return false;
		}
		r_word = uint32_t(data[0]) | uint32_t(data[1]) << 8 | uint32_t(data[2]) << 16 | uint32_t(data[3]) << 24;
		data += 4;
		left -= 4;
		return true;
	}
	// How many things of at least `p_words` words follow.
	bool count(uint32_t &r_count, size_t p_words) { return word(r_count) && r_count <= left / 4 / p_words; }
	bool text(std::string &r_text) {
		uint32_t size;
		if (!word(size) || size > left) {
			return false;
		}
		const size_t whole = (size_t(size) + 3) / 4 * 4;
		if (whole > left) {
			return false;
		}
		r_text.assign(reinterpret_cast<const char *>(data), size);
		data += whole;
		left -= whole;
		return true;
	}
};

bool read_pieces(Reader p_from, uint64_t p_body_hash, std::vector<PieceLines> &r_pieces) {
	uint32_t low, high, pieces;
	if (!p_from.word(low) || !p_from.word(high) || (uint64_t(high) << 32 | low) != p_body_hash || !p_from.count(pieces, 2)) {
		return false;
	}
	r_pieces.resize(pieces);
	for (uint32_t i = 0; i < pieces; i++) {
		PieceLines &piece = r_pieces[i];
		uint32_t places;
		if (!p_from.text(piece.piece) || (i > 0 && !(r_pieces[i - 1].piece < piece.piece)) || !p_from.count(places, PLACE_WORDS)) {
			return false;
		}
		piece.places.resize(places);
		for (uint32_t k = 0; k < places; k++) {
			PlaceLine &place = piece.places[k];
			if (!p_from.word(place.node) || !p_from.word(place.operator_) || !p_from.word(place.line) || (k > 0 && !before(piece.places[k - 1], place))) {
				return false;
			}
		}
	}
	return p_from.left == 0;
}

} // namespace

std::vector<PieceLines> places_of(const k::Artifact &p_artifact) {
	std::map<std::string, std::set<std::pair<uint32_t, uint32_t>>> found;
	for (const k::Loc *loc : k::locs_of(p_artifact.program)) {
		if (const std::optional<Place> place = place_of(p_artifact, *loc)) {
			found[place->piece].emplace(place->node, place->operator_);
		}
	}
	std::vector<PieceLines> pieces;
	for (const auto &[text, places] : found) {
		PieceLines piece{ text, {} };
		for (const auto &[node, op] : places) {
			piece.places.push_back({ node, op, 0 });
		}
		pieces.push_back(std::move(piece));
	}
	return pieces;
}

std::vector<uint8_t> write_lines(uint64_t p_body_hash, const std::vector<PieceLines> &p_pieces) {
	std::vector<uint8_t> bytes;
	put_word(bytes, uint32_t(p_body_hash));
	put_word(bytes, uint32_t(p_body_hash >> 32));
	put_word(bytes, uint32_t(p_pieces.size()));
	for (const PieceLines &piece : p_pieces) {
		put_word(bytes, uint32_t(piece.piece.size()));
		bytes.insert(bytes.end(), piece.piece.begin(), piece.piece.end());
		bytes.resize((bytes.size() + 3) / 4 * 4);
		put_word(bytes, uint32_t(piece.places.size()));
		for (const PlaceLine &place : piece.places) {
			put_word(bytes, place.node);
			put_word(bytes, place.operator_);
			put_word(bytes, place.line);
		}
	}
	return bytes;
}

bool Lines::read(const uint8_t *p_data, size_t p_size, uint64_t p_body_hash) {
	pieces_.clear();
	std::vector<PieceLines> pieces;
	if (!read_pieces({ p_data, p_size }, p_body_hash, pieces)) {
		return false;
	}
	pieces_ = std::move(pieces);
	return true;
}

uint32_t Lines::line(const k::Artifact &p_artifact, const k::Loc &p_loc) const {
	const std::optional<Place> place = place_of(p_artifact, p_loc);
	if (!place) {
		return 0;
	}
	const auto piece = std::lower_bound(pieces_.begin(), pieces_.end(), place->piece, [](const PieceLines &p_piece, const std::string &p_text) { return p_piece.piece < p_text; });
	if (piece == pieces_.end() || piece->piece != place->piece) {
		return 0;
	}
	const PlaceLine wanted{ place->node, place->operator_, 0 };
	const auto found = std::lower_bound(piece->places.begin(), piece->places.end(), wanted, before);
	return found == piece->places.end() || before(wanted, *found) ? 0 : found->line;
}

} // namespace petrichor::exec
