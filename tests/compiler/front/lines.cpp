#include "exec/lines.h"

#include "compiler/front/input.h"
#include "front/reports.h"

#include <map>
#include <optional>
#include <string>
#include <utility>

namespace petrichor::compiler::front {

namespace {

std::string role_text(const wire::Role &p_role) {
	using R = wire::Role;
	switch (p_role.kind()) {
		case R::Kind::Func:
			return "func";
		case R::Kind::Init:
			return "init";
		case R::Kind::Default:
			return "default" + std::to_string(p_role.if_is<R::Default>()->param);
		case R::Kind::Getter:
			return "getter";
		case R::Kind::Setter:
			return "setter";
		case R::Kind::Annotation:
			return "annotation" + std::to_string(p_role.if_is<R::Annotation>()->i);
	}
	return std::string();
}

// Which of the enums without a name in `p_parent` it is.
size_t nameless_index(const outline::DeclFacts &p_decls, const wire::DeclId &p_parent, const wire::DeclId &p_enum) {
	size_t index = 0;
	for (const wire::DeclId &member : p_decls.members(p_parent)) {
		if (member == p_enum) {
			break;
		}
		const std::optional<wire::Decl> decl = p_decls.decl(member);
		index += decl && decl->kind == wire::DeclKind::Enum && !decl->name;
	}
	return index;
}

// The names from the file on, and `class` for the class of the file.
std::string path_text(const outline::DeclFacts &p_decls, const base::ProjectTables &p_tables, wire::DeclId p_decl) {
	std::string text;
	for (std::optional<wire::Decl> decl = p_decls.decl(p_decl); decl && decl->parent; decl = p_decls.decl(p_decl)) {
		const wire::DeclId parent = *decl->parent;
		const std::string step = decl->name ? std::string(p_tables.names.text(p_tables.names.at(*decl->name))) : "enum._" + std::to_string(nameless_index(p_decls, parent, p_decl));
		text = text.empty() ? step : step + "." + text;
		p_decl = parent;
	}
	return text.empty() ? "class" : text;
}

// The declarations and bodies of a file by how an artifact names them, as `Pose.put#func`
// (Front.DeclView.pieceText). Of two with one name, which is an error, the first.
std::map<std::string, wire::Piece> pieces_of(uint32_t p_file, const outline::DeclFacts &p_decls, const base::ProjectTables &p_tables) {
	std::map<std::string, wire::Piece> pieces;
	const outline::Script *script = p_decls.script(p_file);
	for (uint32_t place = 0; script && place < script->outline->decls.size(); place++) {
		const wire::DeclId decl{ p_file, script->outline->decls[place].id.path.index() };
		const std::string owner = path_text(p_decls, p_tables, decl);
		pieces.emplace(owner + "#decl", wire::Piece{ wire::Piece::Decl{ decl } });
		for (const Code &code : bodies_of(*script, place)) {
			pieces.emplace(owner + "#" + role_text(code.role), wire::Piece{ wire::Piece::Body{ { decl, code.role } } });
		}
	}
	return pieces;
}

} // namespace

std::vector<uint8_t> lines_of(uint32_t p_file, const outline::DeclFacts &p_decls, const base::ProjectTables &p_tables, const std::vector<uint8_t> &p_artifact) {
	const outline::Script *script = p_decls.script(p_file);
	exec::k::Artifact artifact;
	std::string error;
	if (!script || !exec::k::decode(p_artifact.data(), p_artifact.size(), artifact, error)) {
		return {};
	}
	const std::map<std::string, wire::Piece> texts = pieces_of(p_file, p_decls, p_tables);
	std::vector<exec::PieceLines> pieces = exec::places_of(artifact);
	for (exec::PieceLines &piece : pieces) {
		std::vector<exec::PlaceLine> found;
		const auto text = texts.find(piece.piece);
		for (const exec::PlaceLine &place : piece.places) {
			const wire::Spot spot = place.operator_ == 0 ? wire::Spot{ wire::Spot::Node{ place.node } } : wire::Spot{ wire::Spot::Operator{ place.node, place.operator_ - 1 } };
			const auto range = text == texts.end() ? std::nullopt : location_of({ text->second, spot }, p_decls);
			if (range) {
				found.push_back({ place.node, place.operator_, script->tree->lines.line_of(range->span.begin) + 1 });
			}
		}
		piece.places = std::move(found);
	}
	return exec::write_lines(artifact.header.body_hash, pieces);
}

} // namespace petrichor::compiler::front
