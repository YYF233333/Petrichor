#include "front/transcript.h"

#include "compiler/words.gen.h"

#include <algorithm>
#include <cstdlib>
#include <fstream>
#include <iterator>
#include <map>

namespace petrichor::tests {

// Found by argument-dependent lookup, for the lists of them.
static void write(wire::Bytes &r_bytes, const Answered &p_value) {
	write(r_bytes, p_value.question);
	wire::write_sized(r_bytes, p_value.answer);
}

static bool read(wire::Reader &r_from, Answered &r_value) {
	return wire::read(r_from, r_value.question) && r_from.sized(r_value.answer);
}

static void write(wire::Bytes &r_bytes, const ItemCall &p_value) {
	write(r_bytes, p_value.item);
	wire::write(r_bytes, p_value.asked);
	wire::write(r_bytes, p_value.waits);
}

static bool read(wire::Reader &r_from, ItemCall &r_value) {
	return wire::read(r_from, r_value.item) && wire::read(r_from, r_value.asked) && wire::read(r_from, r_value.waits);
}

// Front.wordsHash
static uint32_t words_hash() {
	uint32_t hash = 0x811C9DC5;
	for (const std::string_view word : LANGUAGE_WORDS) {
		for (const char c : std::string(word) + "\n") {
			hash = (hash ^ uint8_t(c)) * 0x01000193;
		}
	}
	return hash;
}

wire::Bytes Transcript::encode() const {
	wire::Bytes bytes;
	wire::write(bytes, words_hash());
	wire::write(bytes, names);
	wire::write(bytes, files);
	wire::write(bytes, decls);
	wire::write(bytes, items);
	wire::write(bytes, calls);
	wire::write(bytes, cycles);
	wire::write(bytes, facts);
	return bytes;
}

const wire::Bytes *Transcript::fact(const wire::Fact &p_fact) const {
	for (const Answered &known : facts) {
		if (known.question == wire::Question(p_fact)) {
			return &known.answer;
		}
	}
	return nullptr;
}

bool decode(const wire::Bytes &p_bytes, Transcript &r_transcript) {
	wire::Reader from(p_bytes);
	uint32_t hash = 0;
	return from.word(hash) && hash == words_hash() && wire::read(from, r_transcript.names) && wire::read(from, r_transcript.files) && wire::read(from, r_transcript.decls) &&
			wire::read(from, r_transcript.items) && wire::read(from, r_transcript.calls) && wire::read(from, r_transcript.cycles) &&
			wire::read(from, r_transcript.facts) && from.done();
}

wire::Bytes file_bytes(const std::filesystem::path &p_path) {
	std::ifstream file(p_path, std::ios::binary);
	return wire::Bytes((std::istreambuf_iterator<char>(file)), std::istreambuf_iterator<char>());
}

std::optional<std::filesystem::path> samples_folder() {
	const char *folder = std::getenv("PETRICHOR_FRONT_SAMPLES");
	return folder ? std::optional<std::filesystem::path>(folder) : std::nullopt;
}

std::optional<Transcript> sample(const std::string &p_project) {
	const std::optional<std::filesystem::path> folder = samples_folder();
	if (!folder) {
		return std::nullopt;
	}
	Transcript transcript;
	return decode(file_bytes(*folder / (p_project + ".transcript")), transcript) ? std::optional<Transcript>(std::move(transcript)) : std::nullopt;
}

namespace {

// How the tables tell apart what stands in a class or in an enum of any kind.
compiler::base::DeclKind kind_of(const wire::Decl &p_decl) {
	using compiler::base::DeclKind;
	switch (p_decl.kind) {
		case wire::DeclKind::Cls:
			return p_decl.parent ? DeclKind::InnerClass : DeclKind::FileClass;
		case wire::DeclKind::Struct:
			return DeclKind::Struct;
		case wire::DeclKind::Iface:
			return DeclKind::Interface;
		case wire::DeclKind::Enum:
			return DeclKind::Enum;
		case wire::DeclKind::Case:
			return DeclKind::EnumValue;
		case wire::DeclKind::Var:
			return DeclKind::Var;
		case wire::DeclKind::Const:
			return DeclKind::Const;
		case wire::DeclKind::Func:
			return DeclKind::Func;
		case wire::DeclKind::Signal:
			return DeclKind::Signal;
		case wire::DeclKind::Field:
			return DeclKind::Field;
	}
	return DeclKind::FileClass;
}

} // namespace

bool number(const Transcript &p_transcript, compiler::base::ProjectTables &r_tables) {
	std::vector<compiler::base::NameId> names;
	for (const auto &[id, text] : p_transcript.names) {
		names.push_back(r_tables.names.intern(text));
		if (names.back().index() != id) {
			return false;
		}
	}
	for (const auto &[id, path] : p_transcript.files) {
		if (r_tables.paths.intern(path).index() != id) {
			return false;
		}
	}
	// The path of a declaration has the same number in every file, so that the
	// first file that has it decides.
	std::map<uint32_t, wire::DeclId> first;
	for (const auto &[file, decls] : p_transcript.decls) {
		for (const wire::DeclId &decl : decls) {
			first.emplace(decl.path, decl);
		}
	}
	std::vector<compiler::base::DeclPathId> paths;
	for (const auto &[path, id] : first) {
		wire::Decl decl;
		std::optional<wire::Decl> known;
		const wire::Bytes *bytes = p_transcript.fact(wire::Fact{ wire::Fact::Decl{ id } });
		if (path != paths.size() || !bytes || !wire::decode(*bytes, known) || !known) {
			return false;
		}
		decl = *known;
		if (!decl.parent) {
			paths.push_back(r_tables.decl_paths.root());
			continue;
		}
		compiler::base::DeclStep step;
		step.parent = paths[decl.parent->path];
		step.name = decl.name ? names[*decl.name] : compiler::base::NameId();
		step.kind = kind_of(decl);
		// Of several under one name, the later ones come after the first.
		compiler::base::DeclPathId made = r_tables.decl_paths.intern(step);
		while (std::find(paths.begin(), paths.end(), made) != paths.end()) {
			step.ordinal++;
			made = r_tables.decl_paths.intern(step);
		}
		if (made.index() != path) {
			return false;
		}
		paths.push_back(made);
	}
	return true;
}

} // namespace petrichor::tests
