#include "compiler/types/type.h"

#include <mutex>
#include <optional>
#include <string_view>
#include <unordered_map>

namespace petrichor::compiler::types {

namespace {

constexpr uint32_t NO_ENTRY = 0xFFFFFFFFu;

// The leaves the table makes at construction, at these ids: void, Variant,
// the None literal and the error type, then each BuiltinType in its order.
constexpr uint32_t VOID_ID = 0;
constexpr uint32_t VARIANT_ID = 1;
constexpr uint32_t NONE_LITERAL_ID = 2;
constexpr uint32_t ERROR_ID = 3;
constexpr uint32_t FIRST_BUILTIN_ID = 4;
constexpr uint8_t OBJECT = 24; // The engine's Variant::Type, which BuiltinType skips.

// The flags a type has when any child has them.
constexpr uint16_t INHERITED = CONTAINS_ERROR | CONTAINS_NONE_LITERAL | CONTAINS_PARAMETER | CONTAINS_VARIANT;

// By BuiltinType's value.
const char *const BUILTIN_NAMES[] = {
	nullptr,
	"bool",
	"int",
	"float",
	"String",
	"Vector2",
	"Vector2i",
	"Rect2",
	"Rect2i",
	"Vector3",
	"Vector3i",
	"Transform2D",
	"Vector4",
	"Vector4i",
	"Plane",
	"Quaternion",
	"AABB",
	"Basis",
	"Transform3D",
	"Projection",
	"Color",
	"StringName",
	"NodePath",
	"RID",
	nullptr,
	"Callable",
	"Signal",
	"Dictionary",
	"Array",
	"PackedByteArray",
	"PackedInt32Array",
	"PackedInt64Array",
	"PackedFloat32Array",
	"PackedFloat64Array",
	"PackedStringArray",
	"PackedVector2Array",
	"PackedVector3Array",
	"PackedColorArray",
	"PackedVector4Array",
};
static_assert(sizeof(BUILTIN_NAMES) / sizeof(BUILTIN_NAMES[0]) == size_t(BuiltinType::PackedVector4Array) + 1, "a name for each BuiltinType");

uint64_t mix(uint64_t p_hash, uint64_t p_value) {
	p_hash = (p_hash ^ p_value) * 0xFF51AFD7ED558CCDull;
	return p_hash ^ (p_hash >> 32);
}

// A declaration as spec §8.4 names it: its file's class_name or path, then
// the names of the declarations it is inside and its own, joined by dots.
// The prelude's declarations are the language's standard ones, written by
// their names alone (ConversionError).
void write_declaration(const base::ProjectTables &p_tables, const ClassNames &p_names, base::DeclId p_decl, std::string &r_out) {
	std::vector<std::string_view> inner; // innermost first
	for (base::DeclPathId path = p_decl.path; path.is_valid() && path != p_tables.decl_paths.root();) {
		const base::DeclStep &step = p_tables.decl_paths.step(path);
		inner.push_back(p_tables.names.text(step.name));
		path = step.parent;
	}
	bool first = p_tables.paths.text(p_decl.file) == PRELUDE;
	if (!first) {
		r_out += p_names.file_class(p_decl.file);
	}
	for (auto name = inner.rbegin(); name != inner.rend(); ++name) {
		if (!first) {
			r_out += '.';
		}
		r_out += *name;
		first = false;
	}
}

} // namespace

const char *builtin_name(BuiltinType p_type) {
	return BUILTIN_NAMES[uint8_t(p_type)];
}

struct TypeTable::Storage {
	// A type as a constructor describes it, to be looked up.
	struct Key {
		TypeKind kind = TypeKind::Void;
		uint8_t byte = 0; // Builtin: the BuiltinType; Class: the Origin; Function: async
		uint32_t number = 0; // Function: how many may be left out; Parameter: its index
		base::DeclId decl; // Class of a script, Interface, Struct, Enum, Parameter, Applied
		base::NameId name; // Class of the engine, EngineEnum, Unsupported
		base::NameId owner; // EngineEnum
		const TypeId *children = nullptr;
		uint32_t count = 0;
		const base::NameId *fields = nullptr; // SignalArgs: a name for each child
	};

	struct Entry {
		TypeKind kind = TypeKind::Void;
		uint8_t byte = 0;
		uint16_t flags = 0;
		uint32_t number = 0;
		base::DeclId decl;
		base::NameId name;
		base::NameId owner;
		uint32_t next = NO_ENTRY; // The entry made before it with the same hash.
		base::Fingerprint fingerprint;
		std::vector<TypeId> children;
		std::unique_ptr<base::NameId[]> fields;
	};

	mutable std::mutex mutex;
	base::AppendOnlyTable<Entry> entries;
	// The first proof error() was given; under `mutex`.
	std::optional<base::ErrorReported> error_proof;
	// By the hash of a structure, the last entry made with that hash.
	std::unordered_map<uint64_t, uint32_t> last_by_hash;
	size_t entry_heap_bytes = 0;

	const Entry &operator[](TypeId p_type) const { return entries[p_type.index()]; }

	static Key key_of(TypeKind p_kind, const TypeId *p_children = nullptr, uint32_t p_count = 0) {
		Key made;
		made.kind = p_kind;
		made.children = p_children;
		made.count = p_count;
		return made;
	}

	// Within this process only: ids go into it.
	static uint64_t hash(const Key &p_key) {
		uint64_t mixed = mix(uint64_t(p_key.kind) | uint64_t(p_key.byte) << 8 | uint64_t(p_key.count) << 32, p_key.number);
		mixed = mix(mixed, uint64_t(p_key.decl.file.index()) << 32 | p_key.decl.path.index());
		mixed = mix(mixed, uint64_t(p_key.name.index()) << 32 | p_key.owner.index());
		for (uint32_t i = 0; i < p_key.count; i++) {
			mixed = mix(mixed, uint64_t(p_key.children[i].index()) << 32 | (p_key.fields ? p_key.fields[i].index() : 0));
		}
		return mixed;
	}

	static bool same(const Entry &p_entry, const Key &p_key) {
		if (p_entry.kind != p_key.kind || p_entry.byte != p_key.byte || p_entry.number != p_key.number || p_entry.decl != p_key.decl || p_entry.name != p_key.name || p_entry.owner != p_key.owner || p_entry.children.size() != p_key.count) {
			return false;
		}
		for (uint32_t i = 0; i < p_key.count; i++) {
			if (p_entry.children[i] != p_key.children[i] || (p_key.fields && p_entry.fields[i] != p_key.fields[i])) {
				return false;
			}
		}
		return true;
	}

	uint32_t intern(const base::ProjectTables &p_tables, const Key &p_key) {
		const uint64_t key_hash = hash(p_key);
		std::lock_guard<std::mutex> lock(mutex);
		const auto found = last_by_hash.find(key_hash);
		const uint32_t last = found == last_by_hash.end() ? NO_ENTRY : found->second;
		for (uint32_t at = last; at != NO_ENTRY; at = entries[at].next) {
			if (same(entries[at], p_key)) {
				return at;
			}
		}

		Entry entry;
		entry.kind = p_key.kind;
		entry.byte = p_key.byte;
		entry.number = p_key.number;
		entry.decl = p_key.decl;
		entry.name = p_key.name;
		entry.owner = p_key.owner;
		entry.next = last;
		entry.children.assign(p_key.children, p_key.children + p_key.count);

		// Texts rather than ids, so that the fingerprint is the same in every
		// table and process (base/fingerprint.h).
		base::FingerprintBuilder fingerprint;
		fingerprint.add_u8(uint8_t(p_key.kind));
		switch (p_key.kind) {
			case TypeKind::Builtin:
				fingerprint.add_string(builtin_name(BuiltinType(p_key.byte)));
				break;
			case TypeKind::Class:
				fingerprint.add_u8(p_key.byte);
				fingerprint.add_string(p_key.byte == uint8_t(ClassRef::Origin::Script) ? base::decl_text(p_tables, p_key.decl) : std::string(p_tables.names.text(p_key.name)));
				break;
			case TypeKind::Interface:
			case TypeKind::Struct:
			case TypeKind::Enum:
			case TypeKind::Applied:
				fingerprint.add_string(base::decl_text(p_tables, p_key.decl));
				break;
			case TypeKind::Parameter:
				fingerprint.add_string(base::decl_text(p_tables, p_key.decl));
				fingerprint.add_u32(p_key.number);
				break;
			case TypeKind::EngineEnum:
				fingerprint.add_u8(p_key.owner.is_valid());
				if (p_key.owner.is_valid()) {
					fingerprint.add_string(p_tables.names.text(p_key.owner));
				}
				fingerprint.add_string(p_tables.names.text(p_key.name));
				break;
			case TypeKind::Unsupported:
				fingerprint.add_string(p_tables.names.text(p_key.name));
				break;
			case TypeKind::Function:
				fingerprint.add_u32(p_key.number);
				fingerprint.add_u8(p_key.byte);
				break;
			default:
				break;
		}
		uint32_t flags = 0;
		fingerprint.add_u32(p_key.count);
		for (uint32_t i = 0; i < p_key.count; i++) {
			const Entry &child = (*this)[p_key.children[i]];
			flags |= child.flags & INHERITED;
			fingerprint.add(child.fingerprint);
		}
		if (p_key.fields) {
			entry.fields = std::make_unique<base::NameId[]>(p_key.count);
			for (uint32_t i = 0; i < p_key.count; i++) {
				entry.fields[i] = p_key.fields[i];
				fingerprint.add_string(p_tables.names.text(p_key.fields[i]));
			}
			entry_heap_bytes += p_key.count * sizeof(base::NameId);
		}
		entry.fingerprint = fingerprint.finish();

		switch (p_key.kind) {
			case TypeKind::Error:
				flags |= CONTAINS_ERROR;
				break;
			case TypeKind::NoneLiteral:
				flags |= CONTAINS_NONE_LITERAL;
				break;
			case TypeKind::Parameter:
				flags |= CONTAINS_PARAMETER;
				break;
			case TypeKind::Variant:
				flags |= CONTAINS_VARIANT;
				break;
			case TypeKind::Option: {
				const TypeKind inner = (*this)[p_key.children[0]].kind;
				if (inner == TypeKind::Option || inner == TypeKind::Variant) {
					flags |= TWO_LEVEL;
				}
				break;
			}
			default:
				break;
		}
		entry.flags = uint16_t(flags);

		entry_heap_bytes += entry.children.capacity() * sizeof(TypeId);
		const uint32_t index = entries.append(std::move(entry));
		last_by_hash[key_hash] = index;
		return index;
	}
};

TypeTable::TypeTable(const base::ProjectTables &p_tables) :
		tables_(&p_tables), storage_(std::make_unique<Storage>()) {
	storage_->intern(p_tables, Storage::key_of(TypeKind::Void));
	storage_->intern(p_tables, Storage::key_of(TypeKind::Variant));
	storage_->intern(p_tables, Storage::key_of(TypeKind::NoneLiteral));
	storage_->intern(p_tables, Storage::key_of(TypeKind::Error));
	for (uint8_t value = uint8_t(BuiltinType::Bool); value <= uint8_t(BuiltinType::PackedVector4Array); value++) {
		if (value != OBJECT) {
			Storage::Key key = Storage::key_of(TypeKind::Builtin);
			key.byte = value;
			storage_->intern(p_tables, key);
		}
	}
}

TypeTable::~TypeTable() = default;

TypeId TypeTable::void_type() const {
	return TypeId(VOID_ID);
}

TypeId TypeTable::variant() const {
	return TypeId(VARIANT_ID);
}

TypeId TypeTable::none_literal() const {
	return TypeId(NONE_LITERAL_ID);
}

TypeId TypeTable::builtin(BuiltinType p_type) const {
	const uint8_t value = uint8_t(p_type);
	return TypeId(FIRST_BUILTIN_ID + value - uint32_t(BuiltinType::Bool) - (value > OBJECT ? 1 : 0));
}

TypeId TypeTable::error(base::ErrorReported p_proof) {
	std::lock_guard<std::mutex> lock(storage_->mutex);
	if (!storage_->error_proof) {
		storage_->error_proof = p_proof;
	}
	return TypeId(ERROR_ID);
}

std::optional<base::ErrorReported> TypeTable::reported(TypeId p_type) const {
	if (p_type != TypeId(ERROR_ID)) {
		return std::nullopt;
	}
	std::lock_guard<std::mutex> lock(storage_->mutex);
	return storage_->error_proof;
}

TypeId TypeTable::unsupported(base::NameId p_engine_spelling) {
	Storage::Key key = Storage::key_of(TypeKind::Unsupported);
	key.name = p_engine_spelling;
	return TypeId(storage_->intern(*tables_, key));
}

TypeId TypeTable::class_type(const ClassRef &p_class) {
	Storage::Key key = Storage::key_of(TypeKind::Class);
	key.byte = uint8_t(p_class.origin);
	if (p_class.origin == ClassRef::Origin::Script) {
		key.decl = p_class.script;
	} else {
		key.name = p_class.engine;
	}
	return TypeId(storage_->intern(*tables_, key));
}

TypeId TypeTable::interface_type(base::DeclId p_interface) {
	Storage::Key key = Storage::key_of(TypeKind::Interface);
	key.decl = p_interface;
	return TypeId(storage_->intern(*tables_, key));
}

TypeId TypeTable::struct_type(base::DeclId p_struct) {
	Storage::Key key = Storage::key_of(TypeKind::Struct);
	key.decl = p_struct;
	return TypeId(storage_->intern(*tables_, key));
}

TypeId TypeTable::enum_type(base::DeclId p_enum) {
	Storage::Key key = Storage::key_of(TypeKind::Enum);
	key.decl = p_enum;
	return TypeId(storage_->intern(*tables_, key));
}

TypeId TypeTable::engine_enum(base::NameId p_owner, base::NameId p_name) {
	Storage::Key key = Storage::key_of(TypeKind::EngineEnum);
	key.owner = p_owner;
	key.name = p_name;
	return TypeId(storage_->intern(*tables_, key));
}

TypeId TypeTable::option(TypeId p_inner) {
	return TypeId(storage_->intern(*tables_, Storage::key_of(TypeKind::Option, &p_inner, 1)));
}

TypeId TypeTable::array(TypeId p_element) {
	return TypeId(storage_->intern(*tables_, Storage::key_of(TypeKind::Array, &p_element, 1)));
}

TypeId TypeTable::dictionary(TypeId p_key, TypeId p_value) {
	const TypeId children[] = { p_key, p_value };
	return TypeId(storage_->intern(*tables_, Storage::key_of(TypeKind::Dictionary, children, 2)));
}

TypeId TypeTable::packed_scene(TypeId p_root) {
	return TypeId(storage_->intern(*tables_, Storage::key_of(TypeKind::PackedScene, &p_root, 1)));
}

TypeId TypeTable::result(TypeId p_value, TypeId p_error) {
	const TypeId children[] = { p_value, p_error };
	return TypeId(storage_->intern(*tables_, Storage::key_of(TypeKind::Result, children, 2)));
}

TypeId TypeTable::task(TypeId p_result) {
	return TypeId(storage_->intern(*tables_, Storage::key_of(TypeKind::Task, &p_result, 1)));
}

TypeId TypeTable::settled(TypeId p_value) {
	return TypeId(storage_->intern(*tables_, Storage::key_of(TypeKind::Settled, &p_value, 1)));
}

TypeId TypeTable::function(const FunctionShape &p_shape) {
	std::vector<TypeId> children = p_shape.params;
	children.push_back(p_shape.result);
	Storage::Key key = Storage::key_of(TypeKind::Function, children.data(), uint32_t(children.size()));
	key.byte = uint8_t(p_shape.is_async);
	key.number = p_shape.optional;
	return TypeId(storage_->intern(*tables_, key));
}

TypeId TypeTable::signal(const std::vector<TypeId> &p_params) {
	return TypeId(storage_->intern(*tables_, Storage::key_of(TypeKind::Signal, p_params.data(), uint32_t(p_params.size()))));
}

TypeId TypeTable::signal_args(const std::vector<SignalField> &p_fields) {
	std::vector<TypeId> children;
	std::vector<base::NameId> names;
	children.reserve(p_fields.size());
	names.reserve(p_fields.size());
	for (const SignalField &field : p_fields) {
		children.push_back(field.type);
		names.push_back(field.name);
	}
	Storage::Key key = Storage::key_of(TypeKind::SignalArgs, children.data(), uint32_t(children.size()));
	key.fields = names.data();
	return TypeId(storage_->intern(*tables_, key));
}

TypeId TypeTable::parameter(base::DeclId p_owner, uint32_t p_index) {
	Storage::Key key = Storage::key_of(TypeKind::Parameter);
	key.decl = p_owner;
	key.number = p_index;
	return TypeId(storage_->intern(*tables_, key));
}

TypeId TypeTable::applied(base::DeclId p_generic, const std::vector<TypeId> &p_arguments) {
	Storage::Key key = Storage::key_of(TypeKind::Applied, p_arguments.data(), uint32_t(p_arguments.size()));
	key.decl = p_generic;
	return TypeId(storage_->intern(*tables_, key));
}

TypeKind TypeTable::kind(TypeId p_type) const {
	return (*storage_)[p_type].kind;
}

uint16_t TypeTable::flags(TypeId p_type) const {
	return (*storage_)[p_type].flags;
}

const TypeId *TypeTable::children(TypeId p_type, uint32_t &r_count) const {
	const Storage::Entry &entry = (*storage_)[p_type];
	r_count = uint32_t(entry.children.size());
	return entry.children.data();
}

TypeId TypeTable::child(TypeId p_type, uint32_t p_index) const {
	return (*storage_)[p_type].children[p_index];
}

BuiltinType TypeTable::builtin_of(TypeId p_type) const {
	return BuiltinType((*storage_)[p_type].byte);
}

ClassRef TypeTable::class_of(TypeId p_type) const {
	const Storage::Entry &entry = (*storage_)[p_type];
	return entry.byte == uint8_t(ClassRef::Origin::Script) ? ClassRef::of_script(entry.decl) : ClassRef::of_engine(entry.name);
}

base::DeclId TypeTable::decl_of(TypeId p_type) const {
	return (*storage_)[p_type].decl;
}

uint32_t TypeTable::parameter_index(TypeId p_type) const {
	return (*storage_)[p_type].number;
}

base::NameId TypeTable::engine_owner(TypeId p_type) const {
	return (*storage_)[p_type].owner;
}

base::NameId TypeTable::engine_name(TypeId p_type) const {
	return (*storage_)[p_type].name;
}

FunctionShape TypeTable::function_shape(TypeId p_type) const {
	const Storage::Entry &entry = (*storage_)[p_type];
	return FunctionShape{ std::vector<TypeId>(entry.children.begin(), entry.children.end() - 1), entry.number, entry.children.back(), entry.byte != 0 };
}

std::vector<SignalField> TypeTable::signal_fields(TypeId p_type) const {
	const Storage::Entry &entry = (*storage_)[p_type];
	std::vector<SignalField> fields;
	fields.reserve(entry.children.size());
	for (size_t i = 0; i < entry.children.size(); i++) {
		fields.push_back(SignalField{ entry.fields[i], entry.children[i] });
	}
	return fields;
}

const base::Fingerprint &TypeTable::fingerprint(TypeId p_type) const {
	return (*storage_)[p_type].fingerprint;
}

std::string TypeTable::display(TypeId p_type, const ClassNames &p_names) const {
	// What is left to write, the next on top: text, or a type to write.
	struct Piece {
		std::string_view text;
		std::optional<TypeId> type;
	};
	std::vector<Piece> pieces{ Piece{ {}, p_type } };
	// What follows the head of the type being written, in order.
	std::vector<Piece> rest;
	std::string out;
	while (!pieces.empty()) {
		const Piece piece = pieces.back();
		pieces.pop_back();
		if (!piece.type) {
			out += piece.text;
			continue;
		}
		const Storage::Entry &entry = (*storage_)[*piece.type];
		const std::vector<TypeId> &children = entry.children;
		rest.clear();
		const auto text = [&](std::string_view p_text) { rest.push_back(Piece{ p_text, std::nullopt }); };
		const auto type = [&](TypeId p_child) { rest.push_back(Piece{ {}, p_child }); };
		const auto list = [&](size_t p_count) {
			for (size_t i = 0; i < p_count; i++) {
				if (i > 0) {
					text(", ");
				}
				type(children[i]);
			}
		};
		switch (entry.kind) {
			case TypeKind::Void:
				out += "void";
				break;
			case TypeKind::Builtin:
				out += builtin_name(BuiltinType(entry.byte));
				break;
			case TypeKind::Variant:
				out += "Variant";
				break;
			case TypeKind::Error:
				out += "<error>";
				break;
			case TypeKind::NoneLiteral:
				out += "None";
				break;
			case TypeKind::Unsupported:
				out += tables_->names.text(entry.name);
				break;
			case TypeKind::Class:
				if (entry.byte == uint8_t(ClassRef::Origin::Script)) {
					write_declaration(*tables_, p_names, entry.decl, out);
				} else {
					out += tables_->names.text(entry.name);
				}
				break;
			case TypeKind::Interface:
			case TypeKind::Struct:
			case TypeKind::Enum:
				write_declaration(*tables_, p_names, entry.decl, out);
				break;
			case TypeKind::EngineEnum:
				if (entry.owner.is_valid()) {
					out += tables_->names.text(entry.owner);
					out += '.';
				}
				out += tables_->names.text(entry.name);
				break;
			case TypeKind::Option:
				// Otherwise the ? would belong to the function's result (spec §2.4).
				if (kind(children[0]) == TypeKind::Function) {
					out += '(';
					type(children[0]);
					text(")?");
				} else {
					type(children[0]);
					text("?");
				}
				break;
			case TypeKind::Array:
				out += "Array[";
				list(1);
				text("]");
				break;
			case TypeKind::Dictionary:
				out += "Dictionary[";
				list(2);
				text("]");
				break;
			case TypeKind::PackedScene:
				out += "PackedScene[";
				list(1);
				text("]");
				break;
			case TypeKind::Result:
				out += "Result[";
				list(2);
				text("]");
				break;
			case TypeKind::Task:
				out += "Task[";
				list(1);
				text("]");
				break;
			case TypeKind::Settled:
				out += "Settled[";
				list(1);
				text("]");
				break;
			case TypeKind::Function: {
				out += entry.byte ? "async func(" : "func(";
				const size_t params = children.size() - 1;
				for (size_t i = 0; i < params; i++) {
					if (i > 0) {
						text(", ");
					}
					type(children[i]);
					if (i + entry.number >= params) {
						text(" = ...");
					}
				}
				text(")");
				if (kind(children[params]) != TypeKind::Void) {
					text(" -> ");
					type(children[params]);
				}
				break;
			}
			case TypeKind::Signal:
				out += "Signal(";
				list(children.size());
				text(")");
				break;
			case TypeKind::SignalArgs:
				// Not writable in source (spec §9.6); messages name it as the old
				// compiler did.
				out += "await Signal(";
				for (size_t i = 0; i < children.size(); i++) {
					if (i > 0) {
						text(", ");
					}
					text(tables_->names.text(entry.fields[i]));
					text(": ");
					type(children[i]);
				}
				text(")");
				break;
			case TypeKind::Parameter:
				// Until spec §3.10 settles generics nothing makes one, and the
				// table holds no parameter's name.
				out += "<type parameter " + std::to_string(entry.number) + " of ";
				write_declaration(*tables_, p_names, entry.decl, out);
				out += '>';
				break;
			case TypeKind::Applied:
				write_declaration(*tables_, p_names, entry.decl, out);
				out += '[';
				list(children.size());
				text("]");
				break;
		}
		pieces.insert(pieces.end(), rest.rbegin(), rest.rend());
	}
	return out;
}

uint32_t TypeTable::size() const {
	return storage_->entries.size();
}

size_t TypeTable::heap_bytes() const {
	std::lock_guard<std::mutex> lock(storage_->mutex);
	const size_t map_bytes = storage_->last_by_hash.bucket_count() * sizeof(void *) + storage_->last_by_hash.size() * (sizeof(std::pair<const uint64_t, uint32_t>) + 2 * sizeof(void *));
	return sizeof(Storage) + storage_->entries.heap_bytes() + storage_->entry_heap_bytes + map_bytes;
}

} // namespace petrichor::compiler::types
