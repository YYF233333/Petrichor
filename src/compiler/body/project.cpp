#include "compiler/body/project.h"

#include "compiler/builtin_api.h"
#include "ops/ops.h"

#include <algorithm>
#include <cctype>
#include <cstdio>
#include <iterator>

namespace petrichor::compiler::body {

namespace {

// PropertyInfo usage bits (thirdparty/godot-cpp/gdextension/extension_api-4-8.json:3814-3819).
constexpr uint32_t USAGE_CLASS_IS_ENUM = 65536;
constexpr uint32_t USAGE_NIL_IS_VARIANT = 131072;
constexpr uint8_t VARIANT_NIL = 0;
constexpr uint8_t VARIANT_OBJECT = 24;

const char *const VARIANT_NAMES[] = { "Nil", "bool", "int", "float", "String", "Vector2", "Vector2i", "Rect2", "Rect2i", "Vector3", "Vector3i", "Transform2D", "Vector4", "Vector4i", "Plane", "Quaternion", "AABB", "Basis", "Transform3D", "Projection", "Color", "StringName", "NodePath", "RID", "Object", "Callable", "Signal", "Dictionary", "Array", "PackedByteArray", "PackedInt32Array", "PackedInt64Array", "PackedFloat32Array", "PackedFloat64Array", "PackedStringArray", "PackedVector2Array", "PackedVector3Array", "PackedColorArray", "PackedVector4Array" };

std::string variant_name(const snapshot::EngineType &p_type) {
	if (p_type.variant == VARIANT_OBJECT && !p_type.class_name.empty()) {
		return p_type.class_name;
	}
	return p_type.variant < std::size(VARIANT_NAMES) ? VARIANT_NAMES[p_type.variant] : "?";
}

std::optional<types::BuiltinType> builtin_named(std::string_view p_name) {
	for (uint8_t i = uint8_t(types::BuiltinType::Bool); i <= uint8_t(types::BuiltinType::PackedVector4Array); i++) {
		if (i == 24) {
			continue;
		}
		if (p_name == types::builtin_name(types::BuiltinType(i))) {
			return types::BuiltinType(i);
		}
	}
	return std::nullopt;
}

// The class a class extends: an engine class's parent; for a script class,
// what its `extends` names, or RefCounted for none (spec §2.1 第 1 项); none
// for Object and an `extends` that names nothing, which S3 reports.
std::optional<types::ClassRef> base_class(const snapshot::EngineApiTable &p_engine, const names::GlobalNames &p_names, base::ProjectTables &p_tables, const types::ClassRef &p_class) {
	if (p_class.origin == types::ClassRef::Origin::Engine) {
		const snapshot::EngineClass *cls = p_engine.find_class(p_tables.names.text(p_class.engine));
		if (!cls || cls->parent.empty()) {
			return std::nullopt;
		}
		return types::ClassRef::of_engine(p_tables.names.intern(cls->parent));
	}
	const names::BaseRef base = p_names.base_of(p_class.script);
	switch (base.kind) {
		case names::BaseRef::Kind::Class:
			return base.cls;
		case names::BaseRef::Kind::Default:
			return types::ClassRef::of_engine(p_tables.names.intern("RefCounted"));
		case names::BaseRef::Kind::Unresolved:
			break;
	}
	return std::nullopt;
}

// The utility functions of spec §3.5.3 that the target's API does not list
// (builtin_api.h find_utility() has those): the language's own.
const char *const LANGUAGE_UTILITIES[] = { "len", "char", "ord", "print_debug", "print_stack", "get_stack", "range" };

} // namespace

ProjectDeclarations::ProjectDeclarations(const snapshot::EngineApiTable &p_engine, std::shared_ptr<const names::GlobalNames> p_names, std::vector<File> p_files, types::TypeTable &p_types, base::ProjectTables &p_tables) :
		engine_(&p_engine), names_(std::move(p_names)), files_(std::move(p_files)), types_(&p_types), tables_(&p_tables) {}

const ProjectDeclarations::File *ProjectDeclarations::file(base::FileId p_file) const {
	for (const File &file : files_) {
		if (file.outline->file == p_file) {
			return &file;
		}
	}
	return nullptr;
}

std::optional<types::ClassRef> ProjectDeclarations::base_of(const types::ClassRef &p_class) {
	return base_class(*engine_, *names_, *tables_, p_class);
}

bool ProjectDeclarations::derives(types::ClassRef p_class, types::ClassRef p_base) {
	// A cycle of extends is reported by the declaration half; it ends here
	// after as many steps as there are classes.
	for (uint32_t steps = 0; steps < 4096; steps++) {
		if (p_class == p_base) {
			return true;
		}
		const std::optional<types::ClassRef> base = base_of(p_class);
		if (!base) {
			return false;
		}
		p_class = *base;
	}
	return false;
}

Read<ClassFacts> ProjectDeclarations::class_facts(const types::ClassRef &p_class) {
	ClassFacts facts;
	facts.cls = p_class;
	facts.base = base_of(p_class);
	types::ClassRef native = p_class;
	for (uint32_t steps = 0; native.origin == types::ClassRef::Origin::Script && steps < 4096; steps++) {
		const std::optional<types::ClassRef> base = base_of(native);
		native = base ? *base : types::ClassRef::of_engine(tables_->names.intern("Object"));
	}
	facts.native_base = native.engine;
	facts.holds = derives(native, types::ClassRef::of_engine(tables_->names.intern("RefCounted")));
	if (p_class.origin == types::ClassRef::Origin::Engine) {
		const snapshot::EngineClass *cls = engine_->find_class(tables_->names.text(p_class.engine));
		facts.is_abstract = !cls || !cls->can_instantiate;
	} else if (const File *f = file(p_class.script.file)) {
		const uint32_t decl = f->outline->find(p_class.script);
		const outline::ClassHeader *header = decl != outline::NONE && f->outline->decls[decl].class_header != outline::NONE ? &f->outline->classes[f->outline->decls[decl].class_header] : nullptr;
		facts.is_abstract = header && header->is_abstract;
		if (header && facts.base && facts.base->origin == types::ClassRef::Origin::Script) {
			// Its creation runs its bases' initializers and _init, and its calls
			// on self dispatch to overrides (spec §5.1.1, §8.2.1 第 1 项): none
			// of which the first step makes.
			const std::optional<types::TypeId> reported = known(*f, header->base.node);
			facts.refused = reported ? *reported : report(*f, header->base.node, "Extending a script class is not checked yet.");
		}
	}
	return facts;
}

Read<WrittenType> ProjectDeclarations::written_type(base::FileId p_file, syntax::NodeIndex p_type) {
	const File *f = file(p_file);
	WrittenType result;
	if (!f) {
		result.error = "The file of this type is not loaded.";
		return result;
	}
	const syntax::SyntaxTree &tree = f->parsed->tree;
	const syntax::TokenArray &tokens = f->parsed->tokens;
	// Types nest as deep as the source allows (spec §2.7), and are walked by
	// an explicit stack: each frame resolves its arguments first.
	struct Frame {
		syntax::NodeIndex node;
		std::vector<types::TypeId> args;
		bool entered = false;
	};
	std::vector<Frame> stack = { { p_type, {}, false } };
	std::optional<types::TypeId> done;
	while (!stack.empty()) {
		Frame &frame = stack.back();
		const syntax::NodeKind kind = tree.kind(frame.node);
		if (kind != syntax::NodeKind::TypeName && kind != syntax::NodeKind::ParenType) {
			result.error = "This kind of type is not checked yet.";
			return result;
		}
		if (!frame.entered) {
			frame.entered = true;
			std::vector<syntax::NodeIndex> children;
			const auto add = [&](syntax::NodeIndex p_node) {
				for (syntax::NodeIndex child : tree.children(p_node)) {
					if (tree.kind(child) != syntax::NodeKind::Error) {
						children.push_back(child);
					}
				}
			};
			add(frame.node);
			if (kind == syntax::NodeKind::TypeName) {
				// Of a path's segments only the last takes arguments so far.
				const std::vector<syntax::NodeIndex> segments = std::move(children);
				children.clear();
				for (syntax::NodeIndex segment : segments) {
					if (!children.empty() || tree.kind(segment) != syntax::NodeKind::TypeSegment) {
						result.error = "This kind of type is not checked yet.";
						return result;
					}
					add(segment);
				}
			}
			for (auto child = children.rbegin(); child != children.rend(); ++child) {
				stack.push_back({ *child, {}, false });
			}
			if (!children.empty()) {
				continue;
			}
		}
		types::TypeId type = types_->void_type();
		if (kind == syntax::NodeKind::ParenType) {
			type = frame.args.at(0);
		} else {
			std::string name;
			for (syntax::TokenIndex token : syntax::dotted_name(tree, frame.node)) {
				name += (name.empty() ? "" : ".") + std::string(tokens.text(token));
			}
			const auto arity = [&](size_t p_count) {
				if (frame.args.size() != p_count) {
					result.error = "\"" + name + "\" takes " + std::to_string(p_count) + " type argument" + (p_count == 1 ? "" : "s") + ".";
					return false;
				}
				return true;
			};
			const std::optional<types::BuiltinType> builtin = builtin_named(name);
			if (name == "void") {
				if (!arity(0)) {
					return result;
				}
				type = types_->void_type();
			} else if (name == "Variant") {
				if (!arity(0)) {
					return result;
				}
				type = types_->variant();
			} else if (builtin && *builtin != types::BuiltinType::Array && *builtin != types::BuiltinType::Dictionary) {
				if (!arity(0)) {
					return result;
				}
				type = types_->builtin(*builtin);
			} else if (name == "Task") {
				if (!arity(1)) {
					return result;
				}
				type = types_->task(frame.args[0]);
			} else {
				const base::NameId id = tables_->names.find(name);
				const std::vector<names::GlobalName> *meanings = id.is_valid() ? &names_->lookup(id) : nullptr;
				const names::GlobalName *meaning = meanings && meanings->size() == 1 ? &meanings->front() : nullptr;
				if (!meaning || (meaning->kind != names::GlobalName::Kind::Class && meaning->kind != names::GlobalName::Kind::EngineClass)) {
					result.error = meanings && !meanings->empty() ? "The type \"" + name + "\" is not checked yet." : "\"" + name + "\" is not a type.";
					return result;
				}
				if (!arity(0)) {
					return result;
				}
				type = types_->class_type(meaning->cls);
			}
		}
		const uint8_t options = tree.attrs(frame.node);
		for (uint8_t i = 0; i < options; i++) {
			type = types_->option(type);
		}
		stack.pop_back();
		if (stack.empty()) {
			done = type;
		} else {
			stack.back().args.push_back(type);
		}
	}
	result.type = done;
	return result;
}

std::optional<types::TypeId> ProjectDeclarations::known(const File &p_file, syntax::NodeIndex p_node) const {
	for (const Known &k : known_) {
		if (k.file == p_file.outline->file && k.node == p_node) {
			return k.type;
		}
	}
	return std::nullopt;
}

types::TypeId ProjectDeclarations::remember(const File &p_file, syntax::NodeIndex p_node, types::TypeId p_type) {
	known_.push_back({ p_file.outline->file, p_node, p_type });
	return p_type;
}

types::TypeId ProjectDeclarations::report(const File &p_file, syntax::NodeIndex p_node, const std::string &p_message) {
	const base::Location location = { p_file.outline->file, p_file.parsed->text().fingerprint(), p_file.parsed->tree.span(p_file.parsed->tokens, p_node) };
	return remember(p_file, p_node, types_->error(diagnostics_.error(location, p_message)));
}

types::TypeId ProjectDeclarations::resolve_or_report(const File &p_file, syntax::NodeIndex p_type, bool p_void_allowed, bool p_checked) {
	// Each declaration's type is resolved, and its error reported, once.
	if (const std::optional<types::TypeId> type = known(p_file, p_type)) {
		return *type;
	}
	const WrittenType written = std::get<WrittenType>(written_type(p_file.outline->file, p_type));
	if (!written.type) {
		return report(p_file, p_type, written.error);
	}
	if (types_->kind(*written.type) == types::TypeKind::Void) {
		return p_void_allowed ? remember(p_file, p_type, *written.type) : report(p_file, p_type, "A value cannot have the type void.");
	}
	if (p_checked && !first_step_type(*types_, *written.type)) {
		const std::string_view text = p_file.parsed->text().text();
		const base::Span span = p_file.parsed->tree.span(p_file.parsed->tokens, p_type);
		return report(p_file, p_type, "The type \"" + std::string(text.substr(span.begin, span.size())) + "\" is not checked yet.");
	}
	return remember(p_file, p_type, *written.type);
}

types::TypeId ProjectDeclarations::declared_type(const File &p_file, uint32_t p_decl) {
	const outline::Decl &decl = p_file.outline->decls[p_decl];
	if (decl.type.node != syntax::NO_NODE) {
		return resolve_or_report(p_file, decl.type.node, false);
	}
	// No written type: the initializer's type with no target (spec §3.2.2
	// via §3.2.3), which this half reads off a literal alone so far.
	if (const std::optional<types::TypeId> type = known(p_file, decl.node)) {
		return *type;
	}
	const syntax::SyntaxTree &tree = p_file.parsed->tree;
	for (uint32_t i = 0; i < decl.body_count; i++) {
		const outline::BodyRef &body = p_file.outline->bodies[decl.first_body + i];
		if (body.id.role != base::BodyRole::Initializer) {
			continue;
		}
		if (tree.kind(body.root) == syntax::NodeKind::Literal) {
			switch (p_file.parsed->tokens.kind(tree.begin_token(body.root))) {
				case syntax::TokenKind::Int:
					return remember(p_file, decl.node, types_->builtin(types::BuiltinType::Int));
				case syntax::TokenKind::Float:
					return report(p_file, decl.node, "The type \"float\" is not checked yet.");
				case syntax::TokenKind::True:
				case syntax::TokenKind::False:
					return remember(p_file, decl.node, types_->builtin(types::BuiltinType::Bool));
				default:
					break;
			}
		}
		return report(p_file, decl.node, "A member's type is inferred only from a literal so far; write its type.");
	}
	return report(p_file, decl.node, "A variable without an initializer must have a written type.");
}

std::optional<Member> ProjectDeclarations::script_member(const File &p_file, uint32_t p_decl, base::NameId p_name) {
	const outline::Outline &out = *p_file.outline;
	std::vector<uint32_t> found;
	for (uint32_t child : out.children(p_decl)) {
		const outline::Decl &decl = out.decls[child];
		const bool member = decl.kind == base::DeclKind::Var || decl.kind == base::DeclKind::Const || decl.kind == base::DeclKind::Func || decl.kind == base::DeclKind::Signal;
		if (member && decl.name == p_name) {
			found.push_back(child);
		}
	}
	if (found.empty()) {
		return std::nullopt;
	}
	const outline::Decl &decl = out.decls[found[0]];
	Member member;
	member.owner = types::ClassRef::of_script(out.decls[p_decl].id);
	member.decl = decl.id;
	member.is_static = (decl.flags & outline::STATIC) != 0;
	switch (decl.kind) {
		case base::DeclKind::Var: {
			member.kind = Member::Kind::Var;
			member.type = declared_type(p_file, found[0]);
			bool accessors = decl.setter_function.is_valid() || decl.getter_function.is_valid();
			for (uint32_t i = 0; i < decl.body_count; i++) {
				const base::BodyRole role = out.bodies[decl.first_body + i].id.role;
				accessors = accessors || role == base::BodyRole::Setter || role == base::BodyRole::Getter;
			}
			member.backing_slot = !accessors;
		} break;
		case base::DeclKind::Const:
			member.kind = Member::Kind::Const;
			member.type = declared_type(p_file, found[0]);
			break;
		case base::DeclKind::Func: {
			member.kind = Member::Kind::Method;
			Signature &signature = member.signature;
			for (uint32_t i = 0; i < decl.param_count; i++) {
				const outline::Param &param = out.params[decl.first_param + i];
				types::TypeId type = types_->void_type();
				if (param.type.node != syntax::NO_NODE && !param.rest) {
					type = resolve_or_report(p_file, param.type.node, false);
				} else {
					// A parameter's type without `: T` comes from a default or a
					// function type (spec §3.2.2), which the first step does not
					// read.
					const std::optional<types::TypeId> reported = known(p_file, param.node);
					type = reported ? *reported : report(p_file, param.node, param.rest ? "A rest parameter is not checked yet." : "A parameter without a written type is not checked yet.");
				}
				signature.params.push_back({ param.name, type, param.default_body != outline::NONE });
				signature.rest = signature.rest || param.rest;
			}
			// A function without `->` returns nothing (spec §2.2).
			signature.result = decl.type.node != syntax::NO_NODE ? resolve_or_report(p_file, decl.type.node, true) : types_->void_type();
			signature.is_async = (decl.flags & outline::ASYNC) != 0;
			signature.is_static = member.is_static;
		} break;
		default: {
			member.kind = Member::Kind::Signal;
			std::vector<types::TypeId> params;
			for (uint32_t i = 0; i < decl.param_count; i++) {
				const outline::Param &param = out.params[decl.first_param + i];
				// Checked where the signal is awaited.
				params.push_back(param.type.node != syntax::NO_NODE ? resolve_or_report(p_file, param.type.node, false, false) : types_->variant());
			}
			member.type = types_->signal(params);
		} break;
	}
	if (found.size() > 1) {
		// A name declared more than once in a class means none of them: each
		// later declaration is reported, once, and the name reads as the error
		// type, so that no code built on it is taken as checked.
		const syntax::SyntaxTree &tree = p_file.parsed->tree;
		const syntax::TokenArray &tokens = p_file.parsed->tokens;
		const auto at_name = [&](const outline::Decl &p_decl) -> base::Location {
			const syntax::TokenIndex name = syntax::name_token(tree, tokens, p_decl.node);
			const base::Span span = name == syntax::NO_TOKEN ? tree.span(tokens, p_decl.node) : base::Span{ tokens.offset(name), tokens.offset(name) + uint32_t(tokens.text(name).size()) };
			return { p_file.outline->file, p_file.parsed->text().fingerprint(), span };
		};
		types::TypeId error = types_->void_type();
		for (size_t i = 1; i < found.size(); i++) {
			const outline::Decl &again = out.decls[found[i]];
			const std::optional<types::TypeId> reported = known(p_file, again.node);
			const std::string message = "\"" + std::string(tables_->names.text(p_name)) + "\" is already declared in this class.";
			error = reported ? *reported : remember(p_file, again.node, types_->error(diagnostics_.error(at_name(again), message, { { at_name(decl), "It is declared here first." } })));
		}
		member.type = error;
		if (member.kind == Member::Kind::Method) {
			member.signature.result = error;
		}
	}
	return member;
}

types::TypeId ProjectDeclarations::engine_type(const snapshot::EngineType &p_type, bool p_result) {
	if (p_type.variant == VARIANT_NIL) {
		return (p_type.usage & USAGE_NIL_IS_VARIANT) || !p_result ? types_->variant() : types_->void_type();
	}
	if (p_type.variant == VARIANT_OBJECT) {
		const std::string name = p_type.class_name.empty() ? "Object" : p_type.class_name;
		return types_->class_type(types::ClassRef::of_engine(tables_->names.intern(name)));
	}
	if (p_type.variant == uint8_t(types::BuiltinType::Int) && (p_type.usage & USAGE_CLASS_IS_ENUM) && !p_type.class_name.empty()) {
		const size_t dot = p_type.class_name.rfind('.');
		const base::NameId owner = dot == std::string::npos ? base::NameId() : tables_->names.intern(p_type.class_name.substr(0, dot));
		return types_->engine_enum(owner, tables_->names.intern(dot == std::string::npos ? p_type.class_name : p_type.class_name.substr(dot + 1)));
	}
	if (p_type.variant < std::size(VARIANT_NAMES)) {
		return types_->builtin(types::BuiltinType(p_type.variant));
	}
	return types_->unsupported(tables_->names.intern(variant_name(p_type)));
}

std::optional<Member> ProjectDeclarations::engine_member(const std::string &p_class, base::NameId p_name) {
	const std::string_view name = tables_->names.text(p_name);
	for (const snapshot::EngineClass *cls = engine_->find_class(p_class); cls; cls = cls->parent.empty() ? nullptr : engine_->find_class(cls->parent)) {
		const types::ClassRef owner = types::ClassRef::of_engine(tables_->names.intern(cls->name));
		for (const snapshot::EngineMethod &method : cls->methods) {
			if (method.name != name) {
				continue;
			}
			Member member;
			member.kind = Member::Kind::EngineMethod;
			member.owner = owner;
			member.is_static = method.is_static;
			member.is_virtual = method.is_virtual;
			member.hash = method.hash;
			member.non_null = builtin::returns_non_null(cls->name, method.name);
			Signature &signature = member.signature;
			for (size_t i = 0; i < method.params.size(); i++) {
				const snapshot::EngineParam &param = method.params[i];
				signature.params.push_back({ tables_->names.intern(param.name), engine_type(param.type, false), i >= method.params.size() - method.default_count });
			}
			signature.rest = method.is_vararg;
			signature.result = engine_type(method.return_type, true);
			const bool object_result = types_->kind(*signature.result) == types::TypeKind::Class;
			if (object_result && !member.non_null) {
				signature.result = types_->option(*signature.result);
			}
			signature.is_static = method.is_static;
			// The rule of ops::ENGINE_CALL (ops.txt engine-call) covers bool and
			// object arguments and int, bool, object and void results. An int
			// argument needs the width the engine converts it to, which the
			// snapshot does not record yet (EngineParam has no metadata).
			if (method.is_vararg) {
				member.call_gap = "it takes varargs";
			}
			for (size_t i = 0; i < method.params.size() && member.call_gap.empty(); i++) {
				const uint8_t variant = method.params[i].type.variant;
				if (variant != uint8_t(types::BuiltinType::Bool) && variant != VARIANT_OBJECT) {
					member.call_gap = "its argument " + method.params[i].name + " is " + variant_name(method.params[i].type);
				}
			}
			const types::TypeKind result = types_->kind(*signature.result);
			if (member.call_gap.empty() && object_result && !member.non_null) {
				member.call_gap = "it can return null";
			}
			if (member.call_gap.empty() && result != types::TypeKind::Void && !object_result && result != types::TypeKind::Builtin) {
				member.call_gap = "it returns " + variant_name(method.return_type);
			}
			if (member.call_gap.empty() && result == types::TypeKind::Builtin && types_->builtin_of(*signature.result) != types::BuiltinType::Int && types_->builtin_of(*signature.result) != types::BuiltinType::Bool) {
				member.call_gap = "it returns " + variant_name(method.return_type);
			}
			return member;
		}
		for (const snapshot::EngineProperty &property : cls->properties) {
			if (property.name == name) {
				Member member;
				member.kind = Member::Kind::EngineProperty;
				member.owner = owner;
				member.type = engine_type(property.type, true);
				return member;
			}
		}
		for (const snapshot::EngineSignal &signal : cls->signals) {
			if (signal.name == name) {
				Member member;
				member.kind = Member::Kind::EngineSignal;
				member.owner = owner;
				std::vector<types::TypeId> params;
				for (const snapshot::EngineParam &param : signal.params) {
					params.push_back(engine_type(param.type, false));
				}
				member.type = types_->signal(params);
				return member;
			}
		}
	}
	return std::nullopt;
}

Read<std::optional<Member>> ProjectDeclarations::member(const types::ClassRef &p_class, base::NameId p_name) {
	types::ClassRef at = p_class;
	for (uint32_t steps = 0; steps < 4096; steps++) {
		if (at.origin == types::ClassRef::Origin::Engine) {
			return engine_member(std::string(tables_->names.text(at.engine)), p_name);
		}
		if (const File *f = file(at.script.file)) {
			const uint32_t decl = f->outline->find(at.script);
			if (decl != outline::NONE) {
				if (std::optional<Member> found = script_member(*f, decl, p_name)) {
					return found;
				}
			}
		}
		const std::optional<types::ClassRef> base = base_of(at);
		if (!base) {
			break;
		}
		at = *base;
	}
	return std::optional<Member>();
}

Read<std::optional<Global>> ProjectDeclarations::global(base::NameId p_name) {
	Global global;
	global.name = p_name;
	const std::vector<names::GlobalName> &meanings = names_->lookup(p_name);
	if (meanings.size() == 1 && (meanings.front().kind == names::GlobalName::Kind::Class || meanings.front().kind == names::GlobalName::Kind::EngineClass)) {
		global.kind = Global::Kind::Class;
		global.cls = meanings.front().cls;
		return std::optional<Global>(global);
	}
	const std::string_view text = tables_->names.text(p_name);
	const bool language = std::find(std::begin(LANGUAGE_UTILITIES), std::end(LANGUAGE_UTILITIES), text) != std::end(LANGUAGE_UTILITIES);
	if (language || builtin::find_utility(text)) {
		global.kind = Global::Kind::Utility;
		return std::optional<Global>(global);
	}
	return std::optional<Global>();
}

Read<bool> ProjectDeclarations::keeps_value(types::TypeId p_from, types::TypeId p_to) {
	// Spec §2.6.2 第 3 项: S ≤ T, and A ⊑ B under one Option or Task.
	for (;;) {
		if (p_from == p_to) {
			return true;
		}
		const types::TypeKind from = types_->kind(p_from);
		const types::TypeKind to = types_->kind(p_to);
		if (from == types::TypeKind::Class && to == types::TypeKind::Class) {
			return derives(types_->class_of(p_from), types_->class_of(p_to));
		}
		if (from != to || (from != types::TypeKind::Option && from != types::TypeKind::Task)) {
			return false;
		}
		p_from = types_->child(p_from, 0);
		p_to = types_->child(p_to, 0);
	}
}

Read<std::optional<types::TypeId>> ProjectDeclarations::converts(types::TypeId p_from, types::TypeId p_to) {
	// Spec §3.1.1: an upcast, int to float, or aligning Option layers (n ≤ m,
	// then the payload converts and m - n layers are added).
	if (types_->kind(p_from) == types::TypeKind::NoneLiteral) {
		return types_->kind(p_to) == types::TypeKind::Option ? std::optional<types::TypeId>(p_to) : std::nullopt;
	}
	uint32_t n = 0, m = 0;
	types::TypeId from = p_from, to = p_to;
	for (; types_->kind(from) == types::TypeKind::Option; n++) {
		from = types_->child(from, 0);
	}
	for (; types_->kind(to) == types::TypeKind::Option; m++) {
		to = types_->child(to, 0);
	}
	if (n > m) {
		return std::optional<types::TypeId>();
	}
	if (std::get<bool>(keeps_value(from, to))) {
		return std::optional<types::TypeId>(p_to);
	}
	const bool widen = types_->kind(from) == types::TypeKind::Builtin && types_->kind(to) == types::TypeKind::Builtin && types_->builtin_of(from) == types::BuiltinType::Int && types_->builtin_of(to) == types::BuiltinType::Float;
	return widen ? std::optional<types::TypeId>(p_to) : std::nullopt;
}

std::string ProjectSpelling::script_class(base::DeclId p_class) const {
	std::vector<base::DeclPathId> steps;
	for (base::DeclPathId at = p_class.path; tables_.decl_paths.step(at).parent.is_valid(); at = tables_.decl_paths.step(at).parent) {
		steps.push_back(at);
	}
	std::string text = "script.";
	const base::NameId class_name = names_.class_name_of(p_class.file);
	if (class_name.is_valid()) {
		text += tables_.names.text(class_name);
	} else {
		// The file's path, which is unique in the project, written as one
		// identifier segment: `in` is a keyword, so no class_name is it.
		text += "in.";
		const std::string_view path = tables_.paths.text(p_class.file);
		for (size_t i = 0; i < path.size(); i++) {
			const unsigned char c = static_cast<unsigned char>(path[i]);
			if (std::isalpha(c) || (i > 0 && std::isdigit(c))) {
				text += char(c);
			} else {
				char hex[4];
				std::snprintf(hex, sizeof(hex), "_%02x", c);
				text += hex;
			}
		}
	}
	for (auto at = steps.rbegin(); at != steps.rend(); ++at) {
		text += "." + std::string(tables_.names.text(tables_.decl_paths.step(*at).name));
	}
	return text;
}

std::string ProjectSpelling::class_name(const types::ClassRef &p_class) const {
	if (p_class.origin == types::ClassRef::Origin::Engine) {
		return std::string(tables_.names.text(p_class.engine));
	}
	return script_class(p_class.script);
}

std::string ProjectSpelling::member_name(base::DeclId p_member) const {
	const base::DeclStep &step = tables_.decl_paths.step(p_member.path);
	return script_class({ p_member.file, step.parent }) + "." + std::string(tables_.names.text(step.name));
}

std::string ProjectSpelling::entry_name(const core_e::EntryRef &p_entry) const {
	switch (p_entry.role) {
		case core_e::EntryRef::Role::Body:
			return member_name(p_entry.decl);
		case core_e::EntryRef::Role::Create:
			return script_class(p_entry.decl) + ".class.new";
		case core_e::EntryRef::Role::Initializer:
		case core_e::EntryRef::Role::HostBridge: {
			const base::DeclStep &step = tables_.decl_paths.step(p_entry.decl.path);
			const char *role = p_entry.role == core_e::EntryRef::Role::Initializer ? ".var." : ".extends.";
			return script_class({ p_entry.decl.file, step.parent }) + role + std::string(tables_.names.text(step.name));
		}
	}
	return "?";
}

std::optional<types::ClassRef> ProjectSpelling::base(const types::ClassRef &p_class) const {
	return base_class(engine_, names_, tables_, p_class);
}

std::optional<types::ClassRef> ProjectSpelling::engine_class(std::string_view p_name) const {
	if (!engine_.find_class(p_name)) {
		return std::nullopt;
	}
	return types::ClassRef::of_engine(tables_.names.intern(p_name));
}

} // namespace petrichor::compiler::body
