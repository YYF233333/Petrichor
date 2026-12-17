#include "compiler/checker_internal.h"

namespace petrichor::compiler::checking {

/* Declarations */

// Whether a declaration of this class cannot take the name, which a member,
// constant, signal or function has, or an enum, enum value or inner class of
// a base class of this language (spec §4.1). With `p_function` the
// declaration is a function, which may override one. The class's own types
// are checked once all else is declared.
bool Checker::name_taken(const std::string &p_name, bool p_function) const {
	if (member_index.count(p_name) || static_index.count(p_name) || constant_index.count(p_name) || signal_index.count(p_name) || (!p_function && function_index.count(p_name))) {
		return true;
	}
	const auto names = [&](const EnumDecl *p_decl) { return p_decl->name == p_name || (p_decl->name.empty() && p_decl->find(p_name) >= 0); };
	return cls.base && (std::any_of(cls.base->all_enums.begin(), cls.base->all_enums.end(), names) || !inner_class_path(cls.base_script, p_name).empty());
}

void Checker::declare_members() {
	for (size_t i = 0; i < cls.members.size(); i++) {
		VarDecl &member = cls.members[i];
		if (name_taken(member.name)) {
			error(member.name_token, "The member \"" + member.name + "\" is already declared.");
			continue;
		}
		member_index[member.name] = int(cls.all_members.size());
		cls.all_members.push_back(&member);
		refer(member.name_token, script_id(options.path, member.name), SymbolKind::Property);
	}
	for (VarDecl &variable : cls.static_vars) {
		if (name_taken(variable.name)) {
			error(variable.name_token, "The member \"" + variable.name + "\" is already declared.");
			continue;
		}
		static_index[variable.name] = int(cls.all_static_vars.size());
		cls.all_static_vars.push_back(&variable);
		refer(variable.name_token, script_id(options.path, variable.name), SymbolKind::Property);
	}
}

// Every function's name, before any type is resolved, which may need a
// class of this file that uses them (spec §4.1).
void Checker::declare_functions() {
	std::unordered_set<std::string> own_functions;
	for (FuncDecl &fn : cls.functions) {
		if (!own_functions.insert(fn.name).second || name_taken(fn.name, true)) {
			error(fn.name_token, "\"" + fn.name + "\" is already declared.");
			continue;
		}
		const auto found = function_index.find(fn.name);
		if (found == function_index.end()) {
			function_index[fn.name] = int(cls.all_functions.size());
			cls.all_functions.push_back(&fn);
		} else {
			cls.all_functions[found->second] = &fn;
		}
	}
}

// Whether the function is the one its name was declared for.
bool Checker::is_declared(const FuncDecl &p_function) const {
	const auto found = function_index.find(p_function.name);
	return found != function_index.end() && cls.all_functions[found->second] == &p_function;
}

/* Annotations (spec §2.3) */

// A number of @export_range as GDScript writes it into the hint string,
// having converted it to float (modules/gdscript/gdscript_analyzer.cpp:1700-1722,
// core/variant/variant.cpp:1605-1606): 0.0, -5.0, 0.1.
std::string Checker::number_text(const ConstValue &p_value) {
	std::ostringstream stream;
	stream.imbue(std::locale::classic());
	stream << std::setprecision(15) << (p_value.kind == ConstValue::Kind::Int ? double(p_value.i) : p_value.f);
	std::string text = stream.str();
	if (text.find_first_of(".einf") == std::string::npos) {
		text += ".0";
	}
	return text;
}

// An argument of an annotation, which the compiler must know (spec §2.3,
// §4.5); null after reporting.
const ConstValue *Checker::annotation_argument(Expr &r_arg) {
	const bool was_in_constant = in_constant;
	in_constant = true;
	const Type type = check_value(r_arg);
	in_constant = was_in_constant;
	if (type.is_error()) {
		return nullptr;
	}
	if (!r_arg.constant) {
		require_constant(r_arg);
		return nullptr;
	}
	if (!r_arg.constant->is_known()) {
		const std::string why = why_unknown(r_arg.constant.get());
		error(r_arg.range, "An annotation argument must be known at compile time" + (why.empty() ? ", and this one is computed when the class loads." : "." + why));
		return nullptr;
	}
	return r_arg.constant.get();
}

struct HintAnnotation {
	const char *name;
	uint32_t hint;
	const char *target;
	uint32_t least;
	uint32_t most;
};

const HintAnnotation HINT_ANNOTATIONS[] = {
	{ "export", 0, nullptr, 0, 0 },
	{ "export_storage", 0, nullptr, 0, 0 },
	{ "export_enum", 2, "int and String", 1, UINT32_MAX },
	{ "export_file", 13, "String", 0, UINT32_MAX },
	{ "export_file_path", 44, "String", 0, UINT32_MAX },
	{ "export_dir", 14, "String", 0, 0 },
	{ "export_global_file", 15, "String", 0, UINT32_MAX },
	{ "export_global_dir", 16, "String", 0, 0 },
	{ "export_multiline", 18, "String and Dictionary", 0, UINT32_MAX },
	{ "export_placeholder", 20, "String", 1, 1 },
	{ "export_range", 1, "int and float", 2, UINT32_MAX },
	{ "export_exp_easing", 4, "int and float", 0, UINT32_MAX },
	{ "export_color_no_alpha", 21, "Color", 0, 0 },
	{ "export_node_path", 26, "NodePath", 0, UINT32_MAX },
	{ "export_flags", 6, "int and float", 1, UINT32_MAX },
	{ "export_flags_2d_render", 7, "int and float", 0, 0 },
	{ "export_flags_2d_physics", 8, "int and float", 0, 0 },
	{ "export_flags_2d_navigation", 9, "int and float", 0, 0 },
	{ "export_flags_3d_render", 10, "int and float", 0, 0 },
	{ "export_flags_3d_physics", 11, "int and float", 0, 0 },
	{ "export_flags_3d_navigation", 12, "int and float", 0, 0 },
	{ "export_flags_avoidance", 37, "int and float", 0, 0 },
};

static const HintAnnotation *hint_annotation(const std::string &p_name) {
	for (const HintAnnotation &annotation : HINT_ANNOTATIONS) {
		if (p_name == annotation.name) {
			return &annotation;
		}
	}
	return nullptr;
}

bool Checker::fits(std::string_view p_target, const Type &p_type) {
	const std::string type = p_type.to_string();
	for (;;) {
		const size_t end = p_target.find(" and ");
		if (p_target.substr(0, end) == type) {
			return true;
		}
		if (end == std::string_view::npos) {
			return false;
		}
		p_target.remove_prefix(end + 5);
	}
}

// An annotation that gives the inspector a hint, its arguments joined by
// commas into the hint string, each a String, or for @export_range numbers
// first. On an Array[T] or a packed array it applies to the elements, and
// the hint string says so (modules/gdscript/gdscript_parser.cpp:4679-4739,
// 4752-4761, 4979-4989).
void Checker::check_hint(VarDecl &r_member, const Annotation &p_annotation, const HintAnnotation &p_hint) {
	const std::string name = "@" + p_annotation.name;
	if (!p_hint.target) {
		if (!p_annotation.args.empty()) {
			error(p_annotation.range, name + " takes no arguments.");
		}
		if (p_annotation.name == "export_storage") {
			r_member.usage = 2; // PROPERTY_USAGE_STORAGE
		}
		return;
	}
	const std::optional<Type> element = element_of(r_member.type);
	const bool of_elements = element && element->kind != TypeKind::Variant;
	const Type &target = of_elements ? *element : r_member.type;
	if (!fits(p_hint.target, target)) {
		error(p_annotation.range, name + " applies to " + p_hint.target + ", not " + r_member.type.error_text() + ".");
		return;
	}
	const size_t count = p_annotation.args.size();
	if (p_hint.hint == 18 && count > 0 && !builtin::ENGINE_CAPS.multiline_takes_hint_args) {
		error(p_annotation.range, "The arguments of @export_multiline need Godot 4.6.");
		return;
	}
	if (count < p_hint.least || count > p_hint.most) {
		if (p_hint.hint == 1) {
			error(p_annotation.range, "@export_range takes a minimum, a maximum and an optional step.");
		} else if (p_hint.least == 1 && p_hint.most == UINT32_MAX) {
			error(p_annotation.range, name + (p_hint.hint == 2 ? " takes the names of the values." : " takes at least one argument."));
		} else {
			error(p_annotation.range, name + (p_hint.most == 0 ? " takes no arguments." : " takes one argument."));
		}
		return;
	}
	std::string hint;
	size_t numbers = 0;
	for (size_t i = 0; i < count; i++) {
		const Expr &arg = *p_annotation.args[i];
		const ConstValue *value = annotation_argument(*p_annotation.args[i]);
		if (!value) {
			return;
		}
		const bool number = value->kind == ConstValue::Kind::Int || value->kind == ConstValue::Kind::Float;
		if (p_hint.hint == 1 && (number ? numbers < i : value->kind != ConstValue::Kind::String)) {
			error(arg.range, "@export_range takes numbers, then options such as \"or_greater\".");
			return;
		}
		if (p_hint.hint != 1 && value->kind != ConstValue::Kind::String) {
			error(arg.range, name + " takes strings.");
			return;
		}
		numbers += number ? 1 : 0;
		const std::string text = number ? number_text(*value) : value->text;
		if (p_hint.hint != 20 && (text.empty() || text.find(',') != std::string::npos)) {
			error(arg.range, text.empty() ? name + " takes no empty strings." : "An argument of " + name + " contains a comma; give the parts as separate arguments.");
			return;
		}
		if ((p_hint.hint == 6 && !check_flag(arg, text, i)) || (p_hint.hint == 26 && !check_node_class(arg, text))) {
			return;
		}
		hint += (i ? "," : "") + text;
	}
	if (p_hint.hint == 1 && (numbers < 2 || numbers > 3)) {
		error(p_annotation.range, "@export_range takes a minimum, a maximum and an optional step.");
		return;
	}
	r_member.hint = p_hint.hint;
	r_member.hint_string = hint;
	if (of_elements) {
		// PROPERTY_HINT_TYPE_STRING: "type/hint:hint string" of the elements.
		r_member.hint = 23;
		r_member.hint_string = std::to_string(uint32_t(bytecode::value_type_from_name(element->to_string()))) + "/" + std::to_string(p_hint.hint) + ":" + hint;
	}
}

// `"Name"` or `"Name:value"` of @export_flags, whose value is a bit set
// (modules/gdscript/gdscript_parser.cpp:4695-4719).
bool Checker::check_flag(const Expr &p_arg, const std::string &p_text, size_t p_index) {
	const size_t colon = p_text.find(':');
	if (colon == 0) {
		error(p_arg.range, "A flag of @export_flags needs a name.");
		return false;
	}
	if (colon == std::string::npos) {
		if (p_index >= 32) {
			error(p_arg.range, "From the 33rd flag on, @export_flags needs the value of each, as in \"Name:value\".");
			return false;
		}
		return true;
	}
	const char *const end = p_text.data() + p_text.size();
	int64_t value = 0;
	const auto [stop, failed] = std::from_chars(p_text.data() + colon + 1, end, value);
	if (failed != std::errc() || stop != end || value < 1 || value >= (int64_t(1) << 32)) {
		error(p_arg.range, "The value of a flag of @export_flags is an integer from 1 to 2 ** 32 - 1.");
		return false;
	}
	return true;
}

// A class of @export_node_path, which must be a node
// (modules/gdscript/gdscript_parser.cpp:4720-4731).
bool Checker::check_node_class(const Expr &p_arg, const std::string &p_class) {
	const std::string path = options.project ? options.project->global_class_path(p_class) : std::string();
	std::string native = p_class;
	if (is_script_path(path)) {
		const ClassDecl *header = script_header(path);
		native = header ? script_class_type(*header, path).engine_class() : std::string();
	} else if (const ForeignClass *foreign = path.empty() ? nullptr : foreign_class(path)) {
		native = foreign->native;
	}
	if (!engine.class_exists(native) || !(native == "Node" || engine.inherits(native, "Node"))) {
		error(p_arg.range, "@export_node_path takes classes of nodes, and " + p_class + " is not one.");
		return false;
	}
	return true;
}

// @export_custom(hint, hint_string, usage), which GDScript passes to the
// engine as written (modules/gdscript/gdscript_parser.cpp:5019-5045).
void Checker::check_export_custom(VarDecl &r_member, const Annotation &p_annotation) {
	if (p_annotation.args.size() < 2 || p_annotation.args.size() > 3) {
		error(p_annotation.range, "@export_custom takes a hint, a hint string and optional usage flags.");
		return;
	}
	std::vector<const ConstValue *> values;
	for (const auto &arg : p_annotation.args) {
		values.push_back(annotation_argument(*arg));
		if (!values.back()) {
			return;
		}
	}
	const bool has_usage = values.size() == 3;
	if (values[0]->kind != ConstValue::Kind::Int || values[1]->kind != ConstValue::Kind::String || (has_usage && values[2]->kind != ConstValue::Kind::Int)) {
		error(p_annotation.range, "@export_custom takes a PropertyHint, a String and PropertyUsageFlags.");
		return;
	}
	r_member.hint = uint32_t(values[0]->i);
	r_member.hint_string = values[1]->text;
	if (has_usage) {
		r_member.usage = uint32_t(values[2]->i);
	}
}

// @export_tool_button(text, icon): a button in the inspector that calls the
// member's value (spec §12.6), shown and not stored, as GDScript's
// (modules/gdscript/gdscript_parser.cpp:5046-5089; ed1daf0).
void Checker::check_tool_button(VarDecl &r_member, const Annotation &p_annotation) {
	const Checker *file_class = this;
	while (file_class->outer_checker) {
		file_class = file_class->outer_checker;
	}
	if (!file_class->cls.is_tool) {
		error(p_annotation.range, "@export_tool_button needs @tool on the file: the button runs code in the editor.");
		return;
	}
	std::string hint;
	for (size_t i = 0; i < p_annotation.args.size() && i < 2; i++) {
		const ConstValue *value = annotation_argument(*p_annotation.args[i]);
		if (!value) {
			return;
		}
		if (value->kind != ConstValue::Kind::String) {
			error(p_annotation.args[i]->range, "@export_tool_button takes the button's text and an optional icon, both Strings.");
			return;
		}
		hint += (i ? "," : "") + value->text;
	}
	if (p_annotation.args.empty() || p_annotation.args.size() > 2) {
		error(p_annotation.range, "@export_tool_button takes the button's text and an optional icon.");
		return;
	}
	const Type &type = r_member.type;
	const bool callable = type.kind == TypeKind::Builtin && type.name == "Callable";
	if (!callable && !(type.kind == TypeKind::Function && type.args.size() - 1 == type.optional_params) && !type.is_error()) {
		error(r_member.name_token, "A tool button's member is a function that takes no arguments, or a Callable, not " + type.error_text() + ".");
		return;
	}
	r_member.hint = 39; // PROPERTY_HINT_TOOL_BUTTON
	r_member.hint_string = hint;
	r_member.usage = 4; // PROPERTY_USAGE_EDITOR
}

// The inspector's view of an export (spec §2.3): @export alone shows it as
// its type, an annotation of the family adds a hint, @export_storage stores
// it without showing it. PropertyUsageFlags as the engine numbers them
// (core/object/property_info.h:90-91, 120).
void Checker::check_annotations(VarDecl &r_member) {
	const Annotation *exported = nullptr;
	if (r_member.is_export) {
		r_member.usage = 6; // PROPERTY_USAGE_DEFAULT
	}
	for (const Annotation &annotation : r_member.annotations) {
		if (annotation.name.rfind("export", 0) != 0) {
			if (!annotation.args.empty()) {
				error(annotation.range, "@" + annotation.name + " takes no arguments.");
			}
			continue;
		}
		if (exported) {
			error(annotation.range, "@" + annotation.name + " cannot be used with another @export annotation.");
			continue;
		}
		exported = &annotation;
		if (const HintAnnotation *hint = hint_annotation(annotation.name)) {
			check_hint(r_member, annotation, *hint);
		} else if (annotation.name == "export_custom") {
			check_export_custom(r_member, annotation);
		} else if (annotation.name == "export_tool_button") {
			check_tool_button(r_member, annotation);
		} else {
			error(annotation.range, "The annotation @" + annotation.name + " is not supported yet.");
		}
	}
}

// @rpc(mode, sync, transfer_mode, channel): the strings in any order, the
// channel fourth, as in GDScript (modules/gdscript/gdscript_parser.cpp:187,
// 5238-5298).
void Checker::check_rpc(FuncDecl &r_function, const Annotation &p_annotation) {
	if (r_function.rpc.mode != 0) {
		error(p_annotation.range, "A function takes @rpc once.");
		return;
	}
	if (p_annotation.args.size() > 4) {
		error(p_annotation.range, "@rpc takes at most four arguments.");
		return;
	}
	bytecode::Rpc rpc;
	rpc.mode = 2; // RPC_MODE_AUTHORITY
	int seen[3] = {};
	for (size_t i = 0; i < p_annotation.args.size(); i++) {
		const Expr &arg = *p_annotation.args[i];
		const ConstValue *value = annotation_argument(*p_annotation.args[i]);
		if (!value) {
			return;
		}
		if (i == 3) {
			if (value->kind != ConstValue::Kind::Int || value->i < 0 || value->i > INT32_MAX) {
				error(arg.range, "The fourth argument of @rpc is the channel, an int that is not negative.");
				return;
			}
			rpc.channel = int32_t(value->i);
			continue;
		}
		static const struct {
			const char *name;
			int group;
			uint8_t val;
		} options[] = {
			{ "call_remote", 0, 0 },
			{ "call_local", 0, 1 },
			{ "any_peer", 1, 1 },
			{ "authority", 1, 2 },
			{ "unreliable", 2, 0 },
			{ "unreliable_ordered", 2, 1 },
			{ "reliable", 2, 2 },
		};
		const std::string text = value->kind == ConstValue::Kind::String ? value->text : std::string();
		const auto it = std::find_if(std::begin(options), std::end(options), [&](const auto &p_opt) { return text == p_opt.name; });
		if (it == std::end(options)) {
			error(arg.range, "@rpc takes \"call_local\" or \"call_remote\", \"any_peer\" or \"authority\", and \"reliable\", \"unreliable\" or \"unreliable_ordered\", then the channel.");
			return;
		}
		seen[it->group]++;
		if (it->group == 0) {
			rpc.call_local = it->val != 0;
		} else if (it->group == 1) {
			rpc.mode = it->val;
		} else {
			rpc.transfer_mode = it->val;
		}
	}
	static const char *const duplicate_messages[] = {
		"@rpc takes one of \"call_local\" and \"call_remote\".",
		"@rpc takes one of \"any_peer\" and \"authority\".",
		"@rpc takes one transfer mode.",
	};
	for (int g = 0; g < 3; g++) {
		if (seen[g] > 1) {
			error(p_annotation.range, duplicate_messages[g]);
			return;
		}
	}
	r_function.rpc = rpc;
}

// Their arguments name warnings, as strings; which names suppress anything
// is for the lints to say (spec §13.2).
void Checker::check_warning_ignores() {
	for (const Annotation &annotation : cls.warning_ignores) {
		if (annotation.args.empty()) {
			error(annotation.range, "@" + annotation.name + " takes the names of warnings.");
		}
		for (const auto &arg : annotation.args) {
			const ConstValue *value = annotation_argument(*arg);
			if (value && value->kind != ConstValue::Kind::String) {
				error(arg->range, "@" + annotation.name + " takes the names of warnings, as strings.");
			}
		}
	}
}

// `@export_group(name, prefix)`, `@export_subgroup(name, prefix)`, `@export_category(name)`.
void Checker::check_groups() {
	for (ExportGroupDecl &group : cls.groups) {
		const Annotation &annotation = group.annotation;
		const size_t most = annotation.name == "export_category" ? 1 : 2;
		bool ok = !annotation.args.empty() && annotation.args.size() <= most;
		std::vector<std::string> texts;
		for (const auto &arg : annotation.args) {
			const ConstValue *value = annotation_argument(*arg);
			if (!value) {
				ok = false;
				break;
			}
			ok = ok && value->kind == ConstValue::Kind::String;
			texts.push_back(value->text);
		}
		if (!ok) {
			if (texts.size() == annotation.args.size()) {
				error(annotation.range, "@" + annotation.name + " takes a name" + (most == 2 ? " and an optional prefix" : "") + ", as strings.");
			}
			continue;
		}
		group.name = texts[0];
		group.prefix = texts.size() > 1 ? texts[1] : std::string();
	}
}

/* Members (spec §4.3) */

// After the signatures, since an initializer can call this class's functions.
// The other members first, then the @onready ones, whose initializers may
// read any of the others (spec §6.3), so that a member's type is known
// before an initializer reads it.
void Checker::check_members() {
	// The parameters typed by their default values first, which may read the
	// members: one is then checked before the others.
	for (FuncDecl &fn : cls.functions) {
		if (is_declared(fn)) {
			infer_params(fn);
		}
	}
	for (StructDecl &decl : cls.structs) {
		for (FuncDecl &method : decl.methods) {
			if (is_declared(method)) {
				infer_params(method);
			}
		}
	}
	// First, since instance initializers may read them.
	for (size_t i = 0; i < cls.static_vars.size(); i++) {
		check_static_declaration(i);
	}
	for (const bool onready : { false, true }) {
		for (size_t i = 0; i < cls.members.size(); i++) {
			if (cls.members[i].is_onready == onready) {
				check_member_declaration(i);
			}
		}
	}
}

void Checker::check_member_declaration(size_t p_index) {
	// A name declared twice is reported where it is registered.
	VarDecl &member = cls.members[p_index];
	const auto registered = member_index.find(member.name);
	if (registered == member_index.end() || cls.all_members[registered->second] != &member || member.state != VarDecl::State::Unchecked) {
		return;
	}
	member.state = VarDecl::State::Checking;
	Type type = Type::of(TypeKind::Error);
	const std::string container = empty_container(member.initializer.get());
	if (member.declared_type) {
		type = resolve(*member.declared_type, false);
		member.slot = wide_slot({ Inflows::Kind::Member, member.name }, member.name_token, *member.declared_type, type, member.is_export);
	} else if (!member.initializer || member.initializer->kind == ExprKind::NoneLiteral || !container.empty()) {
		member.slot = untyped_slot({ Inflows::Kind::Member, member.name, {}, 0, 0, 0, {}, {}, container }, member.name_token);
		type = tried(member.slot);
	}
	const bool typed = member.declared_type || member.slot >= 0;
	if (member.is_onready) {
		if (!cls.is_node) {
			error(member.name_token, "@onready is for Node scripts; a " + cls.extends + " is never ready.");
		}
		if (member.is_export) {
			error(member.name_token, "@onready and @export do not go together: the node's ready would overwrite what the scene assigned.");
		}
		if (!member.initializer && !member.is_late) {
			error(member.name_token, "An @onready member needs an initializer.");
		}
	}
	if (member.initializer) {
		initializing = registered->second;
		initializing_onready = member.is_onready;
		const Type value = check_initializer(*member.initializer, written_target(member.declared_type.has_value(), type), { member.declared_type ? nullptr : member.initializer.get(), member.name_token });
		initializing = -1;
		initializing_onready = false;
		flow(container.empty() ? member.slot : -1, value, *member.initializer);
		if (typed) {
			expect_assignable(*member.initializer, value, type, "assign", member.declared_type ? &*member.declared_type : nullptr);
		} else {
			type = inferred(value, member.name_token, member.name);
			expect_scene_fits(*member.initializer, type);
			// A migration takes it as a slot: an int, or one
			// that another file read without its type from the scenes, which
			// takes the type it has here.
			member.slot = type.kind == TypeKind::Int && !member.infers_type ? valued_slot({ Inflows::Kind::Member, member.name }, member.name_token) : found_slot(member.name_token);
			flow(member.slot, value, *member.initializer);
			type = member.slot >= 0 && type.is_error() ? tried(member.slot) : type;
		}
		// An @onready member gets even a constant when the node is ready.
		if (!member.is_onready) {
			member.initial = reflected_initial(member.initializer.get(), type);
		}
	} else if (!typed) {
		error(member.name_token, "\"" + member.name + "\" needs a type or an initial value.");
	} else {
		// _init, the scene or the creator assigns it, or later code one that is
		// @late, which is checked before it is read (spec §4.3, §6.2, §6.3).
		member.must_assign = !member.is_late && !has_value_without_initializer(type);
		member.initial = member.must_assign || member.is_late ? nullptr : reflected_initial(nullptr, type);
	}
	const TypeKind kind = type.unwrapped().kind;
	if (member.is_export && is_typed_container(type.unwrapped()) && is_boxed(type.unwrapped())) {
		error(member.name_token, "Containers whose elements exist only in this language, such as " + type.error_text() + ", cannot be exported: exports go through reflection, which does not list them.");
	} else if (member.is_export && (kind == TypeKind::Struct || kind == TypeKind::PayloadEnum)) {
		std::unordered_set<std::string> seen;
		const std::string field = node_field(type.unwrapped(), std::string(), seen);
		if (!field.empty()) {
			error(member.name_token, field + " holds a node, which a scene does not store inside an exported value; export the node as a member of its own.");
		}
	}
	if (member.is_export && type.kind == TypeKind::Object && type.name == "PackedScene" && type.args.empty()) {
		error(member.name_token, "An exported scene is written PackedScene[T], with the type of its root.");
	}
	// A migration writes the class of the roots that flow in, as for a class
	// written too wide.
	if (member.is_export && is_untyped_scenes(type) && options.inflows && options.inflows->files.count(script_file(options.path))) {
		options.inflows->widened.insert({ script_file(options.path), cls.source->tokens[member.name_token].offset });
	}
	if (member.is_export && type.kind == TypeKind::Task) {
		error(member.name_token, "Task handles cannot be exported: a scene cannot save a running coroutine.");
	}
	member.type = type;
	check_late(member);
	check_annotations(member);
	if (member.is_export) {
		const Type &exported = type.unwrapped();
		const bool container = is_typed_container(exported);
		member.export_class = inspector_class(container ? exported.args.back() : exported);
		member.export_key_class = container && exported.args.size() == 2 ? inspector_class(exported.args[0]) : std::string();
	}
	// The inspector's Dictionary editor reads any hint string as the types
	// of the keys and the values; "0:" keeps the keys untyped, and names the
	// type after it
	// (editor/inspector/editor_properties_array_dict.cpp:1208-1231; 6b1d992).
	if (member.is_export && member.hint == 0 && member.hint_string.empty() && (kind == TypeKind::Struct || kind == TypeKind::PayloadEnum)) {
		member.hint_string = "0:" + type.to_string();
	}
	check_accessors(member);
	member.state = VarDecl::State::Checked;
}

// The class by which the inspector picks an exported object of a class of a
// script, as GDScript names it, without loading the script (spec §2.1): the
// nearest class along its bases with a global name, or its engine class
// (modules/gdscript/gdscript_parser.cpp:4601-4650, 4808-4819; ed1daf0).
// Empty for any other type.
std::string Checker::inspector_class(const Type &p_type) {
	if (p_type.kind != TypeKind::Object || p_type.script.empty()) {
		return std::string();
	}
	std::set<std::string> seen;
	for (std::string path = p_type.script; !path.empty() && seen.insert(path).second;) {
		if (is_script_path(path)) {
			const ClassDecl *header = script_header(path);
			if (!header) {
				break;
			}
			if (!header->class_name.empty() && path.find("::") == std::string::npos) {
				return header->class_name;
			}
			path = classes.base_path(*header, path);
		} else {
			const ForeignClass *foreign = foreign_class(path);
			if (!foreign) {
				break;
			}
			if (!foreign->name.empty()) {
				return foreign->name;
			}
			path = foreign->base;
		}
	}
	return p_type.engine_class();
}

// A member's first value as reflection shows it, when the compiler knows
// it: the editor's default (spec §10.1). A constant, or a struct or a
// variant built of constants and the defaults of the fields left out;
// without an initializer, its type's default (spec §4.3), an empty Array[T]
// typed too, a struct's of its fields. Null where code computes it, where a
// part of it loads a resource, or where a construction is met again inside
// itself through a field's default, which then constructs its struct until
// the calls nest too deep (spec §3.6, §8.1).
ConstPtr Checker::reflected_initial(const Expr *p_value, const Type &p_type) const {
	std::vector<const Expr *> open;
	return reflected_initial(p_value, p_type, open);
}

// `r_open` holds the constructions being encoded around `p_value`.
ConstPtr Checker::reflected_initial(const Expr *p_value, const Type &p_type, std::vector<const Expr *> &r_open) const {
	if (!p_value && p_type.kind == TypeKind::Struct) {
		return encoded_fields(p_type, nullptr, r_open);
	}
	if (!p_value) {
		auto none = std::make_shared<ConstValue>();
		none->type = p_type;
		return none;
	}
	if (p_value->constant) {
		const ConstPtr value = converted(p_value->constant, p_type);
		return value && !loads(*value) ? encoded(value, p_type) : nullptr;
	}
	const bool constructed = p_value->target == Target::StructConstructor || p_value->target == Target::VariantConstructor;
	if (!constructed || std::find(r_open.begin(), r_open.end(), p_value) != r_open.end()) {
		return nullptr;
	}
	r_open.push_back(p_value);
	const ConstPtr fields = encoded_fields(p_value->type, p_value, r_open);
	r_open.pop_back();
	return fields;
}

// The struct, or the variant of the enum with payloads, that `p_call`
// constructs, as a Dictionary by field name (spec §10.1); without a call,
// the struct's defaults.
ConstPtr Checker::encoded_fields(const Type &p_type, const Expr *p_call, std::vector<const Expr *> &r_open) const {
	auto encoded = std::make_shared<ConstValue>();
	encoded->kind = ConstValue::Kind::Dictionary;
	encoded->type = Type::builtin("Dictionary");
	const auto add = [&](const std::string &p_key, const ConstPtr &p_value) {
		auto key = std::make_shared<ConstValue>();
		key->kind = ConstValue::Kind::String;
		key->type = Type::of(TypeKind::String);
		key->text = p_key;
		encoded->items.push_back(key);
		encoded->items.push_back(p_value);
	};
	std::vector<std::pair<std::string, Type>> fields;
	std::vector<const Expr *> values;
	std::vector<bool> keeps_none; // keeps_none_key() of a struct's fields; a variant's keep none.
	if (const StructDecl *decl = p_type.kind == TypeKind::Struct ? struct_decl(p_type) : nullptr) {
		for (const VarDecl &field : decl->fields) {
			fields.emplace_back(field.name, field.type);
			values.push_back(field.initializer.get());
			keeps_none.push_back(keeps_none_key(field));
		}
	} else if (p_type.kind == TypeKind::PayloadEnum && p_call && p_type.values) {
		auto name = std::make_shared<ConstValue>();
		name->kind = ConstValue::Kind::String;
		name->type = Type::of(TypeKind::String);
		name->text = p_type.values->list[p_call->index].first;
		add("$variant", name);
		fields = variant_fields(p_type, p_call->index);
		values.resize(fields.size());
		keeps_none.resize(fields.size(), false);
	} else {
		return nullptr;
	}
	for (size_t i = 0; p_call && i < p_call->args.size(); i++) {
		if (p_call->arg_fields[i] < 0) {
			return nullptr; // It names no field, an error.
		}
		values[p_call->arg_fields[i]] = p_call->args[i].get();
	}
	for (size_t f = 0; f < fields.size(); f++) {
		const ConstPtr value = values[f] ? reflected_initial(values[f], fields[f].second, r_open) : nullptr;
		if (!value) {
			return nullptr;
		}
		// A T? field that is None has no key (spec §3.6, §10.1).
		if (!fields[f].second.is_optional() || keeps_none[f] || value->kind != ConstValue::Kind::None) {
			add(fields[f].first, value);
		}
	}
	return encoded;
}

// A constant as the engine sees a value of the type (spec §10.1): a
// variant of an enum with payloads as a Dictionary, and a container that
// keeps its elements boxed untyped, with them encoded.
ConstPtr Checker::encoded(const ConstPtr &p_value, const Type &p_type) {
	const Type &type = p_type.kind == TypeKind::Option ? p_type.args[0] : p_type;
	// An int that names no variant was assigned in error, which is reported.
	if (type.kind == TypeKind::PayloadEnum && p_value->kind == ConstValue::Kind::Int && type.values && uint64_t(p_value->i) < type.values->list.size()) {
		auto value = std::make_shared<ConstValue>();
		value->kind = ConstValue::Kind::Dictionary;
		value->type = Type::builtin("Dictionary");
		auto key = std::make_shared<ConstValue>();
		key->kind = ConstValue::Kind::String;
		key->type = Type::of(TypeKind::String);
		key->text = "$variant";
		auto name = std::make_shared<ConstValue>(*key);
		name->text = type.values->list[size_t(p_value->i)].first;
		value->items = { key, name };
		return value;
	}
	if (!p_value->is_container() || !is_boxed(type)) {
		return p_value;
	}
	auto value = std::make_shared<ConstValue>(*p_value);
	value->type = Type::builtin(type.builtin_name());
	const std::optional<Type> element = element_of(type);
	const std::optional<std::pair<Type, Type>> entries = entries_of(type);
	for (size_t i = 0; i < value->items.size(); i++) {
		const bool key = value->kind == ConstValue::Kind::Dictionary && i % 2 == 0;
		const Type item = value->kind == ConstValue::Kind::Array ? *element : (key ? entries->first : entries->second);
		value->items[i] = encoded(value->items[i], item);
	}
	return value;
}

// The field of an exported struct or enum with payloads that holds a
// node at any depth, such as "Hit.source"; "" for none. The engine stores
// as paths only the nodes of an exported member and of the typed
// container in it (scene/resources/packed_scene.cpp:463-467, 673-713;
// 6b1d992).
std::string Checker::node_field(const Type &p_type, const std::string &p_field, std::unordered_set<std::string> &r_seen) const {
	if (p_type.kind == TypeKind::Object) {
		const std::string &native = p_type.engine_class();
		return native == "Node" || engine.inherits(native, "Node") ? p_field : std::string();
	}
	// The type inside T?, or the keys and elements of a container.
	std::vector<std::pair<std::string, Type>> parts;
	const bool held = p_type.kind == TypeKind::Struct || p_type.kind == TypeKind::PayloadEnum;
	for (size_t i = 0; (p_type.kind == TypeKind::Option || p_type.kind == TypeKind::Builtin) && i < p_type.args.size(); i++) {
		parts.emplace_back(p_field, p_type.args[i]);
	}
	if (held && r_seen.insert(p_type.script + "::" + p_type.to_string()).second) {
		const std::string name = p_type.interface_name() + ".";
		if (const StructDecl *decl = p_type.kind == TypeKind::Struct ? struct_decl(p_type) : nullptr) {
			for (const VarDecl &field : decl->fields) {
				parts.emplace_back(name + field.name, field.type);
			}
		}
		for (size_t v = 0; p_type.kind == TypeKind::PayloadEnum && p_type.values && v < p_type.values->list.size(); v++) {
			for (const auto &[field, type] : variant_fields(p_type, v)) {
				parts.emplace_back(name + p_type.values->list[v].first + "." + field, type);
			}
		}
	}
	for (const auto &[field, type] : parts) {
		const std::string found = node_field(type, field, r_seen);
		if (!found.empty()) {
			return found;
		}
	}
	return std::string();
}

// A static variable (spec §4.8): typed as a member is (§4.3), but one of
// a type without a default value needs an initializer. Without the bodies,
// one whose type is written needs no initializer checked, which may read
// the class being compiled.
void Checker::check_static_declaration(size_t p_index) {
	VarDecl &variable = cls.static_vars[p_index];
	const auto registered = static_index.find(variable.name);
	if (registered == static_index.end() || cls.all_static_vars[registered->second] != &variable || variable.state != VarDecl::State::Unchecked) {
		return;
	}
	variable.state = VarDecl::State::Checking;
	Type type = variable.declared_type ? variable.type : Type::of(TypeKind::Error);
	const std::string container = empty_container(variable.initializer.get());
	if (!variable.declared_type && (!variable.initializer || variable.initializer->kind == ExprKind::NoneLiteral || !container.empty())) {
		variable.slot = untyped_slot({ Inflows::Kind::Member, variable.name, {}, 0, 0, 0, {}, {}, container }, variable.name_token);
		type = tried(variable.slot);
	}
	const bool typed = variable.declared_type || variable.slot >= 0;
	if (variable.initializer && !(loading() && typed)) {
		static_initializing = int(p_index);
		const Type value = check_initializer(*variable.initializer, type, { variable.declared_type ? nullptr : variable.initializer.get(), variable.name_token });
		static_initializing = -1;
		flow(container.empty() ? variable.slot : -1, value, *variable.initializer);
		if (typed) {
			expect_assignable(*variable.initializer, value, type, "assign", variable.declared_type ? &*variable.declared_type : nullptr);
		} else {
			type = inferred(value, variable.name_token, variable.name);
			expect_scene_fits(*variable.initializer, type);
			if (type.kind == TypeKind::Int && !variable.infers_type) {
				variable.slot = valued_slot({ Inflows::Kind::Member, variable.name }, variable.name_token);
				flow(variable.slot, value, *variable.initializer);
			}
		}
	} else if (!typed) {
		error(variable.name_token, "\"" + variable.name + "\" needs a type or an initial value.");
	} else if (!variable.initializer && !variable.is_late && !enum_has_default(type)) {
		error(variable.name_token, "\"" + variable.name + "\" needs an initial value: " + type.error_text() + " has no value 0 to start at.");
	} else if (!variable.initializer && !variable.is_late && !has_value_without_initializer(type)) {
		error(variable.name_token, "The static variable \"" + variable.name + "\" needs an initial value: " + type.error_text() + " has no default value. Give it one, mark it @late, or give it the type " + optional_of(type).error_text() + ".");
	}
	variable.type = type;
	check_late(variable);
	check_accessors(variable);
	variable.state = VarDecl::State::Checked;
}

// @late (spec §6.3): a member or a static variable without an initializer,
// of a type without a default value, which later code assigns.
void Checker::check_late(const VarDecl &p_variable) {
	if (!p_variable.is_late) {
		return;
	}
	if (p_variable.is_onready) {
		error(p_variable.name_token, "@late and @onready do not go together: an @onready member is assigned as the node becomes ready.");
	} else if (p_variable.initializer) {
		error(p_variable.name_token, "An @late member takes no initializer: later code assigns it.");
	} else if (!p_variable.type.is_error() && has_value_without_initializer(p_variable.type)) {
		error(p_variable.name_token, p_variable.type.error_text() + " has a default value, which \"" + p_variable.name + "\" starts at; @late is for a type without one.");
	}
}

// A property's setter and getter (spec §4.4): its own inline ones, which
// take and give its type, or functions of the class that do.
void Checker::check_accessors(VarDecl &r_member) {
	const auto accessor = [&](const std::string &p_name, bool p_setter) {
		if (p_name.empty()) {
			return -1;
		}
		const std::string kind = p_setter ? "setter" : "getter";
		FuncDecl *function = nullptr;
		for (FuncDecl &own : cls.functions) {
			if (own.name == p_name) {
				function = &own;
			}
		}
		if (!function) {
			error(r_member.accessor_token, "The " + kind + " " + p_name + "() is not a function of this class.");
			return -1;
		}
		if (p_name[0] == '@') {
			if (p_setter) {
				function->params[0].type = r_member.type;
			} else {
				function->return_type = r_member.type;
			}
		} else {
			if (!function->accessor_of.empty()) {
				error(r_member.accessor_token, p_name + "() is already an accessor of \"" + function->accessor_of + "\".");
			}
			function->accessor_of = r_member.name;
			refer(p_setter ? r_member.setter_token : r_member.getter_token, script_id(options.path, p_name));
			const bool fits = p_setter ? function->params.size() == 1 && !function->has_rest() && function->params[0].type == r_member.type && function->return_type.kind == TypeKind::Void : function->params.empty() && function->return_type == r_member.type;
			if (!fits && !r_member.type.is_error()) {
				error(function->name_token, "As the " + kind + " of \"" + r_member.name + "\", " + p_name + "() " + (p_setter ? "takes one argument of type " + r_member.type.error_text() + " and returns nothing" : "takes no argument and returns " + r_member.type.error_text()) + ".");
				// Of a member that became T?, as a migration makes it.
				const ParamDecl *param = p_setter && function->params.size() == 1 ? &function->params[0] : nullptr;
				if (param && param->declared_type && r_member.type.kind == TypeKind::Object && r_member.type.nullable && param->type == r_member.type.unwrapped()) {
					fix_optional(*param->declared_type, std::string());
				}
				// GDScript passes the setter what is assigned, which its check of
				// the member's type lets through (modules/gdscript/
				// gdscript_compiler.cpp:1360-1365; ed1daf0): a parameter without a
				// type takes the member's, as an inline setter's does.
				const TypeKind of = r_member.type.kind;
				const bool spelled = of == TypeKind::Bool || of == TypeKind::Int || of == TypeKind::Float || of == TypeKind::String || of == TypeKind::Builtin;
				const std::string type = r_member.declared_type ? cls.source->text_of(r_member.declared_type->range) : (spelled ? r_member.type.to_string() : std::string());
				if (param && !param->declared_type && !param->default_value && !type.empty()) {
					fix({ { TokenRange{ param->name_token, param->name_token }, param->name + ": " + type } }, FixKind::SetterParameter);
				}
			}
		}
		// A setter may be a coroutine, which a write starts and does not wait
		// for (§9.1); a getter gives its value at once.
		if (r_member.is_static != function->is_static) {
			error(function->name_token, r_member.is_static ? "A " + kind + " of a static variable is static." : "A " + kind + " runs on the object, so it is not static.");
		} else if (!p_setter && function->is_async) {
			error(function->name_token, "A getter is not async: reading the " + std::string(r_member.is_static ? "variable" : "member") + " does not wait for it.");
		}
		if (p_setter) {
			r_member.async_setter = function->is_async;
		}
		// A migration that narrows the member writes the parameter, which
		// has its type.
		if (p_setter && is_wide(r_member.slot) && function->params.size() == 1 && function->params[0].declared_type) {
			const TokenRange &written = function->params[0].declared_type->range;
			options.inflows->wide.at(options.inflows->slots[size_t(r_member.slot)].key).setter = Inflows::Range(cls.source->begin(written), cls.source->end(written));
		}
		const auto found = function_index.find(p_name);
		return found == function_index.end() ? -1 : found->second;
	};
	r_member.setter_index = accessor(r_member.setter, true);
	r_member.getter_index = accessor(r_member.getter, false);
}

/* Functions (spec §4.6) */

// Whether the block returns a value somewhere, outside its lambdas.
static bool returns_value(const Block &p_block) {
	return std::any_of(p_block.begin(), p_block.end(), [](const std::unique_ptr<Stmt> &p_stmt) {
		bool found = p_stmt->kind == StmtKind::Return ? p_stmt->value != nullptr : returns_value(p_stmt->body) || returns_value(p_stmt->else_body);
		for (const MatchBranch &branch : p_stmt->branches) {
			found = found || returns_value(branch.body);
		}
		return found;
	});
}

// The values themselves are checked with the body (declare_params()). An
// interface method writes `= ...` instead, and only it (spec §3.9).
void Checker::check_defaults(const FuncDecl &p_function, bool p_interface) {
	bool any = false;
	for (const ParamDecl &param : p_function.params) {
		const bool value = param.default_value && param.default_value->kind != ExprKind::Error;
		if (param.elides_default() ? !p_interface : p_interface && value) {
			error(param.default_value->range, p_interface ? "An interface method gives no default value; write `= ...`, and its implementation gives the value." : "Only the parameters of an interface method are written `= ...`; give the default value.");
		}
		any = any || param.default_value;
		if (any && !param.default_value && !param.is_rest) {
			error(param.name_token, "Parameter \"" + param.name + "\" follows one with a default value and needs one too.");
		}
	}
}

// What a rest parameter of type Array or Array[T] takes as each argument
// (spec §4.6).
Type Checker::rest_element(const Type &p_rest) {
	if (!p_rest.args.empty()) {
		return p_rest.args[0];
	}
	return p_rest.is_error() ? p_rest : Type::of(TypeKind::Variant);
}

Signature Checker::signature_of(const FuncDecl &p_function) {
	Signature out;
	out.params = param_types(p_function.params);
	if (p_function.has_rest()) {
		out.rest = rest_element(out.params.back());
		out.params.pop_back();
	}
	out.optional = out.params.size() - size_t(p_function.required());
	out.result = p_function.return_type;
	out.is_async = p_function.is_async;
	return out;
}

// A parameter whose type nothing gives (spec §4.6).
void Checker::untyped(ParamDecl &r_param, const std::string &p_why) {
	error(r_param.name_token, r_param.is_rest ? "The rest parameter \"" + r_param.name + "\" needs a type: Array, or Array[T] for arguments of type T." : "Parameter \"" + r_param.name + "\" needs a type" + p_why + ".");
	r_param.type = Type::of(TypeKind::Error);
}

void Checker::check_rest(const FuncDecl &p_function) {
	const ParamDecl *rest = p_function.has_rest() ? &p_function.params.back() : nullptr;
	if (rest && !rest->type.is_error() && rest->type.builtin_name() != "Array") {
		error(rest->declared_type ? rest->declared_type->range : rest->range, "The rest parameter takes the arguments as an Array or an Array[T], not as " + rest->type.error_text() + ".");
	}
}

// A static function has no instance (spec §4.8). `p_member`, written after
// self, is written bare there or after the class's name.
bool Checker::refuse_in_static(const Expr &p_expr, const std::string &p_name, const std::string &p_member) {
	if (structure) {
		error(p_expr.range, "\"" + p_name + "\" belongs to an object of " + error_name(cls, options.path) + ", which " + structure_type.error_name() + " does not have: a struct's methods have no object of the class around it.");
		return true;
	}
	if (function ? !function->is_static : static_initializing < 0) {
		// A lambda that uses self holds it, and so do those it is in (spec §3.11).
		for (size_t i = 0; function && function->is_lambda && i <= enclosing.size(); i++) {
			FuncDecl *lambda = i < enclosing.size() ? enclosing[i].function : function;
			if (lambda && lambda->is_lambda) {
				lambda->uses_self = true;
			}
		}
		return false;
	}
	const FuncDecl *outer = outermost();
	std::string message = "\"" + p_name + "\" belongs to an instance, which " + (outer ? "the static function \"" + outer->name + "()\"" : std::string("a static variable's initializer")) + " does not have";
	if (!p_member.empty()) {
		message += "; write " + p_member + (cls.class_name.empty() ? std::string() : " or " + cls.class_name + "." + p_member);
	}
	error(p_expr.range, message + ".");
	return true;
}

// The function being checked, as messages name it.
std::string Checker::function_label() const {
	if (!function->is_lambda) {
		return "\"" + function->name + "()\"";
	}
	return function->name.empty() ? std::string("The lambda") : "The lambda \"" + function->name + "\"";
}

const FuncDecl *Checker::base_function(const std::string &p_name) const {
	if (cls.base) {
		for (const FuncDecl *fn : cls.base->all_functions) {
			if (fn->name == p_name) {
				return fn;
			}
		}
	}
	return nullptr;
}

bool Checker::override_assignable(const Type &p_from, const Type &p_to) const {
	if (p_from == p_to || p_from.is_error() || p_to.is_error()) {
		return true;
	}
	if (p_to.kind == TypeKind::Variant) {
		return assignable(p_from, p_to);
	}
	// An Option with fewer layers inside, as int? for int??, which a call
	// through the base converts as §3.14 does, a Some for each layer.
	if (p_to.kind == TypeKind::Option) {
		return p_from.kind == TypeKind::Option ? (p_from.args == p_to.args || override_assignable(p_from, p_to.args[0])) : override_assignable(p_from, p_to.args[0]);
	}
	if (p_from.kind == TypeKind::Object && p_to.kind == TypeKind::Object) {
		return assignable(p_from, p_to);
	}
	if (p_from.kind == TypeKind::Function && p_to.kind == TypeKind::Function) {
		return assignable(p_from, p_to);
	}
	if (p_from.kind == TypeKind::Task && p_to.kind == TypeKind::Task) {
		return assignable(p_from, p_to);
	}
	return p_from.kind == TypeKind::Builtin && p_to.kind == TypeKind::Builtin && p_from.name == "Array" && p_to.name == "Array" && p_to.args.empty();
}

// The override takes the types it does not write from the base, and is
// compared with it unless the base has errors, which it reports instead.
// It is pub, written or not, where the base is (spec §4.2).
void Checker::check_script_override(FuncDecl &r_fn, const FuncDecl &p_base) {
	r_fn.is_override = p_base.is_override;
	const bool written_pub = r_fn.is_pub;
	r_fn.is_pub = r_fn.is_pub || p_base.is_pub;
	const std::optional<std::string> message = broken_in(*cls.base, p_base, &ClassDecl::functions);
	if (message) {
		error(r_fn.name_token, *message);
	}
	const bool compared = !message;
	if (compared && written_pub && !p_base.is_pub) {
		error(r_fn.name_token, "An override must preserve its base method's visibility.");
		// The base's other overrides are pub then too.
		fix(pub_fix(declaring(*cls.base, p_base, &ClassDecl::functions).path, p_base.name_token));
	}
	const bool base_async = p_base.is_async || (trying_async && r_fn.is_async);
	if (compared && (r_fn.is_static != p_base.is_static || r_fn.is_async != base_async)) {
		error(r_fn.name_token, "An override must preserve static and async.");
		if (p_base.is_async && !r_fn.is_async && r_fn.is_static == p_base.is_static) {
			fix_async(r_fn);
		}
	}
	const Signature base_signature = signature_of(p_base);
	for (size_t i = 0; i < r_fn.params.size(); ++i) {
		ParamDecl &param = r_fn.params[i];
		const std::optional<Type> base = base_signature.argument(i);
		if (param.declared_type) {
			param.type = resolve(*param.declared_type, false);
		} else if (param.infers_type) {
			continue; // infer_params() types it and compares.
		} else if (param.is_rest ? p_base.has_rest() : base.has_value()) {
			param.type = param.is_rest ? p_base.params.back().type : *base;
			// What a call of the override passes flows into the base's slot.
			param.slot = i < p_base.params.size() && !param.is_rest ? p_base.params[i].slot : -1;
			if (param.slot >= 0) {
				options.inflows->shared[{ script_file(options.path), cls.source->tokens[param.name_token].offset }] = options.inflows->slots[size_t(param.slot)].key;
			}
		} else if (!param.is_rest && (param.slot = untyped_slot(parameter_slot(r_fn, i), param.name_token)) >= 0) {
			param.type = tried(param.slot);
		} else {
			untyped(param);
		}
	}
	check_rest(r_fn);
	check_defaults(r_fn);
	r_fn.return_type = r_fn.return_type_ref ? resolve(*r_fn.return_type_ref, true) : p_base.return_type;
	r_fn.slot = r_fn.return_type_ref ? wide_slot({ Inflows::Kind::Return, r_fn.name }, r_fn.name_token, *r_fn.return_type_ref, r_fn.return_type) : p_base.slot;
	if (!compared) {
		return;
	}
	// A rest parameter takes each argument of the base from where it is.
	const Misfit misfit = compiler::misfit(signature_of(r_fn), base_signature, [&](const Type &p_from, const Type &p_to) { return override_assignable(p_from, p_to); });
	const ParamDecl *reported = nullptr;
	const Signature signature = signature_of(r_fn);
	for (const size_t argument : misfit.arguments) {
		const ParamDecl &param = r_fn.params[std::min(argument, r_fn.params.size() - 1)];
		if (&param != reported) {
			const std::optional<Type> own = signature.argument(argument);
			const bool narrows = own && override_assignable(*own, *base_signature.argument(argument));
			error(param.name_token, narrows ? "The override narrows its base parameter type." : "The override's parameter type is neither its base parameter type nor wider.");
		}
		reported = &param;
	}
	if (p_base.has_rest() && !r_fn.has_rest()) {
		error(r_fn.name_token, "The override must keep the rest parameter of its base method.");
	} else if (misfit.counts) {
		error(r_fn.name_token, "The override must accept every argument count of its base method.");
	}
	if (misfit.result) {
		const bool widens = override_assignable(base_signature.result, signature.result);
		error(r_fn.name_token, widens ? "The override widens its base return type." : "The override's return type is neither its base return type nor narrower.");
	}
}

// Its declaration, with what it overrides; an inline accessor has no name
// of its own.
void Checker::declare_function(const FuncDecl &p_function, const std::optional<DeclId> &p_overrides) {
	if (p_function.name.rfind('@', 0) != 0) {
		refer(p_function.name_token, script_id(options.path, p_function.name), SymbolKind::Method, p_overrides);
	}
}

// @abstract as GDScript checks it (modules/gdscript/gdscript_analyzer.cpp:1532-1556,
// 2008-2022; modules/gdscript/gdscript_parser.cpp:4513-4516).
void Checker::check_abstract(const FuncDecl &p_function) {
	if (p_function.is_abstract && p_function.is_static) {
		error(p_function.name_token, "A static function cannot be @abstract.");
	} else if (p_function.is_abstract && p_function.has_body) {
		error(p_function.name_token, "An abstract function has no body; a class that extends this one gives it one.");
	} else if (p_function.is_abstract && !cls.is_abstract) {
		error(p_function.name_token, error_name(cls, options.path) + " is not abstract but declares the abstract \"" + p_function.name + "()\"; mark the class @abstract.");
	}
}

// A class that is not abstract implements every abstract method it inherits.
void Checker::check_implemented() {
	if (cls.is_abstract || !cls.base) {
		return;
	}
	for (const FuncDecl *function : cls.all_functions) {
		if (function->is_abstract && std::none_of(cls.functions.begin(), cls.functions.end(), [&](const FuncDecl &p_own) { return &p_own == function; })) {
			const ClassDecl &owner = declaring(*cls.base, *function, &ClassDecl::functions);
			error(cls.extends_token, error_name(cls, options.path) + " must implement \"" + error_name(owner, owner.path) + "." + function->name + "()\", and the other abstract methods it inherits, or be marked @abstract.");
			return;
		}
	}
}

// The class names the properties, signals, constants and enums of the
// engine class it extends bare, and the engine sets and gets an object's
// members by name asking its script first, so it declares nothing else by
// their names or as script, as in GDScript
// (modules/gdscript/gdscript_analyzer.cpp:255-285; spec §4.1). Nor a function
// by a property's name, which GDScript allows: the name would mean the
// function through this class and the property through the engine class, and
// get() would give the function. Nor is a member or a function named as an
// engine class or a built-in type, which the class's types are not either.
void Checker::check_engine_names() {
	const auto kind = [&](const std::string &p_name, bool p_function) -> const char * {
		// Object lists script apart from ClassDB (core/object/object.cpp:518; ed1daf0).
		if (p_name == "script" || engine.find_property(cls.native_base, p_name)) {
			return "a property";
		}
		if (p_function) {
			return nullptr;
		}
		if (engine.find_signal(cls.native_base, p_name)) {
			return "a signal";
		}
		if (engine.find_constant(cls.native_base, p_name)) {
			return "a constant";
		}
		return engine.find_enum(cls.native_base, p_name) ? "an enum" : nullptr;
	};
	const auto check = [&](const std::string &p_name, uint32_t p_token, bool p_type = false, bool p_function = false) {
		if (const char *taken = p_name.empty() ? nullptr : kind(p_name, p_function)) {
			error(p_token, "\"" + p_name + "\" is already " + taken + " of " + cls.native_base + ", which this class extends.");
		} else if (!p_type) {
			refuse_global_name(p_name, p_token);
		}
	};
	for (const FuncDecl &function : cls.functions) {
		check(function.name, function.name_token, false, true);
	}
	for (const VarDecl &member : cls.members) {
		check(member.name, member.name_token);
	}
	for (const VarDecl &variable : cls.static_vars) {
		check(variable.name, variable.name_token);
	}
	for (const ConstDecl &constant : cls.constants) {
		check(constant.name, constant.name_token);
	}
	for (const SignalDecl &signal : cls.signals) {
		check(signal.name, signal.name_token);
	}
	for (const EnumDecl &decl : cls.enums) {
		check(decl.name, decl.name_token, true);
		for (const EnumValueDecl &value : decl.values) {
			if (decl.name.empty()) {
				check(value.name, value.name_token);
			}
		}
	}
	for (const std::unique_ptr<ClassDecl> &inner : cls.classes) {
		check(inner->name, inner->name_token, true);
	}
}

// new() constructs the class (spec §4.1).
void Checker::refuse_new(const FuncDecl &p_function) {
	if (p_function.name == "new") {
		error(p_function.name_token, "A function cannot be named \"new\": new() constructs the class.");
	}
}

void Checker::check_signature(FuncDecl &r_function) {
	if (!r_function.of_struct) {
		refuse_new(r_function);
	}
	check_abstract(r_function);
	// Each class's _init() has its own signature (spec §6.1).
	if (const FuncDecl *parent = r_function.name == "_init" ? nullptr : base_function(r_function.name)) {
		declare_function(r_function, script_id(declaring(*cls.base, *parent, &ClassDecl::functions).path, parent->name));
		check_script_override(r_function, *parent);
		return;
	}
	// Object binds _init() as a virtual (core/object/object.cpp:1928; ed1daf0),
	// but it is no override: the engine does not call it by name.
	const std::optional<EngineMethod> engine_method = r_function.name == "_init" ? std::nullopt : engine.find_method(cls.native_base, r_function.name);
	declare_function(r_function, engine_method && engine_method->is_virtual ? std::optional<DeclId>(engine_id(engine_method->owner, r_function.name)) : std::nullopt);
	if (engine_method && !engine_method->is_virtual) {
		error(r_function.name_token, "\"" + r_function.name + "()\" is a method of " + cls.extends + " that cannot be overridden.");
	}
	r_function.is_override = engine_method && engine_method->is_virtual;
	// The engine calls it by name, so it is pub unwritten (spec §4.2).
	r_function.is_pub = r_function.is_pub || r_function.is_override;
	if (r_function.is_async) {
		if (r_function.name == "_init") {
			error(r_function.name_token, "_init() cannot be async: construction does not wait for it.");
		} else if (r_function.is_override && !engine_method->return_type.is_error() && engine_method->return_type.kind != TypeKind::Void) {
			error(r_function.name_token, "An engine virtual method returning " + engine_method->return_type.error_text() + " cannot be async: the engine takes the result at once, without waiting.");
		}
	}
	// It takes as many arguments as the engine passes (spec §4.6).
	if (r_function.is_override && !signature_of(r_function).takes(engine_method->params.size())) {
		error(r_function.name_token, "\"" + r_function.name + "()\" overrides an engine method with " + std::to_string(engine_method->params.size()) + " parameter(s).");
	}
	for (size_t i = 0; i < r_function.params.size(); i++) {
		ParamDecl &param = r_function.params[i];
		// What the engine passes in it: an argument, or each from here on.
		std::vector<Type> engine_types;
		for (size_t j = i; r_function.is_override && j < engine_method->params.size() && (j == i || param.is_rest); j++) {
			Type engine_type = engine_method->params[j].type;
			// The engine passes its own objects to virtual methods.
			engine_type.nullable = false;
			if (!engine_type.is_storable()) {
				error(param.name_token, "Parameters of type " + engine_type.error_text() + " are not supported yet.");
				engine_type = Type::of(TypeKind::Error);
			}
			engine_types.push_back(engine_type);
		}
		if (param.declared_type) {
			param.type = resolve(*param.declared_type, false);
			check_engine_param(param, engine_types, param.declared_type->range);
			param.slot = param.is_rest ? -1 : wide_slot(parameter_slot(r_function, i), param.name_token, *param.declared_type, param.type);
		} else if (param.infers_type) {
			// infer_params() types it and compares.
		} else if (!param.is_rest && !engine_types.empty()) {
			// The type comes from the overridden declaration (spec §4.6).
			param.type = engine_types[0];
		} else if (!r_function.accessor_of.empty()) {
			// An inline setter takes the member's type (check_accessors()).
		} else if (!param.is_rest && (param.slot = untyped_slot(parameter_slot(r_function, i), param.name_token)) >= 0) {
			param.type = tried(param.slot);
		} else {
			untyped(param);
		}
	}
	check_rest(r_function);
	check_defaults(r_function);
	if (r_function.is_static && r_function.is_override) {
		error(r_function.name_token, "\"" + r_function.name + "()\" overrides an engine method and cannot be static.");
	}

	if (r_function.name == "_init" && r_function.return_type_ref && r_function.return_type_ref->name != "void") {
		error(r_function.return_type_ref->range, "_init() returns nothing.");
	}
	// Called once when the class loads, as GDScript's
	// (modules/gdscript/gdscript_parser.cpp:1751-1757; spec §4.8).
	if (r_function.name == "_static_init" && (!r_function.is_static || !r_function.params.empty() || r_function.is_async || (r_function.return_type_ref && r_function.return_type_ref->name != "void"))) {
		error(r_function.name_token, "_static_init() is static, takes no parameters, returns nothing and cannot await.");
	}

	if (r_function.return_type_ref) {
		r_function.return_type = resolve(*r_function.return_type_ref, true);
		// Covariant (spec §4.6): the engine takes any value where it declares
		// a Variant, as for _iter_get() (§5.7).
		const Type &overridden = r_function.is_override ? engine_method->return_type : Type::of(TypeKind::Error);
		if (!override_assignable(r_function.return_type, overridden) && (overridden.kind != TypeKind::Variant || r_function.return_type.kind == TypeKind::Void)) {
			error(r_function.return_type_ref->range, "The overridden method returns " + engine_method->return_type.error_text() + ".");
		}
		r_function.slot = wide_slot({ Inflows::Kind::Return, r_function.name }, r_function.name_token, *r_function.return_type_ref, r_function.return_type);
	} else if (r_function.is_override) {
		r_function.return_type = engine_method->return_type;
		if (r_function.return_type.kind != TypeKind::Void && !r_function.return_type.is_storable()) {
			error(r_function.name_token, "Return values of type " + r_function.return_type.error_text() + " are not supported yet.");
			r_function.return_type = Type::of(TypeKind::Error);
		}
	} else if (r_function.accessor_of.empty() && r_function.name != "_init" && returns_value(r_function.body) && (r_function.slot = untyped_slot({ Inflows::Kind::Return, r_function.name }, r_function.name_token)) >= 0) {
		r_function.return_type = tried(r_function.slot);
	} else {
		r_function.return_type = Type::of(TypeKind::Void);
	}
}

// A parameter may accept more than the overridden one does, such as T? for
// T (spec §4.6).
void Checker::check_engine_param(const ParamDecl &p_param, const std::vector<Type> &p_engine_types, const TokenRange &p_at) {
	const Type taken = p_param.is_rest ? rest_element(p_param.type) : p_param.type;
	for (const Type &engine_type : p_engine_types) {
		if (!engine_type.is_error() && !taken.is_error() && !assignable(engine_type, taken)) {
			error(p_at, p_param.is_rest ? "The overridden method passes " + engine_type.error_text() + " in this rest parameter." : "The overridden method declares this parameter as " + engine_type.error_text() + ".");
		}
	}
}

// The parameters written `name := value` take the types of their default
// values, as a local variable takes its initializer's (spec §4.6). The
// values see self and the parameters before them, and are checked here
// only. A member they read is checked first when it is not yet.
void Checker::infer_params(FuncDecl &r_function) {
	if (r_function.inference != FuncDecl::Inference::Waiting) {
		return;
	}
	r_function.inference = FuncDecl::Inference::Running;
	{
		const ScopedValue scope(context(), CheckContext());
		function = &r_function;
		scopes.emplace_back();
		const ScopedValue locals(r_function.locals, std::vector<LocalInfo>());
		const ScopedValue depth(inferring_params, inferring_params + 1);
		for (StructDecl &decl : cls.structs) {
			if (r_function.of_struct && is_own(r_function, decl.methods)) {
				structure = &decl;
				structure_type = Type::structure(display_name(cls, options.path) + "." + decl.name, options.path);
			}
		}
		if (r_function.of_struct && !r_function.is_static) {
			scopes.back()["self"] = 0;
			r_function.locals.push_back({ "self", structure_type, r_function.name_token });
		}
		const FuncDecl *parent = r_function.name == "_init" || r_function.of_struct ? nullptr : base_function(r_function.name);
		const std::optional<EngineMethod> engine_method = r_function.is_override && !parent ? engine.find_method(cls.native_base, r_function.name) : std::nullopt;
		for (size_t i = 0; i < r_function.params.size(); i++) {
			ParamDecl &param = r_function.params[i];
			if (param.infers_type && param.default_value) {
				param.type = param.default_value->kind == ExprKind::Error ? Type::of(TypeKind::Error) : inferred(check_initializer(*param.default_value, Type::of(TypeKind::Error), { param.default_value.get(), param.name_token, false }), param.name_token, param.name);
				const std::optional<Type> base = parent && !classes.errors_in(parent) ? signature_of(*parent).argument(i) : std::nullopt;
				if (base && !override_assignable(*base, param.type)) {
					error(param.name_token, "The override narrows its base parameter type.");
				}
				if (engine_method && i < engine_method->params.size() && engine_method->params[i].type.is_storable()) {
					Type engine_type = engine_method->params[i].type;
					engine_type.nullable = false;
					check_engine_param(param, { engine_type }, param.default_value->range);
				}
			}
			scopes.back()[param.name] = int(r_function.locals.size());
			r_function.locals.push_back({ param.name, param.type, param.name_token });
		}
	}
	r_function.inference = FuncDecl::Inference::Done;
}

// Before the types of a function's parameters are read: this class's are
// inferred first. One still unknown is one whose default value needs it,
// or one of a class around this one that is being declared.
void Checker::known_params(const FuncDecl &p_function) {
	if (p_function.inference == FuncDecl::Inference::Done) {
		return;
	}
	for (FuncDecl &own : cls.functions) {
		if (&own == &p_function) {
			infer_params(own);
		}
	}
	for (StructDecl &decl : cls.structs) {
		for (FuncDecl &method : decl.methods) {
			if (&method == &p_function) {
				infer_params(method);
			}
		}
	}
	if (p_function.inference == FuncDecl::Inference::Done) {
		return;
	}
	for (const ParamDecl &param : p_function.params) {
		if (param.infers_type && param.type.is_error()) {
			error(param.name_token, "The type of parameter \"" + param.name + "\" is needed before its default value can give it; write the type, as in `" + param.name + ": T = value`.");
		}
	}
}

// A function's default values see self and the parameters before them
// (spec §4.6). A lambda's see what its body does, and are checked with it
// only (§3.11).
void Checker::declare_params(FuncDecl &r_function, bool p_defaults) {
	// The parameters are the first locals, before what a lambda's defaults
	// capture.
	const size_t first = r_function.locals.size();
	for (const ParamDecl &param : r_function.params) {
		r_function.locals.push_back({ param.name, param.type, param.name_token });
		r_function.locals.back().written = param.declared_type ? &*param.declared_type : nullptr;
		r_function.locals.back().slot = param.slot;
	}
	for (size_t i = 0; i < r_function.params.size(); i++) {
		ParamDecl &param = r_function.params[i];
		// What a syntax error left is reported; one that gives the type of a
		// function's parameter is checked with the signature.
		const bool checked = p_defaults && param.default_value && param.default_value->kind != ExprKind::Error;
		if (checked && param.infers_type && r_function.is_lambda && param.type.is_error()) {
			param.type = r_function.locals[first + i].type = inferred(check_value(*param.default_value), param.name_token, param.name);
		} else if (checked && (!param.infers_type || r_function.is_lambda)) {
			const Type value = check_value(*param.default_value, written_target(param.declared_type.has_value(), param.type));
			flow(param.slot, value, *param.default_value);
			expect_assignable(*param.default_value, value, param.type, "use", param.declared_type ? &*param.declared_type : nullptr);
		}
		if (scopes.back().count(param.name)) {
			error(param.name_token, "Parameter \"" + param.name + "\" is declared twice.");
		}
		refuse_global_name(param.name, param.name_token);
		scopes.back()[param.name] = int(first + i);
		refer_local(param.name_token, param.type);
	}
}

void Checker::check_body(FuncDecl &r_function) {
	function = &r_function;
	scopes = { {} };
	narrowed = { {} };
	if (r_function.of_struct && !r_function.is_static) {
		scopes.back()["self"] = 0;
		r_function.locals.push_back({ "self", structure_type, r_function.name_token });
	}
	declare_params(r_function, true);
	const size_t cursor = completion ? cls.source->text.find(CURSOR) : std::string::npos;
	// Other files use what _init assigns, so a check of
	// their declarations checks its body for that, without its errors.
	const bool init = r_function.name == "_init" && !r_function.is_static;
	const bool for_others = init && (options.mode == CheckMode::ForOthers || options.mode == CheckMode::ForOthersWithScenes || options.mode == CheckMode::Scene);
	if (!for_others && options.mode != CheckMode::Program && (cursor < cls.source->begin(r_function.range) || cursor >= cls.source->end(r_function.range))) {
		function = nullptr;
		scopes.clear();
		return;
	}
	Tentative body(*this);
	check_block(r_function.body);
	const bool ends = always_ends(r_function.body, false);
	if (!ends) {
		// GDScript returns null
		// (modules/gdscript/gdscript_byte_codegen.cpp:184,
		// modules/gdscript/gdscript_vm.cpp:496, 3944-3949, 4027; 6b1d992).
		flow(r_function.slot, Type::of(TypeKind::None), TokenRange{ r_function.name_token, r_function.name_token });
	}
	if (r_function.has_body && r_function.return_type.kind != TypeKind::Void && !r_function.return_type.is_error() && !ends) {
		error(r_function.name_token, "Not all paths of \"" + r_function.name + "()\" return a value.");
		const std::optional<Fix::Edit> edit = r_function.body.empty() ? std::nullopt : line_after(r_function.body.back()->range, r_function.body.front()->range.first, "return None");
		if (assignable(Type::of(TypeKind::None), r_function.return_type) && edit) {
			fix(Fix{ "Write return None", FixKind::ReturnNone, { *edit } });
		}
	}
	const auto stored = r_function.accessor_of.empty() ? member_index.end() : member_index.find(r_function.accessor_of);
	if (stored != member_index.end() && cls.all_members[stored->second]->setter == r_function.name && cls.all_members[stored->second]->must_assign) {
		check_setter_awaits(r_function, stored->second);
	}
	if (init) {
		std::set<int> reported;
		Assigned returned;
		const Assigned at_end = walk_block(r_function.body, std::set<int>(), [&](const Expr &p_expr, std::set<int> &r_assigned) { init_reads(p_expr, r_assigned, reported); }, returned);
		for (const int member : joined(at_end, returned).value_or(std::set<int>())) {
			r_function.assigned.push_back(cls.all_members[member]->name);
		}
	}
	body.keep = !for_others;
	function = nullptr;
	scopes.clear();
}

/* Interfaces (spec §3.9) */

// The signatures of the interfaces the class declares (spec §3.9).
void Checker::declare_interfaces() {
	for (InterfaceDecl &interface : cls.interfaces) {
		refer(interface.name_token, script_id(options.path, interface.name), SymbolKind::Class);
		for (FuncDecl &method : interface.methods) {
			refuse_new(method);
			refer(method.name_token, script_id(options.path, interface.name + "." + method.name), SymbolKind::Method);
			for (ParamDecl &param : method.params) {
				if (!param.declared_type) {
					// `x := value` is reported for its value.
					if (!param.infers_type || param.elides_default()) {
						untyped(param);
					}
					continue;
				}
				param.type = resolve(*param.declared_type, false);
			}
			method.inference = FuncDecl::Inference::Done;
			check_rest(method);
			check_defaults(method, true);
			method.return_type = method.return_type_ref ? resolve(*method.return_type_ref, true) : Type::of(TypeKind::Void);
		}
		std::unordered_set<std::string> members;
		for (const FuncDecl &method : interface.methods) {
			members.insert(method.name);
		}
		for (InterfaceProperty &property : interface.properties) {
			if (!members.insert(property.name).second) {
				error(property.name_token, "\"" + property.name + "\" is already declared in " + interface.name + ".");
			}
			refer(property.name_token, script_id(options.path, interface.name + "." + property.name), SymbolKind::Property);
			property.type = resolve(property.type_ref, false);
		}
		for (SignalDecl &signal : interface.signals) {
			if (!members.insert(signal.name).second) {
				error(signal.name_token, "\"" + signal.name + "\" is already declared in " + interface.name + ".");
			}
			refer(signal.name_token, script_id(options.path, interface.name + "." + signal.name), SymbolKind::Signal);
			type_signal_params(signal);
		}
		for (const TypeRef &ref : interface.extends) {
			const Type parent = resolve(ref, false);
			if (!parent.is_error() && !parent.is_interface) {
				error(ref.range, parent.error_text() + " is not an interface.");
			} else if (!parent.is_error()) {
				interface.parents.push_back(parent);
			}
		}
	}
	for (const InterfaceDecl &interface : cls.interfaces) {
		check_interface_parents(interface);
	}
}

// What an interface extends (spec §3.9): no cycle, and each name with one
// signature, or a method redeclared with a narrower return type.
void Checker::check_interface_parents(const InterfaceDecl &p_interface) {
	const Type self = Type::interface(display_name(cls, options.path) + "." + p_interface.name, options.path);
	const std::vector<Type> up = interface_order(p_interface.parents);
	if (std::any_of(up.begin(), up.end(), [&](const Type &p_up) { return p_up == self; })) {
		error(p_interface.name_token, p_interface.name + " extends itself.");
		return;
	}
	const std::vector<InterfaceMember> all = interface_members({ self });
	for (const Type &parent : p_interface.parents) {
		for (const InterfaceMember &inherited : interface_members({ parent })) {
			if (const std::optional<std::pair<InterfaceMember, uint32_t>> mine = own_interface_member(p_interface, self, inherited.name())) {
				if (!fits_inherited(mine->first, inherited, true)) {
					error(mine->second, "\"" + inherited.name() + "\" does not fit \"" + inherited.name() + "\" of " + inherited.owner.error_name() + ".");
				}
				continue;
			}
			// Another parent's must agree, unless one extends the other.
			const auto found = std::find_if(all.begin(), all.end(), [&](const InterfaceMember &p_known) { return p_known.name() == inherited.name(); });
			if (found != all.end() && !(found->owner == inherited.owner) && !is_a(found->owner, inherited.owner) && !fits_inherited(*found, inherited, false)) {
				error(p_interface.name_token, found->owner.error_name() + " and " + inherited.owner.error_name() + " declare \"" + inherited.name() + "\" differently; redeclare it in " + p_interface.name + ".");
			}
		}
	}
}

// A member the interface itself declares, and its name's token.
std::optional<std::pair<Checker::InterfaceMember, uint32_t>> Checker::own_interface_member(const InterfaceDecl &p_interface, const Type &p_self, const std::string &p_name) {
	for (const FuncDecl &method : p_interface.methods) {
		if (method.name == p_name) {
			return std::pair(InterfaceMember{ &method, nullptr, nullptr, p_self }, method.name_token);
		}
	}
	for (const InterfaceProperty &property : p_interface.properties) {
		if (property.name == p_name) {
			return std::pair(InterfaceMember{ nullptr, &property, nullptr, p_self }, property.name_token);
		}
	}
	for (const SignalDecl &signal : p_interface.signals) {
		if (signal.name == p_name) {
			return std::pair(InterfaceMember{ nullptr, nullptr, &signal, p_self }, signal.name_token);
		}
	}
	return std::nullopt;
}

// Whether a member stands for one an interface inherits: a method with the
// same parameters and a return type that is the same or narrower, when it
// redeclares it; otherwise the same signature, the same property type, or
// the same signal arguments. A property that must be writable stands for
// one that need only be readable, not the other way.
bool Checker::fits_inherited(const InterfaceMember &p_member, const InterfaceMember &p_inherited, bool p_redeclared) const {
	if (p_member.method && p_inherited.method) {
		Signature member = signature_of(*p_member.method);
		const Signature inherited = signature_of(*p_inherited.method);
		if (p_redeclared && assignable(member.result, inherited.result)) {
			member.result = inherited.result;
		}
		return member == inherited;
	}
	if (p_member.property && p_inherited.property) {
		return p_member.property->type == p_inherited.property->type && (!p_member.property->is_readonly || p_inherited.property->is_readonly || !p_redeclared);
	}
	if (p_member.signal && p_inherited.signal) {
		return param_types(p_member.signal->params) == param_types(p_inherited.signal->params);
	}
	return false;
}

// `implements I`: the class has every method of I and of the interfaces I
// extends, pub and with the same signature, and is each of those
// interfaces (spec §3.9).
void Checker::check_implements() {
	std::vector<std::pair<Type, const TypeRef *>> named;
	for (const TypeRef &ref : cls.implements) {
		const Type type = resolve(ref, false);
		if (type.is_error()) {
			continue;
		}
		if (!type.is_interface) {
			error(ref.range, type.error_text() + " is not an interface.");
			continue;
		}
		named.push_back({ type, &ref });
		for (const Type &interface : interface_order({ type })) {
			if (std::find(cls.implemented.begin(), cls.implemented.end(), interface) == cls.implemented.end()) {
				cls.implemented.push_back(interface);
			}
		}
	}
	for (const Type &interface : cls.implemented) {
		if (const InterfaceDecl *decl = interface_decl(interface)) {
			for (const FuncDecl &method : decl->methods) {
				cls.interface_methods.push_back(&method);
			}
		}
	}
	for (const auto &entry : named) {
		const Type &type = entry.first;
		const TypeRef &ref = *entry.second;
		// One that another named interface extends is checked with it.
		if (std::any_of(named.begin(), named.end(), [&](const auto &p_other) { return !(p_other.first == type) && is_a(p_other.first, type); })) {
			continue;
		}
		own_interfaces.push_back({ type, &ref });
		const size_t reported = errors.size();
		const InterfaceDecl *interface = interface_decl(type);
		if (!interface) {
			error(ref.range, type.script + " has errors.");
			note_implementation(type, ref, reported);
			continue;
		}
		for (const InterfaceMember &member : interface_members({ type })) {
			if (!member.method) {
				continue;
			}
			const FuncDecl &method = *member.method;
			const auto found = function_index.find(method.name);
			if (found == function_index.end()) {
				error(ref.range, "The class does not implement " + method.name + "() of " + member.owner.error_name() + ".");
				continue;
			}
			const FuncDecl &function = *cls.all_functions[found->second];
			if (is_own(function, cls.functions)) {
				refer(function.name_token, script_id(options.path, function.name), SymbolKind::Method, interface_member_id(member));
			}
			if (const auto message = broken_in(cls, function, &ClassDecl::functions)) {
				error(ref.range, *message);
				continue;
			}
			known_params(function);
			if (!function.is_pub) {
				error(own_name(function, cls.functions, ref.range), "\"" + function.name + "()\" implements " + member.owner.error_name() + " and must be pub.");
				fix(pub_fix(declaring(cls, function, &ClassDecl::functions).path, function.name_token));
			}
			if (function.is_static) {
				error(own_name(function, cls.functions, ref.range), "\"" + function.name + "()\" implements " + member.owner.error_name() + ", so it cannot be static.");
			}
			// It gives the defaults of the arguments that a call through the
			// interface may leave out, and may have more.
			Signature own = signature_of(function);
			const Signature required = signature_of(method);
			const bool defaults = own.optional >= required.optional;
			own.optional = required.optional;
			if (own == required && !defaults) {
				error(own_name(function, cls.functions, ref.range), "\"" + function.name + "()\" implements " + member.owner.error_name() + ", whose callers may leave out \"" + function.params[required.required()].name + "\"; give it a default value.");
			} else if (!(own == required)) {
				error(own_name(function, cls.functions, ref.range), "\"" + function.name + "()\" does not have the signature that " + member.owner.error_name() + " declares, " + signature_text(method) + ".");
			}
		}
		note_implementation(type, ref, reported);
	}
}

// That the class has errors in implementing the interface, when some were
// reported since `p_reported`.
void Checker::note_implementation(const Type &p_interface, const TypeRef &p_ref, size_t p_reported) {
	const auto &noted = cls.implemented_with_errors;
	if (errors.size() == p_reported || std::any_of(noted.begin(), noted.end(), [&](const auto &p_noted) { return p_noted.first == p_interface; })) {
		return;
	}
	cls.implemented_with_errors.push_back({ p_interface, { script_file(options.path), cls.source->position(cls.source->begin(p_ref.range)).line } });
}

// A class used as an interface that it or a base has errors in implementing
// in another file, refused as broken() refuses other declarations with errors.
void Checker::expect_implemented(const Expr &p_value, const Type &p_from, const Type &p_to) {
	if (!p_to.is_interface || p_from.is_interface || !is_script_path(p_from.script)) {
		return;
	}
	const ClassDecl *decl = script_decl(p_from.script);
	if (!decl) {
		return;
	}
	Type interface = p_to;
	interface.nullable = false;
	for (const auto &[type, at] : decl->implemented_with_errors) {
		if (type == interface && !in_this_file(at.first)) {
			Type from = p_from;
			from.nullable = false;
			error(p_value.range, from.error_text() + " implements " + interface.error_text() + " with errors " + errors_at(from.error_text(), at) + ".");
		}
	}
}

// The properties and signals the class's interfaces require, after the
// members' types and the signals are known (spec §3.9): a pub member of the
// same type, or an inherited engine property, which must have a setter
// unless the requirement is @readonly; a pub signal with the same arguments,
// its own, inherited or of the engine class.
void Checker::check_interface_properties() {
	for (const auto &[type, ref] : own_interfaces) {
		const size_t reported = errors.size();
		for (const InterfaceMember &member : interface_members({ type })) {
			if (member.signal) {
				check_interface_signal(member, *ref);
			}
			if (!member.property || member.property->type.is_error()) {
				continue;
			}
			const InterfaceProperty &required = *member.property;
			const std::string owner = member.owner.error_name();
			const auto found = member_index.find(required.name);
			if (found != member_index.end()) {
				const VarDecl &provided = *cls.all_members[found->second];
				if (is_own(provided, cls.members)) {
					refer(provided.name_token, script_id(options.path, provided.name), SymbolKind::Property, interface_member_id(member));
				}
				if (!provided.is_pub) {
					error(own_name(provided, cls.members, ref->range), "\"" + provided.name + "\" implements " + owner + " and must be pub.");
					fix(pub_fix(declaring(cls, provided, &ClassDecl::members).path, provided.name_token));
				} else if (!provided.type.is_error() && provided.type != required.type) {
					error(own_name(provided, cls.members, ref->range), "\"" + provided.name + "\" has type " + provided.type.error_text() + ", but " + owner + " requires " + required.type.error_text() + ".");
				}
				continue;
			}
			const auto property = engine.find_property(cls.native_base, required.name);
			if (!property) {
				error(ref->range, "The class does not implement the property \"" + required.name + "\" of " + owner + ".");
			} else if (property->type != required.type) {
				error(ref->range, "The engine property \"" + required.name + "\" has type " + property->type.error_text() + ", but " + owner + " requires " + required.type.error_text() + ".");
			} else if (!property->writable && !required.is_readonly) {
				error(ref->range, "The engine property \"" + required.name + "\" is read-only, so it satisfies only a @readonly property of " + owner + ".");
			}
		}
		note_implementation(type, *ref, reported);
	}
}

void Checker::check_interface_signal(const InterfaceMember &p_member, const TypeRef &p_ref) {
	const SignalDecl &required = *p_member.signal;
	const Type wanted = signal_of(required);
	if (std::any_of(wanted.args.begin(), wanted.args.end(), [](const Type &p_type) { return p_type.is_error(); })) {
		return;
	}
	const std::string owner = p_member.owner.error_name();
	const auto found = signal_index.find(required.name);
	if (found != signal_index.end()) {
		const SignalDecl &provided = *cls.all_signals[found->second];
		if (is_own(provided, cls.signals)) {
			refer(provided.name_token, script_id(options.path, provided.name), SymbolKind::Signal, interface_member_id(p_member));
		}
		const Type given = signal_of(provided);
		if (!provided.is_pub) {
			error(own_name(provided, cls.signals, p_ref.range), "\"" + provided.name + "\" implements " + owner + " and must be pub.");
			fix(pub_fix(declaring(cls, provided, &ClassDecl::signals).path, provided.name_token));
		} else if (std::none_of(given.args.begin(), given.args.end(), [](const Type &p_type) { return p_type.is_error(); }) && given != wanted) {
			error(own_name(provided, cls.signals, p_ref.range), "\"" + provided.name + "\" is " + given.error_text() + ", but " + owner + " requires " + wanted.error_text() + ".");
		}
		return;
	}
	const auto signal = engine.find_signal(cls.native_base, required.name);
	if (!signal) {
		error(p_ref.range, "The class does not implement the signal \"" + required.name + "\" of " + owner + ".");
	} else if (signal_type(*signal) != wanted) {
		error(p_ref.range, "The engine signal \"" + required.name + "\" is " + signal_type(*signal).error_text() + ", but " + owner + " requires " + wanted.error_text() + ".");
	}
}

/* Structs (spec §3.6) */

// The fields of the structs the class declares (spec §3.6); the types that
// only default values give come with check_field_defaults().
void Checker::declare_structs() {
	for (StructDecl &decl : cls.structs) {
		refer(decl.name_token, script_id(options.path, decl.name), SymbolKind::Class);
		std::unordered_set<std::string> fields;
		for (VarDecl &field : decl.fields) {
			refer(field.name_token, script_id(options.path, decl.name + "." + field.name), SymbolKind::Property);
			if (!fields.insert(field.name).second) {
				error(field.name_token, "The field \"" + field.name + "\" is already declared in " + decl.name + ".");
			}
			refuse_global_name(field.name, field.name_token);
			field.type = field.declared_type ? resolve(*field.declared_type, false) : Type::of(TypeKind::Error);
			if (!field.initializer && !field.declared_type) {
				error(field.name_token, "\"" + field.name + "\" needs a type or a default value.");
			}
		}
		for (FuncDecl &method : decl.methods) {
			const std::string name = method.name.substr(decl.name.size() + 1);
			refuse_global_name(name, method.name_token);
			if (fields.count(name) || function_index.count(method.name)) {
				error(method.name_token, "\"" + name + "\" is already declared in " + decl.name + ".");
				continue;
			}
			function_index[method.name] = int(cls.all_functions.size());
			cls.all_functions.push_back(&method);
		}
	}
}

// A struct or an enum with payloads that holds itself without a container
// has no finite size (spec §3.6). Once the fields of both are resolved.
void Checker::check_held_cycles() {
	std::vector<std::string> held;
	for (const StructDecl &decl : cls.structs) {
		held.push_back(decl.name);
	}
	for (const EnumDecl &decl : cls.enums) {
		if (decl.has_payloads && !decl.name.empty()) {
			held.push_back(decl.name);
		}
	}
	for (const std::string &name : held) {
		std::vector<std::string> cycle;
		std::unordered_set<std::string> seen;
		if (holds(cls, options.path, name, options.path + "::" + name, cycle, seen)) {
			std::string fields;
			for (const std::string &field : cycle) {
				fields += (fields.empty() ? "" : ", ") + field;
			}
			const StructDecl *found = cls.find_struct(name);
			error(found ? found->name_token : cls.find_enum(name)->name_token, name + " contains itself through " + fields + ", so it has no finite size; hold it in a container or a RefCounted class.");
		}
	}
}

// Once the signatures are known, as for member initializers. A default
// value sees what a static method of the struct sees, which is no field.
void Checker::check_field_defaults() {
	for (StructDecl &decl : cls.structs) {
		structure = &decl;
		structure_type = Type::structure(display_name(cls, options.path) + "." + decl.name, options.path);
		for (VarDecl &field : decl.fields) {
			if (!field.initializer) {
				continue;
			}
			field_default = &field;
			const Type value = check_value(*field.initializer, field.type);
			field_default = nullptr;
			if (field.declared_type) {
				expect_assignable(*field.initializer, value, field.type, "assign");
			} else {
				field.type = inferred(value, field.name_token, field.name);
			}
		}
	}
	structure = nullptr;
}

// The fields of the struct, or of the variants of the enum with payloads,
// that the header declares by that name, each as an error names it.
std::vector<std::pair<std::string, const VarDecl *>> Checker::value_fields(const ClassDecl &p_header, const std::string &p_name) {
	std::vector<std::pair<std::string, const VarDecl *>> fields;
	if (const StructDecl *found = p_header.find_struct(p_name)) {
		for (const VarDecl &field : found->fields) {
			fields.push_back({ p_name + "." + field.name, &field });
		}
	} else if (const EnumDecl *found = p_header.find_enum(p_name)) {
		for (const EnumValueDecl &value : found->values) {
			for (const VarDecl &field : value.fields) {
				fields.push_back({ p_name + "." + value.name + "." + field.name, &field });
			}
		}
	}
	return fields;
}

// Whether the struct or the enum with payloads holds `p_target`
// ("script::Name") in its slot, directly or through other ones, with the
// field types their classes resolved; `r_cycle` lists the fields on the
// way. A class whose declarations are being checked is not followed: the
// check of the cycle's first class sees all the others.
bool Checker::holds(const ClassDecl &p_decl, const std::string &p_path, const std::string &p_name, const std::string &p_target, std::vector<std::string> &r_cycle, std::unordered_set<std::string> &r_seen) {
	if (!r_seen.insert(p_path + "::" + p_name).second) {
		return false;
	}
	for (const auto &[label, field] : value_fields(p_decl, p_name)) {
		for (const Type &type : held_types(field->type)) {
			const ClassDecl *decl = type == Type::conversion_error() ? nullptr : script_decl(type.script);
			if (!decl) {
				continue;
			}
			r_cycle.push_back(label);
			if (type.script + "::" + type.interface_name() == p_target || holds(*decl, type.script, type.interface_name(), p_target, r_cycle, r_seen)) {
				return true;
			}
			r_cycle.pop_back();
		}
	}
	return false;
}

/* pub signatures and what the engine sees (spec §4.2, §10.1) */

// The part of a type that is not seen everywhere: a struct, an enum, an
// interface or an inner class without pub, or one inside a class without
// it (spec §4.2); nullopt when there is none. The error says that `p_but`,
// and with `p_fixed` the fix makes it pub. The declaration of the class at
// `p_owner` whose name is token `p_name` counts as pub, as a fix makes it.
std::optional<Checker::Refusal> Checker::hidden_part(const Type &p_type, const std::string &p_but, bool p_fixed, const std::string &p_owner, uint32_t p_name) const {
	for (const Type &arg : p_type.args) {
		if (std::optional<Refusal> part = hidden_part(arg, p_but, p_fixed, p_owner, p_name)) {
			return part;
		}
	}
	if (p_type.values && p_type.values->is_engine) {
		return std::nullopt;
	}
	Type shown = p_type;
	shown.nullable = false;
	const auto refusal = [&](const auto *p_decl, const std::string &p_class) {
		if (!p_decl || p_decl->is_pub || (p_decl->name_token == p_name && p_class == p_owner)) {
			return std::optional<Refusal>();
		}
		return std::optional<Refusal>(Refusal{ shown.error_text() + " is not pub, but " + p_but + ".", p_fixed ? pub_fix(p_class, p_decl->name_token, p_decl->range) : std::nullopt });
	};
	const ClassDecl *header = script_header(p_type.script);
	const std::string name = p_type.interface_name();
	std::optional<Refusal> found;
	if (header && p_type.kind == TypeKind::Struct) {
		found = refusal(header->find_struct(name), p_type.script);
	} else if (header && (p_type.kind == TypeKind::Enum || p_type.kind == TypeKind::PayloadEnum)) {
		found = refusal(header->find_enum(name), p_type.script);
	} else if (header && p_type.is_interface) {
		const auto decl = std::find_if(header->interfaces.begin(), header->interfaces.end(), [&](const InterfaceDecl &p_decl) { return p_decl.name == name; });
		found = refusal(decl == header->interfaces.end() ? nullptr : &*decl, p_type.script);
	}
	for (std::string path = p_type.script; !found && path.find("::") != std::string::npos; path = path.substr(0, path.rfind("::"))) {
		found = refusal(script_header(path), path.substr(0, path.rfind("::")));
	}
	return found;
}

static std::vector<Type> signature_types(const FuncDecl &p_function) {
	std::vector<Type> types = param_types(p_function.params);
	types.insert(types.begin(), p_function.return_type);
	return types;
}

// What each declaration of `p_cls` shows when it is pub: the types of its
// signature, of a struct's fields and methods, of an enum's variants and of
// an interface's members and parents.
std::vector<Checker::ShownPart> Checker::shown_parts(const ClassDecl &p_cls) {
	std::vector<ShownPart> parts;
	const auto shows = [&](const auto &p_decl, uint32_t p_token, const std::string &p_what, std::vector<Type> p_types) {
		parts.push_back({ p_decl.name_token, p_decl.is_pub, { p_token, p_token }, p_what + " shows it", std::move(p_types) });
	};
	for (const std::vector<VarDecl> *variables : { &p_cls.members, &p_cls.static_vars }) {
		for (const VarDecl &variable : *variables) {
			shows(variable, variable.name_token, "the pub \"" + variable.name + "\"", { variable.type });
		}
	}
	for (const ConstDecl &constant : p_cls.constants) {
		shows(constant, constant.name_token, "the pub \"" + constant.name + "\"", { constant.type });
	}
	for (const FuncDecl &function : p_cls.functions) {
		shows(function, function.name_token, "the pub \"" + function.name + "()\"", signature_types(function));
	}
	for (const SignalDecl &signal : p_cls.signals) {
		shows(signal, signal.name_token, "the pub signal \"" + signal.name + "\"", param_types(signal.params));
	}
	for (const StructDecl &decl : p_cls.structs) {
		for (const VarDecl &field : decl.fields) {
			shows(decl, field.name_token, "the field \"" + field.name + "\" of the pub " + decl.name, { field.type });
		}
		for (const FuncDecl &method : decl.methods) {
			shows(decl, method.name_token, "the method \"" + method.name.substr(decl.name.size() + 1) + "()\" of the pub " + decl.name, signature_types(method));
		}
	}
	for (const EnumDecl &decl : p_cls.enums) {
		for (size_t v = 0; decl.has_payloads && decl.type.values && v < decl.values.size(); v++) {
			std::vector<Type> fields;
			for (const VarDecl &field : decl.values[v].fields) {
				fields.push_back(field.type);
			}
			shows(decl, decl.values[v].name_token, "the variant " + decl.values[v].name + " of the pub " + decl.name, fields);
		}
	}
	for (const InterfaceDecl &decl : p_cls.interfaces) {
		for (const FuncDecl &method : decl.methods) {
			shows(decl, method.name_token, "the method \"" + method.name + "()\" of the pub " + decl.name, signature_types(method));
		}
		for (const InterfaceProperty &property : decl.properties) {
			shows(decl, property.name_token, "the property \"" + property.name + "\" of the pub " + decl.name, { property.type });
		}
		for (const SignalDecl &signal : decl.signals) {
			shows(decl, signal.name_token, "the signal \"" + signal.name + "\" of the pub " + decl.name, param_types(signal.params));
		}
		// Its parents' members, wherever it is seen.
		if (!decl.extends.empty()) {
			parts.push_back({ decl.name_token, decl.is_pub, { decl.extends.front().range.first, decl.extends.back().range.last }, "the pub " + decl.name + " extends it", decl.parents });
		}
	}
	return parts;
}

// A pub declaration shows the types of its signature wherever it is seen,
// so each of them must be seen there too (spec §4.2).
void Checker::check_pub_signatures() {
	for (const ShownPart &part : shown_parts(cls)) {
		for (const Type &type : part.pub ? part.types : std::vector<Type>()) {
			if (const std::optional<Refusal> hidden = hidden_part(type, part.but)) {
				error(part.at, *hidden);
				break;
			}
		}
	}
}

// Types whose None the engine would lose where it sees the value (spec
// §10.1): of pub members, constants and functions, of signals, which
// always pass through the engine, and what overrides of engine methods and
// coroutines return (§9.8).
void Checker::check_engine_options() {
	const auto check = [&](uint32_t p_token, const std::string &p_what, const Type &p_type) {
		const std::string loss = encoding_loss(p_type, "the engine", false);
		if (!loss.empty()) {
			error(p_token, p_what + " " + p_type.error_text() + ", but " + loss);
		}
	};
	for (const std::vector<VarDecl> *variables : { &cls.members, &cls.static_vars }) {
		for (const VarDecl &variable : *variables) {
			if (variable.is_pub) {
				check(variable.name_token, "The pub \"" + variable.name + "\" has type", variable.type);
			}
		}
	}
	for (const ConstDecl &constant : cls.constants) {
		if (constant.is_pub) {
			check(constant.name_token, "The pub \"" + constant.name + "\" has type", constant.type);
		}
	}
	for (const FuncDecl &function : cls.functions) {
		if (function.is_pub || function.is_async) {
			check(function.name_token, "\"" + function.name + "()\" returns", function.return_type);
		}
		for (size_t i = 0; function.is_pub && i < function.params.size(); i++) {
			check(function.params[i].name_token, "The parameter \"" + function.params[i].name + "\" of the pub \"" + function.name + "()\" has type", function.params[i].type);
		}
	}
	for (const SignalDecl &signal : cls.signals) {
		for (const ParamDecl &param : signal.params) {
			check(param.name_token, "The parameter \"" + param.name + "\" of the signal \"" + signal.name + "\" has type", param.type);
		}
	}
}

/* Signals (spec §4.7) */

// The class's signals, whose arguments are typed (spec §4.7).
void Checker::declare_signals() {
	for (size_t i = 0; i < cls.signals.size(); i++) {
		SignalDecl &signal = cls.signals[i];
		if (name_taken(signal.name)) {
			error(signal.name_token, "\"" + signal.name + "\" is already declared.");
			continue;
		}
		signal_index[signal.name] = int(cls.all_signals.size());
		cls.all_signals.push_back(&signal);
		refer(signal.name_token, script_id(options.path, signal.name), SymbolKind::Signal);
		type_signal_params(signal);
	}
}

void Checker::type_signal_params(SignalDecl &r_signal) {
	for (ParamDecl &param : r_signal.params) {
		const int index = int(&param - r_signal.params.data());
		if (!param.declared_type && (param.slot = untyped_slot({ Inflows::Kind::Signal, param.name, r_signal.name, index }, param.name_token)) >= 0) {
			param.type = tried(param.slot);
			continue;
		}
		if (!param.declared_type) {
			error(param.name_token, "The argument \"" + param.name + "\" of a signal needs a type.");
			param.type = Type::of(TypeKind::Error);
			continue;
		}
		if (param.default_value) {
			error(param.default_value->range, "The arguments of a signal have no default values.");
		}
		param.type = resolve(*param.declared_type, false);
	}
}

} // namespace petrichor::compiler::checking

namespace petrichor::compiler {

std::vector<std::pair<std::string, bool>> export_annotations() {
	std::vector<std::pair<std::string, bool>> names = { { "export_custom", true } };
	for (const checking::HintAnnotation &annotation : checking::HINT_ANNOTATIONS) {
		names.emplace_back(annotation.name, annotation.most > 0);
	}
	return names;
}

} //namespace petrichor::compiler
