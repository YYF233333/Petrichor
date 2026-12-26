#include "exec/sigma.h"

#include "exec/print.h"
#include "ops/ops.h"
#include "ops/prims.gen.h"

namespace petrichor::exec {

namespace {

using ops::SigmaRow;

bool starts_with(std::string_view p_text, std::string_view p_prefix) {
	return p_text.substr(0, p_prefix.size()) == p_prefix;
}

struct Checker {
	const Image &image;
	const EngineFacts &engine;
	std::string &error;

	const k::Program &p = image.program();

	bool fail(const std::string &p_line, const std::string &p_why) {
		error = "Σ: " + p_line + ": " + p_why;
		return false;
	}

	const k::TypeDecl::Cls *class_named(std::string_view p_name) const {
		for (const k::TypeDecl &d : p.type_decls) {
			const k::TypeDecl::Cls *c = d.if_is<k::TypeDecl::Cls>();
			if (c && image.str(c->name) == p_name) {
				return c;
			}
		}
		return nullptr;
	}

	// Whether references of the type of the name carry a binding: a script's class or an interface.
	bool is_bound(std::string_view p_name) const {
		if (const k::TypeDecl::Cls *c = class_named(p_name)) {
			return c->bound;
		}
		for (const k::TypeDecl &d : p.type_decls) {
			const k::TypeDecl::Iface *i = d.if_is<k::TypeDecl::Iface>();
			if (i && image.str(i->name) == p_name) {
				return true;
			}
		}
		return false;
	}

	std::string types_text(const std::vector<k::TyId> &p_types) const {
		if (p_types.size() == 1) {
			return image.type_text(p_types[0]);
		}
		std::string text = "(";
		for (size_t i = 0; i < p_types.size(); i++) {
			text += (i ? ", " : "") + image.type_text(p_types[i]);
		}
		return text + ")";
	}

	// The texts of the row's type variables, in the order of
	// SigmaRow::variables, for the program's row with static argument
	// `p_argument` whose own types are `p_types` (a storage's locators and
	// content, a request's arguments). False where the run time has no row
	// of that argument.
	bool variables(const SigmaRow &p_row, std::string_view p_argument, const std::vector<k::TyId> &p_types, std::vector<std::string> &r_texts) const {
		const std::string_view argument = p_row.argument, base = p_row.base;
		// The static arguments that name no type.
		if (argument == "K" && !ops::find_fault(p_argument)) {
			return false;
		}
		if (base == "member") {
			// member[C.s] of member s of the script class C that its locator
			// has, of the type the program gives it.
			const std::string cls = p_types.size() == 2 ? image.type_text(p_types[0]) : "";
			const k::TypeDecl::Cls *c = class_named(cls);
			if (!c || !c->bound || p_argument.size() <= cls.size() + 1 || !starts_with(p_argument, cls + ".") || p_argument.find('.', cls.size() + 1) != std::string_view::npos) {
				return false;
			}
			r_texts = { cls, image.type_text(p_types[1]) };
			return true;
		}
		if (argument == "C") {
			// rt.binding_live[C] of a class or interface whose values carry a binding.
			if (!is_bound(p_argument)) {
				return false;
			}
			r_texts = { std::string(p_argument) };
			return true;
		}
		if (base == "task.start") {
			// task.start[E] of the program's entry E on its receiver C, whose
			// task gives E's results R.
			for (const k::Contract &c : p.contracts) {
				if (image.str(c.name) == p_argument && c.inputs.size() >= 2) {
					r_texts = { image.type_text(c.inputs[1]), c.outputs.empty() ? "()" : types_text(c.outputs) };
					return true;
				}
			}
			return false;
		}
		if (base == "task.detach") {
			// The class whose instance keeps the task, or an Unowned of it.
			k::TyId inner = NO_TYPE;
			if (p_types.size() < 2 || image.kind(p_types[1], inner) != ValueKind::BINDING) {
				return false;
			}
			r_texts = { image.type_text(p_types[1]) };
			return true;
		}
		if (base == "task.wait_signal") {
			const std::optional<std::string> payload = engine.signal_payload(p_argument);
			r_texts = { payload.value_or("") };
			return payload.has_value();
		}
		// A row of ops.txt whose static argument or variables this loader
		// does not know: it has no line for it.
		return !*p_row.variables && (argument.empty() || argument == "K");
	}

	// A call of an engine method. Some facts are the compiler's alone
	// (src/compiler/binding_metadata.txt): which object can be missing, among
	// the arguments and as the result, and which int is narrower than 64 bits.
	// The program's word is taken for these. They say what it checks before
	// the call, and the run time passes null either way.
	bool method(const k::Request &p_request, const ops::SigmaName &p_method, const std::string &p_line) {
		const std::string_view p_name = p_method.argument;
		std::string type;
		std::optional<EngineFacts::Method> found = engine.method(p_name, type);
		if (!found) {
			const std::string name(p_name);
			return fail(p_line, type.empty() ? "this engine has no method " + name + " that the run time calls" : name + " takes or gives a " + type + ", which does not cross between the run time and the engine");
		}
		if (p_method.getter && !pet_engine_can_try(true, found->is_static, found->variadic, found->result.has_value())) {
			return fail(p_line, "try_ requires a static method with a fixed signature and a result");
		}
		std::vector<ops::EngineType> &operands = found->operands;
		for (size_t i = 0; i < operands.size() && i < p_request.params.size(); i++) {
			operands[i].null = operands[i].object && image.type_text(p_request.params[i]) == operands[i].text + "?";
		}
		for (const k::Pre &pre : p_request.pres) {
			if (image.str(pre.check) != "fitsInt" || pre.args.size() != 3) {
				continue;
			}
			const auto arg = [&](size_t p_index) {
				const k::PLeaf::Val *value = pre.args[p_index].if_is<k::PLeaf::Val>();
				return value ? &value->a : nullptr;
			};
			const auto number = [&](size_t p_index) -> std::optional<int64_t> {
				const k::PArg::Lit *lit = arg(p_index) ? arg(p_index)->if_is<k::PArg::Lit>() : nullptr;
				return lit && lit->l.kind() == k::Lit::INT ? std::optional<int64_t>(lit->l.as<k::Lit::Int>().v) : std::nullopt;
			};
			const k::PArg::Arg *of = arg(0) ? arg(0)->if_is<k::PArg::Arg>() : nullptr;
			if (of && of->i < operands.size() && operands[of->i].text == "int" && number(1) && number(2)) {
				operands[of->i].range = { *number(1), *number(2) };
			}
		}
		const auto ordinary = p_request.replies.size() > 1 ? ops::EngineReply::NON_NULL : ops::EngineReply::ORDINARY;
		const auto reply = p_method.getter ? ops::EngineReply::TRIED : ordinary;
		std::string expected;
		for (const bool held_alone : { true, false }) {
			expected = ops::engine_sigma_line(p_name, operands, found->result, reply, held_alone);
			if (expected == p_line) {
				return true;
			}
		}
		return fail(p_line, "the run time's line is " + expected);
	}

	// The program's row named `p_name` against the run time's line for it.
	bool row(SigmaRow::Table p_table, const std::string &p_name, const std::string &p_line, const std::vector<k::TyId> &p_types, const k::Request *p_request = nullptr) {
		const std::optional<ops::SigmaName> found = ops::find_sigma_name(p_name);
		if (!found) {
			return engine.binds(p_name) || fail(p_line, "the run time has no " + p_name);
		}
		if (!found->row) {
			return p_request ? method(*p_request, *found, p_line) : fail(p_line, "the run time has no " + p_name);
		}
		std::vector<std::string> texts;
		if (found->row->table != p_table || !variables(*found->row, found->argument, p_types, texts)) {
			return fail(p_line, "the run time has no " + p_name);
		}
		const std::string expected = ops::sigma_line(*found->row, found->argument, texts);
		return expected == p_line || fail(p_line, "the run time's line is " + expected);
	}

	bool run() {
		for (uint32_t i = 0; i < p.storages.size(); i++) {
			if (!p.storages[i].targs.empty()) {
				continue;
			}
			const k::Storage &st = p.storages[i];
			std::vector<k::TyId> types = st.locators;
			types.push_back(st.content);
			if (!row(SigmaRow::Table::STORAGE, image.str(st.name), image.storage_text(i), types)) {
				return false;
			}
		}
		for (uint32_t i = 0; i < p.requests.size(); i++) {
			const k::Request &r = p.requests[i];
			// Library rows with type arguments are checked when bound. Engine
			// methods take none and must match this line before binding.
			if (!r.targs.empty() && !ops::engine_method_name(image.str(r.name))) {
				continue;
			}
			if (!row(SigmaRow::Table::REQUEST, image.str(r.name), image.request_text(i), r.params, &r)) {
				return false;
			}
		}
		// The call key: the run time checks the depth before each call (spec
		// §4.1.3), which Σ makes the program do.
		const ops::Call *direct = ops::find_call("direct");
		const std::string key = print_call_key(image.artifact());
		const std::string expected = direct ? ops::sigma_row(SigmaRow::Table::CALL, uint32_t(direct - ops::CALLS)).line : "";
		bool calls = false;
		for (const k::Entry &e : p.entries) {
			for (const k::Block &b : e.blocks) {
				calls = calls || b.edge.kind() == k::Edge::CALL;
			}
		}
		if (key.empty() ? calls : key != expected) {
			return fail(key.empty() ? "call direct" : key, "the run time's call key is " + expected);
		}
		// What the program takes an engine class to derive from.
		for (const k::TypeDecl &d : p.type_decls) {
			const k::TypeDecl::Cls *c = d.if_is<k::TypeDecl::Cls>();
			if (!c || !c->base || c->bound) {
				continue;
			}
			const std::string &name = image.str(c->name), &base = image.str(*c->base);
			if (name == "Task" || !engine.derives(name, base)) {
				return fail("type " + name + " = class extends " + base, "this engine's " + name + " does not derive from " + base);
			}
		}
		return true;
	}
};

} // namespace

bool check_sigma(const Image &p_image, const EngineFacts &p_engine, std::string &r_error) {
	return Checker{ p_image, p_engine, r_error }.run();
}

} // namespace petrichor::exec
