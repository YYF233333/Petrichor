#include "adapter/engine.h"

#include "adapter/crossing.h"
#include "adapter/pet_script.h"
#include "adapter/runtime.h"
#include "adapter/statics.h"
#include "exec/widths.gen.h"
#include "library/bind.h"
#include "library/handed.h"
#include "library/hold.h"
#include "library/item.h"
#include "library/native.h"
#include "library/value.h"
#include "ops/bindings.h"
#include "ops/ops.h"
#include "ops/prims.gen.h"

#include <godot_cpp/classes/class_db_singleton.hpp>
#include <godot_cpp/core/object.hpp>
#include <godot_cpp/godot.hpp>
#include <godot_cpp/templates/hash_map.hpp>

#include <algorithm>
#include <atomic>
#include <cstring>
#include <deque>
#include <iterator>
#include <list>
#include <memory>
#include <mutex>

using namespace godot;

namespace petrichor {

namespace {

using exec::Slot;
using exec::TypeRecord;

// The API's longest list has 14 (RenderingServer.environment_set_volumetric_fog).
constexpr size_t MAX_ARGS = 32;

std::string utf8(const String &p_text) {
	return p_text.utf8().get_data();
}

int64_t number(const Dictionary &p_info, const char *p_key) {
	return p_info.get(p_key, 0);
}

bool starts_with(const std::string &p_text, const char *p_prefix) {
	return p_text.rfind(p_prefix, 0) == 0;
}

// What the engine says of itself ---------------------------------------------------

bool holds(Variant::Type p_type) {
	for (const exec::width::EngineType &e : exec::width::ENGINE_TYPES) {
		if (e.number == p_type) {
			return e.held;
		}
	}
	return false;
}

// An Object may be RefCounted, as CoreK.Program.classHolds has it.
ops::EngineType object_type(const StringName &p_class) {
	return { utf8(p_class), true, p_class == StringName("Object") || ClassDBSingleton::get_singleton()->is_parent_class(p_class, "RefCounted") };
}

// The API lists a raw pointer as an int with a hint (core/variant/native_ptr.h:82;
// 6b1d992). A program has none, and its ints are no addresses.
bool is_pointer(const Dictionary &p_info) {
	return number(p_info, "type") == Variant::INT && number(p_info, "hint") == PROPERTY_HINT_INT_IS_POINTER;
}

// None where its values do not cross.
std::optional<ops::EngineType> engine_type(const Dictionary &p_info) {
	const Variant::Type type = Variant::Type(number(p_info, "type"));
	const Crossing *c = is_pointer(p_info) ? nullptr : find_crossing(type);
	if (!c) {
		return std::nullopt;
	}
	if (!c->text) {
		const String cls = p_info.get("class_name", String());
		return object_type(cls.is_empty() ? String("Object") : cls);
	}
	const int64_t hint = number(p_info, "hint");
	const std::string items = utf8(p_info.get("hint_string", String()));
	if (type == Variant::ARRAY && hint == PROPERTY_HINT_ARRAY_TYPE && !items.empty()) {
		return ops::EngineType{ "Array[" + items + "]", false, true };
	}
	if (const size_t half = items.find(';'); type == Variant::DICTIONARY && hint == PROPERTY_HINT_DICTIONARY_TYPE && half != std::string::npos) {
		return ops::EngineType{ "Dictionary[" + items.substr(0, half) + ", " + items.substr(half + 1) + "]", false, true };
	}
	return ops::EngineType{ c->text, false, holds(type) };
}

// The API has the empty type for a method without a result, and for a Variant.
bool gives_value(const Dictionary &p_result) {
	return number(p_result, "type") != Variant::NIL || (number(p_result, "usage") & PROPERTY_USAGE_NIL_IS_VARIANT);
}

// The methods that a class has of its own, by name. ClassDB makes a Dictionary
// of each method for one question, so that the lists of the engine's own
// classes are kept. An extension can be loaded anew with other methods.
using Methods = HashMap<StringName, Dictionary>;
std::mutex methods_mutex;
HashMap<StringName, Methods> methods_kept;

Methods methods_of(const StringName &p_class) {
	Methods made;
	for (const Variant &m : ClassDBSingleton::get_singleton()->class_get_method_list(p_class, true)) {
		made[Dictionary(m)["name"]] = m;
	}
	return made;
}

bool is_engines_own(const StringName &p_class) {
	const ClassDBSingleton::APIType from = ClassDBSingleton::get_singleton()->class_get_api_type(p_class);
	return from == ClassDBSingleton::API_CORE || from == ClassDBSingleton::API_EDITOR;
}

// The method as this Godot's ClassDB lists it, of the class or a base of it;
// empty where there is none.
Dictionary method_info(const StringName &p_class, const StringName &p_method, StringName *r_owner = nullptr) {
	ClassDBSingleton *db = ClassDBSingleton::get_singleton();
	std::lock_guard<std::mutex> lock(methods_mutex);
	for (StringName cls = p_class; !cls.is_empty() && db->class_exists(cls); cls = db->get_parent_class(cls)) {
		if (!is_engines_own(cls)) {
			const Methods own = methods_of(cls);
			if (own.has(p_method)) {
				if (r_owner) {
					*r_owner = cls;
				}
				return own[p_method];
			}
			continue;
		}
		if (!methods_kept.has(cls)) {
			methods_kept[cls] = methods_of(cls);
		}
		if (const Dictionary *found = methods_kept[cls].getptr(p_method)) {
			if (r_owner) {
				*r_owner = cls;
			}
			return *found;
		}
	}
	return Dictionary();
}

// The virtual methods of the engine's own classes, in the order of the bytes of their names.
struct Virtual {
	std::string_view name; // "Class.method".
	std::optional<ops::IntRange> width;
};
const Virtual VIRTUALS[] = {
#include "adapter/virtuals.gen.inc"
};

// The method of one of the engine's own classes itself, or null.
const Virtual *find_virtual(const StringName &p_class, const StringName &p_method) {
	const std::string name = utf8(p_class) + "." + utf8(p_method);
	const Virtual *found = std::lower_bound(std::begin(VIRTUALS), std::end(VIRTUALS), std::string_view(name), [](const Virtual &p_virtual, std::string_view p_name) { return p_virtual.name < p_name; });
	return found != std::end(VIRTUALS) && found->name == name ? found : nullptr;
}

GDExtensionMethodBindPtr method_bind(const StringName &p_class, const StringName &p_method, const Dictionary &p_info) {
	return p_info.is_empty() ? nullptr : gdextension_interface::classdb_get_method_bind(p_class._native_ptr(), p_method._native_ptr(), number(p_info, "hash"));
}

} // namespace

std::pair<StringName, StringName> split_member(std::string_view p_class_dot_member) {
	const size_t dot = p_class_dot_member.rfind('.');
	if (dot == std::string_view::npos) {
		return {};
	}
	return { StringName(godot_string(p_class_dot_member.substr(0, dot))), StringName(godot_string(p_class_dot_member.substr(dot + 1))) };
}

bool is_virtual(const StringName &p_class, const StringName &p_method) {
	// A class can bind an ordinary method by the name of a virtual one of its base, so the nearest
	// does not decide.
	for (StringName cls = p_class; !cls.is_empty(); cls = ClassDBSingleton::get_singleton()->get_parent_class(cls)) {
		if (is_engines_own(cls)) {
			if (find_virtual(cls, p_method)) {
				return true;
			}
			continue;
		}
		const Methods own = methods_of(cls);
		if (const Dictionary *found = own.getptr(p_method); found && number(*found, "flags") & GDEXTENSION_METHOD_FLAG_VIRTUAL) {
			return true;
		}
	}
	return false;
}

std::optional<std::pair<int64_t, int64_t>> virtual_result_range(const StringName &p_class, const StringName &p_method) {
	for (StringName cls = p_class; !cls.is_empty(); cls = ClassDBSingleton::get_singleton()->get_parent_class(cls)) {
		if (const Virtual *found = find_virtual(cls, p_method)) {
			if (found->width) {
				return ops::bounds(*found->width);
			}
			break;
		}
	}
	return std::nullopt;
}

std::optional<exec::EngineFacts::Method> GodotFacts::method(std::string_view p_class_dot_method, std::string &r_type) const {
	const auto [cls, name] = split_member(p_class_dot_method);
	StringName declared;
	const Dictionary info = method_info(cls, name, &declared);
	if (info.is_empty()) {
		return std::nullopt;
	}
	const auto crosses = [&](const Dictionary &p_info, std::optional<ops::EngineType> &r_made) {
		r_made = engine_type(p_info);
		if (!r_made) {
			r_type = is_pointer(p_info) ? "pointer" : utf8(Variant::get_type_name(Variant::Type(number(p_info, "type"))));
		}
		return r_made.has_value();
	};
	const int64_t flags = number(info, "flags");
	Method made;
	made.is_static = flags & GDEXTENSION_METHOD_FLAG_STATIC;
	made.variadic = flags & GDEXTENSION_METHOD_FLAG_VARARG;
	if (!made.is_static) {
		made.operands.push_back(object_type(cls));
	}
	const std::string owner = utf8(declared), member = utf8(name);
	uint32_t index = 0;
	std::optional<ops::EngineType> type;
	for (const Variant &arg : Array(info.get("args", Array()))) {
		if (!crosses(arg, type)) {
			return std::nullopt;
		}
		if (const auto width = ops::param_int_range(owner, member, index)) {
			type->range = ops::bounds(*width);
		}
		made.operands.push_back(*type);
		index++;
	}
	if (made.variadic) {
		made.operands.push_back({ "Array", false, true });
	}
	const Dictionary result = info.get("return", Dictionary());
	if (gives_value(result) && !crosses(result, made.result)) {
		return std::nullopt;
	}
	return made;
}

std::optional<std::string> GodotFacts::signal_payload(std::string_view p_class_dot_signal) const {
	return signal_payload(p_class_dot_signal, {});
}

std::optional<std::string> GodotFacts::signal_payload(std::string_view p_class_dot_signal, const std::vector<const exec::TypeRecord *> &p_types) const {
	const auto [cls, signal] = split_member(p_class_dot_signal);
	ClassDBSingleton *db = ClassDBSingleton::get_singleton();
	if (cls.is_empty() || !db->class_exists(cls) || !db->class_has_signal(cls, signal)) {
		return std::nullopt;
	}
	const Array args = Dictionary(db->class_get_signal(cls, signal)).get("args", Array());
	std::string payload;
	for (int64_t i = 0; i < args.size(); ++i) {
		const auto type = engine_type(args[i]);
		if (!type) {
			return std::nullopt;
		}
		if (i) {
			payload += ", ";
		}
		payload += type->text;
		if (type->object && size_t(i) < p_types.size() && library::maybe_object(*p_types[i])) {
			payload += "?";
		}
	}
	return args.size() == 1 ? payload : "(" + payload + ")";
}

bool GodotFacts::derives(std::string_view p_class, std::string_view p_base) const {
	const StringName cls(godot_string(p_class)), base(godot_string(p_base));
	ClassDBSingleton *db = ClassDBSingleton::get_singleton();
	return db->class_exists(cls) && db->class_exists(base) && db->is_parent_class(cls, base);
}

bool GodotFacts::binds(const std::string &p_name) const {
	return p_name == "signal.wait_raw" || p_name == "task.delay" || p_name == "task.of" || p_name == "task.all" || p_name == "task.any" || starts_with(p_name, "signal.engine.") || starts_with(p_name, "signal.of.") || library::has_row(p_name) || is_engine_row(p_name) || is_static_row(p_name) || starts_with(p_name, "rt.fail_with.");
}

bool library::free_refused(uint64_t p_id) {
	if (is_counted(p_id)) {
		return true;
	}
	for (const auto *l = exec::this_thread().lent; l; l = l->outer) {
		if (l->object == p_id) {
			return true;
		}
	}
	return false;
}

namespace {

// Calls ----------------------------------------------------------------------------

struct Call {
	GDExtensionMethodBindPtr bind = nullptr;
	bool on_object = false; // The first operand is the receiver: the method is not static.
	bool any = false; // The last operand is an Array of any more arguments.
	library::Forward forward = library::Forward::NONE;
	bool deferred = false;
	struct Arg {
		const Crossing *crossing;
		const TypeRecord *type;
	};
	std::vector<Arg> args; // After the receiver.
	const Crossing *result = nullptr; // Null: none.
	const TypeRecord *result_type = nullptr;
	bool hold = false; // The object of the result needs a hold.
	bool copies_node = false;
	uint32_t failure = exec::NO_ANSWER;
	// The getter and the two destinations in Result[T, Error] for engine.try.
	GDExtensionMethodBindPtr error = nullptr;
	const exec::Case *ok = nullptr;
	const exec::Case *err = nullptr;

	bool variants() const { return any || forward != library::Forward::NONE; }

	Slot *begin_case(const exec::Case &p_case, Slot *r_slots) const {
		std::fill_n(r_slots, result_type->width, Slot(0));
		result_type->mark(p_case, r_slots);
		return r_slots + p_case.parts.front().offset;
	}
};

uint32_t call_variants(const Call &c, GDExtensionObjectPtr p_self, const Slot *p_args, Slot *r_payload) {
	std::vector<Variant> given(c.args.size() - (c.any ? 1 : 0));
	library::Handed args;
	const Slot *at = p_args;
	for (size_t i = 0; i < given.size(); i++) {
		c.args[i].crossing->give(*c.args[i].type, at, given[i]);
		args.add(given[i]);
		at += c.args[i].type->width;
	}
	if (c.any) {
		args.add(library::lent<Array>(at));
	}
	if (c.forward != library::Forward::NONE && !args.prepare(godot::internal::get_object_instance_binding(p_self), c.forward, c.deferred)) {
		r_payload[0] = Runtime::fault("ObjectFreed");
		return c.failure;
	}
	Variant result;
	GDExtensionCallError error;
	gdextension_interface::object_method_bind_call(c.bind, p_self, reinterpret_cast<const GDExtensionConstVariantPtr *>(args.at.data()), int64_t(args.at.size()), result._native_ptr(), &error);
	if (c.result) {
		std::fill_n(r_payload, c.result_type->width, Slot(0));
		c.result->receive(*c.result_type, result, r_payload);
	}
	return 0;
}

uint32_t call(exec::Thread &p_thread, void *p_context, const Slot *p_args, Slot *r_payload) {
	const Call &c = *static_cast<const Call *>(p_context);
	const GDExtensionObjectPtr self = c.on_object ? gdextension_interface::object_get_instance_from_id(p_args[0]) : nullptr;
	const Slot *at = p_args + (c.on_object ? exec::width::OBJECT : 0);
	// The program checked the receiver just before (rt.object_alive), so that
	// only another thread can have freed it since.
	const bool gone = c.on_object && !self;
	if (gone && c.failure != exec::NO_ANSWER) {
		r_payload[0] = Runtime::fault("ObjectFreed");
		return c.failure;
	}
	const Lending lending(p_thread, c.on_object ? p_args[0] : 0);
	if (c.variants() && !gone) {
		return call_variants(c, self, at, r_payload);
	}
	// The engine assigns its result to a value that is there already.
	Slot out[library::MAX_NATIVE_WIDTH] = {};
	const library::Native *native = c.result ? &library::native(c.result->type) : nullptr;
	if (native && native->empty) {
		native->empty(out, nullptr);
	}
	if (!gone) {
		GDExtensionObjectPtr objects[MAX_ARGS];
		GDExtensionConstTypePtr args[MAX_ARGS];
		library::Handed handed;
		std::list<Callable> rebound;
		for (size_t i = 0; i < c.args.size(); i++) {
			const Crossing &arg = *c.args[i].crossing;
			args[i] = at;
			if (arg.kind == exec::ValueKind::ENGINE && arg.type == Variant::NIL) {
				handed.add(library::lent<Variant>(at));
				args[i] = handed.at.back();
			} else if (arg.kind == exec::ValueKind::ENGINE && arg.type == Variant::CALLABLE) {
				if (Callable target = library::lent<Callable>(at); library::Handed::rebind(target)) {
					args[i] = &rebound.emplace_back(target);
				}
			} else if (arg.way == Crossing::PACKED) {
				args[i] = library::packed_at(arg.type, at);
			} else if (arg.way == Crossing::OBJECT) {
				const TypeRecord &type = *c.args[i].type;
				const bool none = library::is_option(type) && type.case_of(at).parts.empty();
				objects[i] = none ? nullptr : gdextension_interface::object_get_instance_from_id(at[0]);
				args[i] = &objects[i];
			}
			at += c.args[i].type->width;
		}
		gdextension_interface::object_method_bind_ptrcall(c.bind, self, args, out);
	}
	if (!c.result) {
		return 0;
	}
	const bool object_result = c.result->way == Crossing::OBJECT;
	const GDExtensionObjectPtr returned = object_result ? *reinterpret_cast<const GDExtensionObjectPtr *>(out) : nullptr;
	if (c.error) {
		// Same thread, before any conversion, destructor or log can replace the code (§6.2).
		Slot code = 0;
		if (pet_engine_reads_error(object_result, returned != nullptr, stop_pending())) {
			gdextension_interface::object_method_bind_ptrcall(c.error, nullptr, nullptr, &code);
		}
		if (pet_engine_failed(object_result, returned != nullptr, code)) {
			if (!object_result && native->destroy) {
				native->destroy(out);
			}
			*c.begin_case(*c.err, r_payload) = code;
			return 0;
		}
		r_payload = c.begin_case(*c.ok, r_payload);
	}
	if (c.result->way == Crossing::IN_PLACE) {
		std::copy_n(out, c.result->width, r_payload);
		return 0;
	}
	if (c.result->way == Crossing::PACKED) {
		library::share_packed(c.result->type, out, r_payload);
		native->destroy(out);
		return 0;
	}
	if (!returned && c.failure != exec::NO_ANSWER) {
		r_payload[0] = Runtime::fault("NullFromEngine");
		return c.failure;
	}
	const Slot object[2] = { returned ? gdextension_interface::object_get_instance_id(returned) : 0, 0 };
	if (c.hold) {
		library::hold_object(object[0]);
	}
	// A copy can change its script and fail the type check before object.deliver.
	if (c.copies_node && returned) {
		Constructions::begin(object[0]);
	}
	std::copy_n(object, 2, r_payload);
	if (library::is_option(*c.result_type)) {
		library::OptionOut{ *c.result_type, r_payload }.set(returned != nullptr);
	}
	return 0;
}

// Resource.duplicate() and duplicate_deep(). What lacks a value is said as the copy is handed over
// (object.deliver).
uint32_t copy_resource(exec::Thread &p_thread, void *p_context, const Slot *p_args, Slot *r_payload) {
	library::Copying copies;
	const uint32_t reply = call(p_thread, p_context, p_args, r_payload);
	copies.finish(r_payload[0]);
	return reply;
}

// Objects ----------------------------------------------------------------------------

uint32_t make(exec::Thread &, void *p_class, const Slot *, Slot *r_payload) {
	// The Variant holds a RefCounted object as long as this function runs.
	const Variant made = ClassDBSingleton::get_singleton()->instantiate(*static_cast<const StringName *>(p_class));
	const Object *object = made;
	if (!object) {
		r_payload[0] = Runtime::fault("NullFromEngine");
		return 1;
	}
	r_payload[0] = object->get_instance_id();
	r_payload[1] = 0;
	library::hold_object(r_payload[0]);
	return 0;
}

uint32_t singleton(exec::Thread &, void *p_name, const Slot *, Slot *r_payload) {
	const GDExtensionObjectPtr object = gdextension_interface::global_get_singleton(static_cast<const StringName *>(p_name)->_native_ptr());
	if (!object) {
		r_payload[0] = Runtime::fault("NullFromEngine");
		return 1;
	}
	r_payload[0] = gdextension_interface::object_get_instance_id(object);
	r_payload[1] = 0;
	library::hold_object(r_payload[0]);
	return 0;
}

uint32_t free_object(exec::Thread &, void *, const Slot *p_args, Slot *r_payload) {
	const GDExtensionObjectPtr object = p_args[0] ? gdextension_interface::object_get_instance_from_id(p_args[0]) : nullptr;
	if (!object || library::free_refused(p_args[0])) {
		r_payload[0] = Runtime::fault(object ? "FreeRefused" : "ObjectFreed");
		return 1;
	}
	gdextension_interface::object_destroy(object);
	return 0;
}

struct Autoload {
	const StringName name;
	std::atomic<uint64_t> node{ 0 };

	explicit Autoload(const StringName &p_name) :
			name(p_name) {}
};

struct AutoloadRow {
	const Autoload *autoload;
	const TypeRecord *type;
};

uint32_t read_autoload(exec::Thread &, void *p_context, const Slot *, Slot *r_payload) {
	const AutoloadRow &row = *static_cast<const AutoloadRow *>(p_context);
	Object *node = ObjectDB::get_instance(row.autoload->node.load(std::memory_order_acquire));
	if (!node || !library::lend_item(*row.type, Variant(node), r_payload)) {
		r_payload[0] = Runtime::fault("AutoloadMissing");
		return 1;
	}
	return 0;
}

// What rows keep: contexts, by address.
std::mutex kept_mutex;
std::vector<std::shared_ptr<void>> kept;
std::deque<Autoload> autoloads;

template <class T>
T *keep(T p_value) {
	const auto made = std::make_shared<T>(std::move(p_value));
	std::lock_guard<std::mutex> lock(kept_mutex);
	kept.push_back(made);
	return made.get();
}

Autoload &autoload_named(const StringName &p_name) {
	std::lock_guard<std::mutex> lock(kept_mutex);
	const auto found = std::find_if(autoloads.begin(), autoloads.end(), [&](const Autoload &a) { return a.name == p_name; });
	return found == autoloads.end() ? autoloads.emplace_back(p_name) : *found;
}

// Binding ----------------------------------------------------------------------------

bool bind_call(const exec::Image &p_image, const k::Request &r, const ops::SigmaName &p_method, exec::RequestFn &r_fn, std::string &r_error) {
	const auto [cls, method] = split_member(p_method.argument);
	const Dictionary info = method_info(cls, method);
	Call c;
	c.bind = method_bind(cls, method, info);
	const int64_t flags = number(info, "flags");
	c.on_object = !(flags & GDEXTENSION_METHOD_FLAG_STATIC);
	c.any = flags & GDEXTENSION_METHOD_FLAG_VARARG;
	if (c.on_object) {
		c.forward = library::forwarding(method);
		c.deferred = method == StringName("call_deferred") || method == StringName("call_deferred_thread_group");
	}
	if (!c.bind || r.params.size() > MAX_ARGS) {
		r_error = "this run time does not call the method";
		return false;
	}
	for (size_t i = c.on_object ? 1 : 0; i < r.params.size(); i++) {
		const TypeRecord &type = p_image.record(r.params[i]);
		c.args.push_back({ find_crossing(type), &type });
		if (!c.args.back().crossing) {
			r_error = "a value of " + p_image.type_text(r.params[i]) + " does not cross to the engine";
			return false;
		}
	}
	const Dictionary result = info.get("return", Dictionary());
	if (gives_value(result)) {
		c.result_type = &p_image.record(r.replies[0].payload[0]);
		// The variant call receives the program's type, ptrcall the API's.
		c.result = c.variants() ? find_crossing(*c.result_type) : find_crossing(Variant::Type(number(result, "type")));
		if (!c.result) {
			r_error = "the result of " + p_image.str(r.name) + " cannot cross from the engine";
			return false;
		}
	}
	if (p_method.getter) {
		const StringName reads(p_method.getter);
		const Dictionary reader = method_info(cls, reads);
		const int64_t reader_flags = number(reader, "flags");
		if ((reader_flags & GDEXTENSION_METHOD_FLAG_STATIC) && !(reader_flags & GDEXTENSION_METHOD_FLAG_VARARG) &&
				Array(reader.get("args", Array())).is_empty() && number(reader.get("return", Dictionary()), "type") == Variant::INT) {
			c.error = method_bind(cls, reads, reader);
		}
		if (!c.error) {
			r_error = "the error getter does not have its declared signature";
			return false;
		}
		c.ok = c.result_type->find("Ok");
		c.err = c.result_type->find("Err");
		if (!c.ok || !c.err || c.ok->parts.size() != 1 || c.err->parts.size() != 1 ||
				c.ok->parts.front().width != c.result->width || c.err->parts.front().width != exec::width::INT) {
			r_error = "the result does not carry the value and the error code";
			return false;
		}
	} else if (r.replies.size() == 2) {
		c.failure = 1;
	}
	if (c.result && c.result->way == Crossing::OBJECT) {
		// The engine gives a Ref of a RefCounted class, which has a hold, and the
		// bare address of any other object (core/variant/method_ptrcall.h; 6b1d992).
		// One seen as Object may be RefCounted, and the program holds it.
		const bool counted = ClassDBSingleton::get_singleton()->is_parent_class(StringName(result.get("class_name", String())), "RefCounted");
		c.hold = !counted && c.result_type->holds;
	}
	c.copies_node = cls == StringName("Node") && method == StringName("duplicate");
	const bool copies = cls == StringName("Resource") && (method == StringName("duplicate") || method == StringName("duplicate_deep"));
	r_fn = { copies ? &copy_resource : &call, keep(std::move(c)) };
	return true;
}

} // namespace

bool is_engine_row(const std::string &p_name) {
	return p_name == "engine.free" || starts_with(p_name, "engine.new.") || starts_with(p_name, "engine.singleton.") || starts_with(p_name, "autoload.");
}

bool bind_engine(const exec::Image &p_image, uint32_t p_request, exec::RequestFn &r_fn, std::string &r_error) {
	const k::Request &r = p_image.program().requests[p_request];
	const std::string &name = p_image.str(r.name);
	if (const auto method = ops::engine_method_name(name)) {
		return bind_call(p_image, r, *method, r_fn, r_error); // Both forms were checked by check_sigma.
	}
	const std::string line = p_image.request_text(p_request);
	const auto after = [&](const char *p_prefix) { return name.substr(std::strlen(p_prefix)); };
	const auto same = [&](const std::string &p_line) {
		if (line != p_line) {
			r_error = "the run time's line is " + p_line;
		}
		return line == p_line;
	};
	if (starts_with(name, "engine.new.")) {
		const std::string cls = after("engine.new.");
		r_fn = { &make, keep(StringName(godot_string(cls))) };
		return same("request " + name + "() yields { made(" + cls + ") failed(Fault) fault }");
	}
	if (starts_with(name, "engine.singleton.")) {
		const std::string cls = after("engine.singleton.");
		r_fn = { &singleton, keep(StringName(godot_string(cls))) };
		return same("request " + name + "() { ok(" + cls + ") null(Fault) fault }");
	}
	if (starts_with(name, "autoload.")) {
		const k::TyId given = r.replies.empty() || r.replies[0].payload.empty() ? exec::NO_TYPE : r.replies[0].payload[0];
		if (given == exec::NO_TYPE || !same("request " + name + "() { ok(" + p_image.type_text(given) + ") failed(Fault) fault }")) {
			return false;
		}
		r_fn = { &read_autoload, keep(AutoloadRow{ &autoload_named(StringName(godot_string(after("autoload.")))), &p_image.record(given) }) };
		return true;
	}
	r_fn = { &free_object, nullptr };
	return same("request engine.free(Object) borrow [0] yields { done() failed(Fault) fault }");
}

void set_autoload(const StringName &p_name, const Variant &p_node) {
	const Object *node = p_node.get_type() == Variant::OBJECT ? static_cast<const Object *>(p_node) : nullptr;
	autoload_named(p_name).node.store(node ? node->get_instance_id() : 0, std::memory_order_release);
}

void clear_engine() {
	std::scoped_lock lock(kept_mutex, methods_mutex);
	kept.clear();
	autoloads.clear();
	methods_kept.clear();
}

} // namespace petrichor
