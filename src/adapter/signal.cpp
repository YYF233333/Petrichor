#include "adapter/signal.h"

#include "adapter/crossing.h"
#include "adapter/engine.h"
#include "adapter/pet_script.h"
#include "adapter/runtime.h"
#include "exec/function.h"
#include "library/value.h"

#include <godot_cpp/core/object.hpp>
#include <godot_cpp/variant/callable_custom.hpp>

#include <tuple>

using namespace godot;

namespace petrichor {

namespace {

using exec::Slot;
using exec::TypeRecord;

// One reference to the function for as long as the host keeps the connection
// or a copy of it (§6.3.3). Two references to a method agree on its identity.
class Delivery final : public CallableCustom {
	const TypeRecord &signature;
	Slot function;

	static Slot value(const CallableCustom *p_callable) { return static_cast<const Delivery *>(p_callable)->function; }
	static bool equal(const CallableCustom *p_a, const CallableCustom *p_b) {
		return exec::same_function(value(p_a), value(p_b));
	}
	static bool less(const CallableCustom *p_a, const CallableCustom *p_b) {
		const exec::Function &a = exec::function_of(value(p_a)), &b = exec::function_of(value(p_b));
		if (a.site->kind == exec::FunctionSite::CLOSURE && b.site->kind == exec::FunctionSite::CLOSURE) {
			return value(p_a) < value(p_b);
		}
		return std::tie(a.site->kind, a.target.image, a.target.entry, a.bound) < std::tie(b.site->kind, b.target.image, b.target.entry, b.bound);
	}

public:
	Delivery(const TypeRecord &p_signature, Slot p_function) :
			signature(p_signature), function(p_function) {}
	~Delivery() override { exec::drop_function(signature, &function); }

	uint32_t hash() const override {
		const uint64_t h = exec::hash_function(function);
		return uint32_t(h ^ (h >> 32));
	}
	String get_as_text() const override { return "<Petrichor signal target>"; }
	CompareEqualFunc get_compare_equal_func() const override { return &Delivery::equal; }
	CompareLessFunc get_compare_less_func() const override { return &Delivery::less; }
	ObjectID get_object() const override {
		const auto *receiver = exec::receiver_of(function);
		return receiver ? ObjectID(receiver->object_id) : ObjectID();
	}
	bool is_valid() const override {
		const auto *receiver = exec::receiver_of(function);
		return !receiver || PetInstance::bound(receiver->binding);
	}
	int get_argument_count(bool &r_is_valid) const override {
		r_is_valid = is_valid();
		return int(signature.args.size() - 1);
	}
	void call(const Variant **p_args, int p_count, Variant &r_return, GDExtensionCallError &r_error) const override {
		r_error = { GDEXTENSION_CALL_OK, 0, 0 };
		r_return = Variant();
		Runtime::get().deliver(function, signature, p_args, p_count);
	}
};

uint32_t read_signal(exec::Thread &, void *p_context, const Slot *p_args, Slot *r_payload) {
	library::give(r_payload, library::NativeSignal{ p_args[0], *static_cast<const StringName *>(p_context) });
	return 0;
}

enum class Operation {
	CONNECT,
	DISCONNECT,
	CONNECTED
};

template <Operation Op>
uint32_t connection(exec::Thread &, void *p_context, const Slot *p_args, Slot *r_payload) {
	const TypeRecord &signature = *static_cast<const TypeRecord *>(p_context);
	const auto &signal = library::lent<library::NativeSignal>(p_args);
	const Slot *given = p_args + sizeof(signal) / sizeof(Slot);
	Slot function = *given;
	if constexpr (Op != Operation::CONNECT) {
		exec::hold_function(signature, given, &function);
	}
	const Callable target(memnew(Delivery(signature, function)));
	Object *source = ObjectDB::get_instance(signal.object);
	const bool connected = source && source->is_connected(signal.name, target);
	if constexpr (Op == Operation::CONNECTED) {
		r_payload[0] = connected;
		return 0;
	}
	if (!source) {
		r_payload[0] = Runtime::fault("SignalSourceGone");
		return 1;
	}
	if constexpr (Op == Operation::CONNECT) {
		// The first connection owns the flags. Only a counted request may
		// connect a second time (6b1d992, core/object/object.cpp:1624-1649).
		const Slot flags = given[1];
		if (flags > UINT32_MAX) {
			r_payload[0] = Runtime::fault("NarrowInt");
			return 1;
		}
		if (!target.is_valid()) {
			r_payload[0] = Runtime::fault("BindingTerminated");
			return 1;
		}
		if ((!connected || flags & Object::CONNECT_REFERENCE_COUNTED) && !(flags & Object::CONNECT_APPEND_SOURCE_OBJECT) && source->connect(signal.name, target, uint32_t(flags)) == OK) {
			return 0;
		}
	} else if (connected) {
		source->disconnect(signal.name, target);
		return 0;
	}
	r_payload[0] = Runtime::fault("ConnectFailed");
	return 1;
}

} // namespace

bool bind_signal(const exec::Image &p_image, uint32_t p_request, const exec::Host::Types &p_types, exec::RequestFn &r_fn, std::string &r_error) {
	const auto &r = p_image.program().requests[p_request];
	const std::string name = p_image.str(r.name), line = p_image.request_text(p_request);
	const std::string prefix = "signal.engine.";
	if (name.rfind(prefix, 0) == 0) {
		const std::string member = name.substr(prefix.size());
		const auto payload = GodotFacts().signal_payload(member);
		if (payload && line == "request " + name + "(Object) borrow [0] { done(Signal[" + *payload + "]) }") {
			const auto signal = std::make_shared<StringName>(split_member(member).second);
			p_image.keep(signal);
			r_fn = { read_signal, signal.get() };
			return true;
		}
	} else if (p_types.size() == 2 && r.params.size() >= 2) {
		const std::string &p = p_types[0]->text, &result = p_types[1]->text;
		const std::string args = p == "()" ? "" : p;
		const std::string start = "request " + name + "[" + p + ", " + result + "](Signal[" + p + "], func(" + args + ") -> " + result;
		if (!args.empty() && !find_crossing(*p_types[0])) {
			r_error = "delivery of a signal carrying " + p + " is not implemented yet";
			return false;
		}
		auto *signature = const_cast<TypeRecord *>(&p_image.record(r.params[1]));
		if (name == "signal.connect" && line == start + ", int) take [1] borrow [0] yields { done() failed(Fault) fault }") {
			r_fn = { connection<Operation::CONNECT>, signature };
			return true;
		}
		if (name == "signal.disconnect" && line == start + ") borrow [0, 1] yields { done() failed(Fault) fault }") {
			r_fn = { connection<Operation::DISCONNECT>, signature };
			return true;
		}
		if (name == "signal.connected" && line == start + ") borrow [0, 1] { done(bool) }") {
			r_fn = { connection<Operation::CONNECTED>, signature };
			return true;
		}
	}
	r_error = "the run time has no " + line;
	return false;
}

} // namespace petrichor
