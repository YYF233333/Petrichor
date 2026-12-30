#include "adapter/signal.h"

#include "adapter/engine.h"
#include "adapter/pet_script.h"
#include "adapter/runtime.h"
#include "exec/function.h"
#include "library/handed.h"
#include "library/hold.h"
#include "library/item.h"

#include <godot_cpp/core/object.hpp>
#include <godot_cpp/variant/callable_custom.hpp>

#include <algorithm>
#include <tuple>

using namespace godot;

namespace petrichor {

using exec::Slot;
using exec::TypeRecord;

struct ScriptConnection {
	uint64_t source;
	StringName name;
	const TypeRecord &signature;
	Slot function = 0;
	uint64_t ticket = 0;
	uint32_t flags;
	size_t count;
	bool async = false;
	std::shared_ptr<ScriptConnection> next_conn;
	ScriptConnection *prev_conn = nullptr;
	bool linked = false;

	ScriptConnection(uint64_t p_source, const StringName &p_name, library::Owned &p_target, uint32_t p_flags, bool p_async) :
			source(p_source), name(p_name), signature(p_target.type), flags(p_flags), count(bool(p_flags & Object::CONNECT_REFERENCE_COUNTED)), async(p_async) {
		p_target.into(&function);
	}
	ScriptConnection(uint64_t p_source, const StringName &p_name, uint64_t p_ticket, const TypeRecord &p_payload) :
			source(p_source), name(p_name), signature(p_payload), ticket(p_ticket), flags(0), count(0) {}
	~ScriptConnection() {
		if (!ticket) {
			exec::drop_function(signature, &function);
		}
	}
	bool remove() {
		if (count > 1) {
			--count;
			return false;
		}
		return true;
	}
};

void ConnectionList::push_back(std::shared_ptr<ScriptConnection> p_conn) {
	p_conn->next_conn.reset();
	p_conn->prev_conn = tail;
	p_conn->linked = true;
	ScriptConnection *raw = p_conn.get();
	if (tail) {
		tail->next_conn = std::move(p_conn);
	} else {
		head = std::move(p_conn);
	}
	tail = raw;
}

std::shared_ptr<ScriptConnection> ConnectionList::unlink(ScriptConnection *p_conn) {
	if (!p_conn || !p_conn->linked) {
		return nullptr;
	}
	std::shared_ptr<ScriptConnection> held;
	if (p_conn->prev_conn) {
		held = std::move(p_conn->prev_conn->next_conn);
		p_conn->prev_conn->next_conn = std::move(p_conn->next_conn);
		if (p_conn->prev_conn->next_conn) {
			p_conn->prev_conn->next_conn->prev_conn = p_conn->prev_conn;
		} else {
			tail = p_conn->prev_conn;
		}
	} else {
		held = std::move(head);
		head = std::move(p_conn->next_conn);
		if (head) {
			head->prev_conn = nullptr;
		} else {
			tail = nullptr;
		}
	}
	p_conn->prev_conn = nullptr;
	p_conn->linked = false;
	return held;
}

std::vector<std::shared_ptr<ScriptConnection>> ConnectionList::take_all() {
	std::vector<std::shared_ptr<ScriptConnection>> out;
	while (head) {
		auto cur = std::move(head);
		head = std::move(cur->next_conn);
		cur->prev_conn = nullptr;
		cur->linked = false;
		out.push_back(std::move(cur));
	}
	tail = nullptr;
	return out;
}

void ConnectionList::clear() {
	while (head) {
		auto next = std::move(head->next_conn);
		head->prev_conn = nullptr;
		head->linked = false;
		head = std::move(next);
	}
	tail = nullptr;
}

std::shared_ptr<ScriptConnection> connect_wait(PetInstance &p_source, const StringName &p_name, uint64_t p_ticket, const TypeRecord &p_payload) {
	auto conn = std::make_shared<ScriptConnection>(p_source.binding, p_name, p_ticket, p_payload);
	const std::lock_guard<std::mutex> lock(p_source.signal_mutex);
	p_source.connections.push_back(conn);
	return conn;
}

void disconnect_wait(uint64_t p_binding, const std::weak_ptr<ScriptConnection> &p_conn) {
	const auto target = p_conn.lock();
	if (!target) {
		return;
	}
	std::shared_ptr<ScriptConnection> held;
	if (const auto source = PetInstance::bound(p_binding)) {
		const std::lock_guard<std::mutex> lock(source->signal_mutex);
		held = source->connections.unlink(target.get());
	}
}

void disconnect_one_incoming(const std::weak_ptr<ScriptConnection> &p_incoming) {
	const auto target = p_incoming.lock();
	if (const auto source = target ? PetInstance::bound(target->source) : nullptr) {
		std::shared_ptr<ScriptConnection> held;
		const std::lock_guard<std::mutex> lock(source->signal_mutex);
		held = source->connections.unlink(target.get());
	}
}

void each_connection(const ConnectionList &p_list, const std::function<void(const ScriptConnection &)> &p_visit) {
	for (const ScriptConnection *c = p_list.head.get(); c; c = c->next_conn.get()) {
		p_visit(*c);
	}
}

std::vector<std::shared_ptr<ScriptConnection>> partition_connections(ConnectionList &p_list, const std::function<bool(const ScriptConnection &)> &p_remove) {
	std::vector<std::shared_ptr<ScriptConnection>> cut;
	for (ScriptConnection *c = p_list.head.get(); c;) {
		ScriptConnection *next = c->next_conn.get();
		if (p_remove(*c)) {
			cut.push_back(p_list.unlink(c));
		}
		c = next;
	}
	return cut;
}

std::optional<library::Lent> connected_function(const ScriptConnection &p_connection) {
	return p_connection.ticket ? std::nullopt : std::optional(library::Lent(p_connection.signature, &p_connection.function));
}

std::vector<const TypeRecord *> signal_parameters(const TypeRecord &p_type) {
	if (p_type.kind != exec::ValueKind::TUPLE || !p_type.name.empty()) {
		return { &p_type };
	}
	std::vector<const TypeRecord *> out;
	for (const auto &part : p_type.cases.front().parts) {
		out.push_back(part.type);
	}
	return out;
}

namespace {

bool live(Slot p_function) {
	const auto *receiver = exec::receiver_of(p_function);
	return !receiver || PetInstance::live(*receiver);
}

class Delivery final : public CallableCustom {
	const TypeRecord &signature;
	Slot function;
	bool returns;
	bool async;
	const TypeRecord *payload = nullptr;
	uint64_t source = 0;
	std::vector<Slot> values;

	// The engine finds a connection by comparing the callables, and knows nothing of our `bind`.
	static Slot target(const CallableCustom *p_callable) { return exec::connection_target(static_cast<const Delivery *>(p_callable)->function); }
	static bool equal(const CallableCustom *p_a, const CallableCustom *p_b) {
		return exec::same_function(target(p_a), target(p_b));
	}
	static bool less(const CallableCustom *p_a, const CallableCustom *p_b) {
		const exec::Function &a = exec::function_of(target(p_a)), &b = exec::function_of(target(p_b));
		if (a.site->kind == exec::FunctionSite::CLOSURE && b.site->kind == exec::FunctionSite::CLOSURE) {
			return target(p_a) < target(p_b);
		}
		const auto x = exec::entered(a), y = exec::entered(b);
		return std::tie(a.site->kind, x, a.bound) < std::tie(b.site->kind, y, b.bound);
	}

public:
	Delivery(const TypeRecord &p_signature, Slot p_function, bool p_returns, bool p_async = false) :
			signature(p_signature), function(p_function), returns(p_returns), async(p_async) {}
	~Delivery() override {
		if (source) {
			library::release_object(source);
		}
		if (payload) {
			library::Owned::release(*payload, values.data());
		}
		exec::drop_function(signature, &function);
	}

	library::Lent lend() const { return { signature, &function }; }
	bool grants() const { return returns; }

	static void defer(const ScriptConnection &p_target, Runtime::Emission p_emission) {
		const auto &[payload, source] = p_emission;
		Slot held;
		exec::hold_function(p_target.signature, &p_target.function, &held);
		auto *queued = memnew(Delivery(p_target.signature, held, false, p_target.async));
		const Callable call(queued);
		queued->values.resize(payload.type.width);
		if (!library::copy_value(payload.type, payload.at, queued->values.data())) {
			Runtime::get().report("HoldRefused", "a deferred signal");
			return;
		}
		queued->payload = &payload.type;
		if (source && !library::hold_object(source)) {
			Runtime::get().report("HoldRefused", "a deferred signal");
			return;
		}
		queued->source = source;
		call.call_deferred();
	}

	uint32_t hash() const override {
		const uint64_t h = exec::hash_function(exec::connection_target(function));
		return uint32_t(h ^ (h >> 32));
	}
	String get_as_text() const override { return returns ? "<Petrichor function>" : "<Petrichor signal target>"; }
	CompareEqualFunc get_compare_equal_func() const override { return &Delivery::equal; }
	CompareLessFunc get_compare_less_func() const override { return &Delivery::less; }
	ObjectID get_object() const override {
		const auto *receiver = exec::receiver_of(function);
		return receiver ? ObjectID(receiver->object_id) : ObjectID();
	}
	bool is_valid() const override { return live(function); }
	int get_argument_count(bool &r_is_valid) const override {
		r_is_valid = is_valid();
		return payload ? 0 : int(Runtime::taken(signature).most);
	}
	void call(const Variant **p_args, int p_count, Variant &r_return, GDExtensionCallError &r_error) const override {
		// Reentry may remove the last copy of this callable.
		Slot active;
		exec::hold_function(signature, &function, &active);
		const library::Owned keep(signature, &active);
		r_error = { GDEXTENSION_CALL_OK, 0, 0 };
		Variant result;
		if (payload) {
			Runtime::get().deliver(active, keep.type, Runtime::Emission{ { *payload, values.data() }, source }, async);
		} else {
			Runtime::get().deliver(active, keep.type, Runtime::Callback{ p_args, p_count, returns ? &result : nullptr, r_error }, async);
		}
		r_return = result;
	}
};

template <bool Returns>
uint32_t to_callable(exec::Thread &, void *p_context, const Slot *p_args, Slot *r_payload) {
	const TypeRecord &signature = *static_cast<const TypeRecord *>(p_context);
	library::give(r_payload, Callable(memnew(Delivery(signature, *p_args, Returns))));
	return 0;
}

template <bool Script>
uint32_t read_signal(exec::Thread &, void *p_context, const Slot *p_args, Slot *r_payload) {
	library::give(r_payload, library::TypedSignal{ p_args[0], Script ? p_args[1] : 0, *static_cast<const StringName *>(p_context) });
	return 0;
}

uint32_t failed(Slot *r_payload, const char *p_kind) {
	r_payload[0] = Runtime::fault(p_kind);
	return 1;
}

uint32_t to_raw(exec::Thread &, void *, const Slot *p_args, Slot *r_payload) {
	const auto &signal = library::lent<library::TypedSignal>(p_args);
	if (!library::signal_visible(signal)) {
		return failed(r_payload, "BindingTerminated");
	}
	Object *source = ObjectDB::get_instance(signal.object);
	if (!source) {
		return failed(r_payload, "SignalSourceGone");
	}
	library::give(r_payload, Signal(source, signal.name));
	return 0;
}

uint32_t same_raw(exec::Thread &, void *, const Slot *p_args, Slot *r_payload) {
	const auto &signal = library::lent<library::TypedSignal>(p_args);
	const auto &raw = library::lent<Signal>(p_args + exec::width::SIGNAL);
	r_payload[0] = uint64_t(raw.get_object_id()) == signal.object && raw.get_name() == signal.name && library::signal_visible(signal);
	return 0;
}

uint32_t source_object(exec::Thread &, void *p_context, const Slot *p_args, Slot *r_payload) {
	const auto &signal = library::lent<library::TypedSignal>(p_args);
	const bool alive = ObjectDB::get_instance(signal.object) != nullptr;
	if (alive && !library::hold_object(signal.object)) {
		return failed(r_payload, "HoldRefused");
	}
	library::give(r_payload, library::ObjectRef{ signal.object, 0 });
	library::OptionOut{ *static_cast<const TypeRecord *>(p_context), r_payload }.set(alive);
	return 0;
}

uint32_t source_id(exec::Thread &, void *, const Slot *p_args, Slot *r_payload) {
	r_payload[0] = library::lent<library::TypedSignal>(p_args).object;
	return 0;
}

uint32_t signal_name(exec::Thread &, void *, const Slot *p_args, Slot *r_payload) {
	library::give(r_payload, StringName(library::lent<library::TypedSignal>(p_args).name));
	return 0;
}

uint32_t signal_empty(exec::Thread &, void *, const Slot *p_args, Slot *r_payload) {
	const auto &signal = library::lent<library::TypedSignal>(p_args);
	r_payload[0] = !signal.object && signal.name.is_empty();
	return 0;
}

enum class Operation {
	CONNECT,
	DISCONNECT,
	CONNECTED
};

template <Operation Op>
uint32_t internal(PetInstance &p_source, const StringName &p_name, library::Owned &p_target, uint32_t p_flags, const std::shared_ptr<PetInstance> &p_listener, Slot *r_payload, bool p_async) {
	std::shared_ptr<ScriptConnection> held;
	std::unique_lock<std::mutex> lock(p_source.signal_mutex);
	auto &list = p_source.connections;
	const Slot target = exec::connection_target(*p_target.lend().at);
	ScriptConnection *found = nullptr;
	for (ScriptConnection *c = list.head.get(); c; c = c->next_conn.get()) {
		if (!c->ticket && c->name == p_name && exec::same_function(exec::connection_target(c->function), target)) {
			found = c;
			break;
		}
	}
	if constexpr (Op == Operation::CONNECT) {
		if (!found) {
			held = std::make_shared<ScriptConnection>(p_source.binding, p_name, p_target, p_flags, p_async);
			list.push_back(held);
			lock.unlock();
			if (p_listener) {
				const std::lock_guard<std::mutex> guard(p_listener->signal_mutex);
				auto &incoming = p_listener->incoming;
				incoming.erase(std::remove_if(incoming.begin(), incoming.end(), [](const auto &c) { return c.expired(); }), incoming.end());
				incoming.emplace_back(held);
			}
		} else if (p_flags & Object::CONNECT_REFERENCE_COUNTED) {
			++found->count;
		} else {
			return failed(r_payload, "ConnectFailed");
		}
	} else {
		const bool connected = found && live(found->function);
		if constexpr (Op == Operation::CONNECTED) {
			r_payload[0] = connected;
		} else if (!connected) {
			return failed(r_payload, "ConnectFailed");
		} else if (found->remove()) {
			held = list.unlink(found);
		}
	}
	return 0;
}

struct ConnectionSite {
	const TypeRecord &signature;
	size_t count;
	bool async;
};

bool matches_delivery(const TypeRecord &p_signature, const std::vector<const TypeRecord *> &p_params, bool p_async) {
	const auto &args = p_signature.args;
	if (std::find(args.begin(), args.end(), nullptr) != args.end() || (p_async && args.back()->text != "Task[()]")) {
		return false;
	}
	const size_t n = p_params.size();
	const Taken inputs = Runtime::taken(p_signature);
	const bool takes_n = inputs.least <= n && (inputs.rest || n <= inputs.most);
	const bool takes_n1 = inputs.least <= n + 1 && (inputs.rest || n + 1 <= inputs.most);
	if (!takes_n && !takes_n1) {
		return false;
	}
	for (size_t i = 0; i < n; ++i) {
		if (&inputs.type(i) != p_params[i]) {
			return false;
		}
	}
	return takes_n || inputs.type(n).text == "Object";
}

template <Operation Op>
uint32_t connection(exec::Thread &, void *p_context, const Slot *p_args, Slot *r_payload) {
	const auto &[signature, count, async] = *static_cast<const ConnectionSite *>(p_context);
	const auto &signal = library::lent<library::TypedSignal>(p_args);
	const Slot *given = p_args + exec::width::SIGNAL;
	Slot function = *given;
	if constexpr (Op != Operation::CONNECT) {
		exec::hold_function(signature, given, &function);
	}
	library::Owned hold(signature, &function);
	const auto instance = signal.binding ? PetInstance::bound(signal.binding) : nullptr;
	Object *source = instance ? instance->owner : ObjectDB::get_instance(signal.object);
	if (signal.binding ? !instance : !source) {
		if constexpr (Op == Operation::CONNECTED) {
			r_payload[0] = false;
			return 0;
		}
		return failed(r_payload, signal.binding ? "BindingTerminated" : "SignalSourceGone");
	}
	const bool is_internal = instance && !instance->script->signals.has(signal.name);
	uint32_t flags = 0;
	std::shared_ptr<PetInstance> listener;
	if constexpr (Op == Operation::CONNECT) {
		if (given[1] > UINT32_MAX) {
			return failed(r_payload, "NarrowInt");
		}
		flags = uint32_t(given[1]);
		if (const auto *receiver = exec::receiver_of(function)) {
			if (is_internal && receiver->binding && receiver->binding != instance->binding) {
				listener = PetInstance::bound(receiver->binding);
				if (!listener) {
					return failed(r_payload, "BindingTerminated");
				}
			} else if (!PetInstance::live(*receiver)) {
				return failed(r_payload, receiver->binding ? "BindingTerminated" : "ObjectFreed");
			}
			if (async && !Runtime::get().can_adopt_here(receiver->binding)) {
				return failed(r_payload, "ForeignThread");
			}
		}
		const bool append = bool(flags & Object::CONNECT_APPEND_SOURCE_OBJECT);
		const size_t delivered = count + append;
		const Taken inputs = Runtime::taken(signature);
		if (delivered < inputs.least || (!inputs.rest && delivered > inputs.most) || (append && inputs.type(count).text != "Object")) {
			return failed(r_payload, "ConnectFailed");
		}
	}
	if (is_internal) {
		return internal<Op>(*instance, signal.name, hold, flags, listener, r_payload, async);
	}
	Slot taken;
	hold.into(&taken);
	const Callable target(memnew(Delivery(signature, taken, false, async)));
	const bool connected = source->is_connected(signal.name, target);
	if constexpr (Op == Operation::CONNECTED) {
		r_payload[0] = connected;
		return 0;
	}
	if constexpr (Op == Operation::CONNECT) {
		// The first connection owns the flags. Only a counted request may
		// connect a second time (6b1d992, core/object/object.cpp:1624-1649).
		if ((!connected || flags & Object::CONNECT_REFERENCE_COUNTED) && source->connect(signal.name, target, flags) == OK) {
			return 0;
		}
	} else if (connected) {
		source->disconnect(signal.name, target);
		return 0;
	}
	return failed(r_payload, "ConnectFailed");
}

uint32_t emit(exec::Thread &p_thread, void *p_context, const Slot *p_args, Slot *r_payload) {
	const auto &signal = library::lent<library::TypedSignal>(p_args);
	const library::Lent payload(*static_cast<const TypeRecord *>(p_context), p_args + exec::width::SIGNAL);
	auto instance = signal.binding ? PetInstance::bound(signal.binding) : nullptr;
	if (signal.binding && !instance) {
		return failed(r_payload, "BindingTerminated");
	}
	if (instance && !instance->script->signals.has(signal.name)) {
		std::vector<std::shared_ptr<ScriptConnection>> snapshot;
		{
			const std::lock_guard<std::mutex> lock(instance->signal_mutex);
			auto &list = instance->connections;
			// Keep every selected target until all one-shot counts have changed (§5.3.5).
			for (ScriptConnection *c = list.head.get(); c;) {
				ScriptConnection *next = c->next_conn.get();
				if (c->name == signal.name) {
					if ((c->flags & Object::CONNECT_ONE_SHOT) && c->remove()) {
						snapshot.push_back(list.unlink(c));
					} else {
						snapshot.push_back(c->prev_conn ? c->prev_conn->next_conn : list.head);
					}
				}
				c = next;
			}
		}
		instance.reset();
		for (const auto &c : snapshot) {
			if (c->ticket) {
				Runtime::get().wake(c->ticket, nullptr, 0, &payload);
				continue;
			}
			const Runtime::Emission message{ payload, c->flags & Object::CONNECT_APPEND_SOURCE_OBJECT ? signal.object : 0 };
			if (c->flags & Object::CONNECT_DEFERRED) {
				Delivery::defer(*c, message);
			} else {
				Runtime::get().deliver(c->function, c->signature, message, c->async);
			}
		}
		return 0;
	}
	instance.reset();
	Array args;
	args.push_back(signal.name);
	const Slot *at = payload.at;
	for (const TypeRecord *t : signal_parameters(payload.type)) {
		Variant value;
		if (!Runtime::to_variant(*t, at, value)) {
			return failed(r_payload, Runtime::gone(*t));
		}
		args.push_back(value);
		at += t->width;
	}
	Object *source = ObjectDB::get_instance(signal.object);
	if (!source) {
		return failed(r_payload, "SignalSourceGone");
	}
	library::Handed handed(args);
	if (!handed.prepare(source, library::Forward::EMIT)) {
		return failed(r_payload, "ObjectFreed");
	}
	if (signal.binding && !PetInstance::live(signal.binding)) {
		return failed(r_payload, "BindingTerminated");
	}
	const Lending lending(p_thread, signal.object);
	source->callv("emit_signal", handed.items(args));
	return 0;
}

} // namespace

bool library::signal_visible(const library::TypedSignal &p_signal) {
	if (!p_signal.binding) {
		return true;
	}
	const auto instance = PetInstance::bound(p_signal.binding);
	return instance && instance->script->signals.has(p_signal.name);
}

std::optional<library::Lent> library::function_in(const Callable &p_callable) {
	const auto *own = dynamic_cast<const Delivery *>(p_callable.get_custom());
	return own ? std::optional<Lent>(own->lend()) : std::nullopt;
}

std::optional<library::Lent> library::granted_in(const Callable &p_callable, const Type &p_type) {
	const auto *own = dynamic_cast<const Delivery *>(p_callable.get_custom());
	if (!own || !own->grants() || !exec::substitutes(Runtime::get().records(), GodotFacts(), own->lend().type, p_type)) {
		return std::nullopt;
	}
	return Lent(p_type, own->lend().at);
}

Callable library::callable_of(Lent p_function) {
	Slot held;
	exec::hold_function(p_function.type, p_function.at, &held);
	return Callable(memnew(Delivery(p_function.type, held, true)));
}

bool bind_callback(const exec::Image &p_image, uint32_t p_request, const exec::Host::Types &p_types, exec::RequestFn &r_fn, std::string &r_error) {
	const auto &r = p_image.program().requests[p_request];
	const std::string name = p_image.str(r.name), line = p_image.request_text(p_request);
	const std::string prefix = "signal.engine.";
	const bool returns = name == "func.to_callable";
	const bool async = name == "signal.connect_async";
	if ((returns || name == "func.to_delivery") && p_types.size() == 1 && p_types[0]->kind == exec::ValueKind::FUNC) {
		const TypeRecord &signature = *p_types[0];
		const std::string &f = signature.text;
		if (std::string why; !library::is_callable(signature, returns) || !library::is_ready(signature, why)) {
			r_error = "calling " + f + " from the host is not supported yet";
			return false;
		}
		if (line == "request " + name + "[" + f + "](" + f + ") take [0] { done(Callable) }") {
			r_fn = { returns ? &to_callable<true> : &to_callable<false>, const_cast<TypeRecord *>(&signature) };
			return true;
		}
	} else if (name.rfind(prefix, 0) == 0 && r.replies.size() == 1 && r.replies[0].payload.size() == 1) {
		const std::string member = name.substr(prefix.size());
		const auto &type = p_image.record(r.replies[0].payload[0]);
		if (type.kind != exec::ValueKind::SIGNAL || !type.args[0]) {
			r_error = "the payload of " + member + " has no layout";
			return false;
		}
		const auto payload = GodotFacts().signal_payload(member, signal_parameters(*type.args[0]));
		if (payload && line == "request " + name + "(Object) borrow [0] { done(Signal[" + *payload + "]) }") {
			const auto signal = std::make_shared<StringName>(split_member(member).second);
			p_image.keep(signal);
			r_fn = { read_signal<false>, signal.get() };
			return true;
		}
	} else if (name.rfind("signal.of.", 0) == 0 && r.params.size() == 1 && !r.replies.empty() && r.replies[0].payload.size() == 1) {
		const auto &receiver = p_image.record(r.params[0]);
		const auto &type = p_image.record(r.replies[0].payload[0]);
		const size_t split = name.rfind(".signal.");
		const auto owner = split == std::string::npos ? nullptr : p_image.find_class(name.substr(10, split - 10));
		if (owner && receiver.kind == exec::ValueKind::BINDING && type.kind == exec::ValueKind::SIGNAL &&
				receiver.text == (owner->type->holds ? "Unowned[" + owner->name + "]" : owner->name) &&
				line == "request " + name + "(" + receiver.text + ") { done(" + type.text + ") }") {
			const auto signal = std::make_shared<StringName>(godot_string(name.substr(split + 8)));
			p_image.keep(signal);
			r_fn = { read_signal<true>, signal.get() };
			return true;
		}
	} else if (!async && p_types.size() == 1) {
		const auto &payload = *p_types[0];
		const std::string &p = payload.text;
		const std::string start = "request " + name + "[" + p + "](Signal[" + p + "]";
		const std::string unary = start + ") borrow [0] { done(";
		if (name == "signal.emit") {
			const std::string args = p == "()" ? "" : ", " + p;
			const std::string borrows = payload.holds ? "0, 1" : "0";
			if (line == start + args + ") borrow [" + borrows + "] yields { done() failed(Fault) fault }") {
				r_fn = { emit, const_cast<TypeRecord *>(&payload) };
				return true;
			}
		} else if (name == "signal.to_raw" && line == unary + "Signal) failed(Fault) fault }") {
			r_fn = { to_raw, nullptr };
			return true;
		} else if (name == "signal.same_raw" && line == start + ", Signal) borrow [0, 1] { done(bool) }") {
			r_fn = { same_raw, nullptr };
			return true;
		} else if (name == "signal.get_name" && line == unary + "StringName) }") {
			r_fn = { signal_name, nullptr };
			return true;
		} else if (name == "signal.is_null" && line == unary + "bool) }") {
			r_fn = { signal_empty, nullptr };
			return true;
		} else if (name == "signal.get_object_id" && line == unary + "int) }") {
			r_fn = { source_id, nullptr };
			return true;
		} else if (name == "signal.get_object" && line == unary + "Object?) failed(Fault) fault }") {
			r_fn = { source_object, const_cast<TypeRecord *>(&p_image.record(r.replies[0].payload[0])) };
			return true;
		}
	} else if (p_types.size() == 2 && p_types[1]->kind == exec::ValueKind::FUNC) {
		const auto &signature = *p_types[1];
		const std::string &p = p_types[0]->text, &f = signature.text;
		const std::string start = "request " + name + "[" + p + ", " + f + "](Signal[" + p + "], " + f;
		const auto bind = [&](auto fn, size_t count = 0) {
			auto site = std::make_shared<ConnectionSite>(ConnectionSite{ signature, count, async });
			p_image.keep(site);
			r_fn = { fn, site.get() };
			return true;
		};
		if ((async || name == "signal.connect") && line == start + ", int) take [1] borrow [0] yields { done() failed(Fault) fault }") {
			const auto params = signal_parameters(*p_types[0]);
			if (!matches_delivery(signature, params, async)) {
				r_error = "the callback does not match the signal and its optional source";
				return false;
			}
			return bind(connection<Operation::CONNECT>, params.size());
		}
		const std::string lookup = start + ") borrow [0, 1] ";
		if (name == "signal.disconnect" && line == lookup + "yields { done() failed(Fault) fault }") {
			return bind(connection<Operation::DISCONNECT>);
		}
		if (name == "signal.connected" && line == lookup + "{ done(bool) }") {
			return bind(connection<Operation::CONNECTED>);
		}
	}
	r_error = "the run time has no " + line;
	return false;
}

} // namespace petrichor
