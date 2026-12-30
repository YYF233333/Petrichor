#include "compiler/front/build.h"

#include "compiler/names/name_facts.h"
#include "compiler/scene/old_classes.h"

#include <algorithm>
#include <cstring>
#include <string_view>
#include <tuple>

namespace petrichor::compiler::front {

namespace {

namespace tag = wire::build;

void put_bytes(wire::Bytes &r_bytes, std::string_view p_text) {
	wire::write_word(r_bytes, uint32_t(p_text.size()));
	r_bytes.insert(r_bytes.end(), p_text.begin(), p_text.end());
}

// Lean takes no input with a text that is not UTF-8, and one file with such a byte must not
// take the whole build away. It becomes U+FFFD, as wire::write has it.
void put_text(wire::Bytes &r_bytes, std::string_view p_text) {
	std::string whole;
	size_t copied = 0;
	for (size_t at = 0; at < p_text.size();) {
		const size_t size = base::utf8_character(p_text.substr(at));
		if (size == 0) {
			whole.append(p_text.substr(copied, at - copied)).append("\xEF\xBF\xBD");
			copied = at + 1;
		}
		at += std::max<size_t>(size, 1);
	}
	put_bytes(r_bytes, copied == 0 ? p_text : std::string_view(whole.append(p_text.substr(copied))));
}

template <typename T, typename Put>
void put_list(wire::Bytes &r_bytes, const std::vector<T> &p_items, Put p_put) {
	wire::write_word(r_bytes, uint32_t(p_items.size()));
	for (const T &item : p_items) {
		p_put(item);
	}
}

// A scene or resource file by the types of lean/Front/Scene/Model.lean. The numbers are those
// of their constructors.
class LayerWriter {
public:
	LayerWriter(wire::Bytes &r_bytes, const World::Layer &p_layer, const snapshot::EngineApiTable &p_engine) :
			bytes_(r_bytes), model_(*p_layer.model), engine_(p_engine) {
		if (p_layer.text) {
			text_ = p_layer.text->text();
			lines_ = base::LineTable(text_);
		}
	}

	void write() {
		put_list(bytes_, model_.ext_resources, [&](const scene::ExtResource &p_external) {
			text(p_external.id);
			text(p_external.path);
			maybe(p_external.uid);
		});
		put_list(bytes_, model_.sub_resources, [&](const scene::SubResource &p_sub) {
			resource(string(p_sub.id), p_sub.type, p_sub.first_property, p_sub.property_count, p_sub.span);
		});
		const bool own = model_.kind == scene::ModelKind::Resource;
		word(own);
		if (own) {
			resource("", model_.type, model_.first_own_property, model_.own_property_count, model_.own_span);
		}
		put_list(bytes_, model_.nodes, [&](const scene::Node &p_node) { node(p_node); });
		put_list(bytes_, model_.connections, [&](const scene::Connection &p_connection) { connection(p_connection); });
		word(!model_.diagnostics.empty());
		if (!model_.diagnostics.empty()) {
			const base::Diagnostic &broken = model_.diagnostics.front();
			word(!text_.empty());
			if (!text_.empty()) {
				place(broken.location.span.begin);
			}
			put_text(bytes_, broken.message);
		}
	}

private:
	void word(uint32_t p_word) { wire::write_word(bytes_, p_word); }
	std::string_view string(uint32_t p_string) const { return p_string == scene::NONE ? std::string_view() : std::string_view(model_.string(p_string)); }
	void text(uint32_t p_string) { put_text(bytes_, string(p_string)); }
	void maybe(uint32_t p_string) {
		word(p_string != scene::NONE);
		if (p_string != scene::NONE) {
			text(p_string);
		}
	}
	// The class that the engine makes for the name today, or the name where it has none.
	void type(uint32_t p_string) {
		const std::string_view today = scene::class_today(string(p_string), engine_);
		put_text(bytes_, today.empty() ? string(p_string) : today);
	}
	void place(uint32_t p_at) {
		const base::SourcePosition position = lines_.position(text_, p_at);
		word(position.line);
		word(position.column);
	}
	void mark(const base::Span &p_span) {
		const bool there = model_.origin == scene::Origin::Text && p_span != base::Span();
		word(there);
		if (there) {
			place(p_span.begin);
		}
	}
	void ids(const std::vector<int32_t> &p_ids) { wire::write(bytes_, p_ids); }

	void properties(uint32_t p_first, uint32_t p_count) {
		word(p_count);
		for (uint32_t i = p_first; i < p_first + p_count; i++) {
			const scene::PropertyValue &property = model_.properties[i];
			text(property.name);
			value(property.value);
			word(property.to_nodes);
			mark(property.span);
		}
	}

	void resource(std::string_view p_id, uint32_t p_type, uint32_t p_first, uint32_t p_count, const base::Span &p_header) {
		put_text(bytes_, p_id);
		type(p_type);
		properties(p_first, p_count);
		mark(p_header);
	}

	void node(const scene::Node &p_node) {
		text(p_node.name);
		maybe(p_node.parent_path);
		ids(p_node.parent_id_path);
		wire::write(bytes_, p_node.unique_id);
		word(p_node.type != scene::NONE);
		if (p_node.type != scene::NONE) {
			type(p_node.type);
		}
		maybe(p_node.instance);
		maybe(p_node.instance_placeholder);
		maybe(p_node.owner_path);
		ids(p_node.owner_id_path);
		wire::write(bytes_, p_node.index);
		switch (p_node.script_setting) {
			case scene::ScriptSetting::Inherited:
				word(uint32_t(tag::Script::Kept));
				break;
			case scene::ScriptSetting::Cleared:
				word(uint32_t(tag::Script::Cleared));
				break;
			case scene::ScriptSetting::Set:
				word(uint32_t(tag::Script::Set));
				value(p_node.script);
				break;
		}
		properties(p_node.first_property, p_node.property_count);
		mark(p_node.name_span);
	}

	void connection(const scene::Connection &p_connection) {
		text(p_connection.signal);
		text(p_connection.from);
		text(p_connection.to);
		text(p_connection.method);
		ids(p_connection.from_id_path);
		ids(p_connection.to_id_path);
		word(p_connection.flags);
		word(uint32_t(std::max(p_connection.unbinds, 0)));
		put_list(bytes_, p_connection.binds, [&](uint32_t p_bind) { value(p_bind); });
		mark(p_connection.signal_span);
		mark(p_connection.method_span);
	}

	// The type of what is in a typed container.
	void element(uint32_t p_type) {
		const scene::Value &type = model_.values[p_type];
		const bool script = type.kind == scene::ValueKind::ExtResource;
		word(uint32_t(type.kind == scene::ValueKind::Type ? tag::Elem::Engine : (script ? tag::Elem::Script : tag::Elem::Other)));
		if (script || type.kind == scene::ValueKind::Type) {
			text(type.text);
		}
	}

	// Both readers bound the nesting at the source, that of text (scene_text.cpp, DEEPEST) and
	// that of what the engine has loaded, where an array can have itself inside.
	void value(uint32_t p_value) {
		using scene::ValueKind;
		const scene::Value &value = model_.values[p_value];
		const auto child = [&](uint32_t p_index) { return model_.children[value.first_child + p_index]; };
		const auto named = [&](tag::Value p_kind) {
			word(uint32_t(p_kind));
			text(value.text);
		};
		switch (value.kind) {
			case ValueKind::Nil:
				word(uint32_t(tag::Value::Null));
				break;
			case ValueKind::Bool:
				word(uint32_t(tag::Value::Bool));
				word(value.integer != 0);
				break;
			case ValueKind::Int:
				word(uint32_t(tag::Value::Int));
				wire::write(bytes_, value.integer);
				break;
			case ValueKind::Float: {
				uint64_t bits;
				std::memcpy(&bits, &value.real, sizeof(bits));
				word(uint32_t(tag::Value::Float));
				wire::write(bytes_, bits);
				break;
			}
			case ValueKind::String:
				named(tag::Value::String);
				break;
			case ValueKind::StringName:
				named(tag::Value::StringName);
				break;
			case ValueKind::NodePath:
				named(tag::Value::NodePath);
				break;
			case ValueKind::Construct:
				named(tag::Value::Construct);
				break;
			case ValueKind::Array:
				word(uint32_t(tag::Value::Array));
				word(value.types == 1);
				if (value.types == 1) {
					element(child(0));
				}
				word(value.child_count - value.types);
				for (uint32_t i = value.types; i < value.child_count; i++) {
					this->value(child(i));
				}
				break;
			case ValueKind::Dictionary:
				word(uint32_t(tag::Value::Dict));
				word(value.types == 2);
				if (value.types == 2) {
					element(child(0));
					element(child(1));
				}
				word((value.child_count - value.types) / 2);
				for (uint32_t i = value.types; i + 1 < value.child_count; i += 2) {
					this->value(child(i));
					this->value(child(i + 1));
				}
				break;
			case ValueKind::ExtResource:
				named(tag::Value::Ext);
				break;
			case ValueKind::SubResource:
				named(tag::Value::Sub);
				break;
			case ValueKind::File:
				named(tag::Value::File);
				break;
			case ValueKind::Object:
				word(uint32_t(tag::Value::Object));
				type(value.text);
				word(value.child_count);
				for (uint32_t i = 0; i < value.child_count; i++) {
					const scene::Value &property = model_.values[child(i)];
					text(property.text);
					this->value(model_.children[property.first_child]);
				}
				break;
			case ValueKind::Property:
			case ValueKind::Type:
			case ValueKind::Unread:
				word(uint32_t(tag::Value::Unread));
				break;
		}
	}

	wire::Bytes &bytes_;
	const scene::SceneModel &model_;
	const snapshot::EngineApiTable &engine_;
	std::string_view text_;
	base::LineTable lines_;
};

void put_held(wire::Bytes &r_bytes, const World::File &p_file, const snapshot::EngineApiTable &p_engine) {
	static_assert(std::variant_size_v<decltype(p_file.held)> == tag::HELD_COUNT);
	const auto held = [&](tag::Held p_kind) { wire::write_word(r_bytes, uint32_t(p_kind)); };
	if (const World::Layer *layer = std::get_if<World::Layer>(&p_file.held)) {
		held(tag::Held::Layer);
		LayerWriter(r_bytes, *layer, p_engine).write();
	} else if (const World::Foreign *script = std::get_if<World::Foreign>(&p_file.held)) {
		held(tag::Held::Script);
		wire::write(r_bytes, !script->global_name.empty());
		if (!script->global_name.empty()) {
			put_text(r_bytes, script->global_name);
		}
		const bool of_script = !script->base_script.empty();
		const std::string &base = of_script ? script->base_script : script->native_base;
		wire::write(r_bytes, !base.empty());
		if (!base.empty()) {
			wire::write_word(r_bytes, uint32_t(of_script ? tag::Base::File : tag::Base::Engine));
			put_text(r_bytes, base);
		}
		put_list(r_bytes, script->mentions, [&](const std::string &p_path) { put_text(r_bytes, p_path); });
	} else if (const World::Unread *why = std::get_if<World::Unread>(&p_file.held)) {
		held(tag::Held::Unread);
		wire::write_word(r_bytes, uint32_t(*why));
	} else {
		held(tag::Held::Other);
	}
}

void put_world(wire::Bytes &r_bytes, const World &p_world, const snapshot::EngineApiTable &p_engine) {
	put_list(r_bytes, p_world.files, [&](const World::File &p_file) {
		put_text(r_bytes, p_file.path);
		put_text(r_bytes, p_file.type);
		put_held(r_bytes, p_file, p_engine);
	});
	put_list(r_bytes, p_world.skipped, [&](const std::string &p_path) { put_text(r_bytes, p_path); });
	put_list(r_bytes, p_world.uids, [&](const std::pair<std::string, std::string> &p_uid) {
		put_text(r_bytes, p_uid.first);
		put_text(r_bytes, p_uid.second);
	});
	wire::write(r_bytes, p_world.main.has_value());
	if (p_world.main) {
		put_text(r_bytes, *p_world.main);
	}
	put_list(r_bytes, p_world.autoloads, [&](const World::Autoload &p_autoload) {
		put_text(r_bytes, p_autoload.name);
		put_text(r_bytes, p_autoload.path);
		wire::write(r_bytes, p_autoload.global);
	});
}

bool read_text(wire::Reader &r_from, std::string &r_text) {
	wire::Bytes bytes;
	if (!r_from.sized(bytes)) {
		return false;
	}
	r_text.assign(bytes.begin(), bytes.end());
	return true;
}

bool read_notice(wire::Reader &r_from, Notice &r_notice) {
	return wire::read(r_from, r_notice.hint) && read_text(r_from, r_notice.code) && read_text(r_from, r_notice.text);
}

template <typename T, typename Read>
bool read_list(wire::Reader &r_from, std::vector<T> &r_items, Read p_read) {
	uint32_t count;
	if (!r_from.count(count)) {
		return false;
	}
	for (; count > 0; count--) {
		if (!p_read(r_from, r_items.emplace_back())) {
			return false;
		}
	}
	return true;
}

bool read_script(wire::Reader &r_from, Compiled &r_script) {
	uint32_t status;
	if (!read_text(r_from, r_script.path) || !r_from.tag(status, tag::STATUS_COUNT) || !r_from.sized(r_script.artifact) || !r_from.sized(r_script.lines)) {
		return false;
	}
	r_script.status = Compiled::Status(status);
	return read_list(r_from, r_script.errors, read_text) && read_list(r_from, r_script.notices, read_notice);
}

bool read_fault(wire::Reader &r_from, SceneReport::Fault &r_fault) {
	return read_text(r_from, r_fault.code) && read_text(r_from, r_fault.text);
}

bool read_gap(wire::Reader &r_from, SceneReport::Gap &r_gap) {
	return wire::read(r_from, r_gap.unsupported) && read_text(r_from, r_gap.text);
}

bool read_scene(wire::Reader &r_from, SceneReport &r_scene) {
	return read_text(r_from, r_scene.path) && read_list(r_from, r_scene.errors, read_fault) && read_list(r_from, r_scene.notices, read_notice) && read_list(r_from, r_scene.gaps, read_gap);
}

bool read_report(wire::Reader &r_from, ScriptReport &r_report) {
	bool placed;
	if (!wire::read(r_from, r_report.severity) || !read_text(r_from, r_report.code) || !wire::read(r_from, placed)) {
		return false;
	}
	if (placed) {
		base::SourcePosition &at = r_report.at.emplace();
		if (!r_from.word(at.line) || !r_from.word(at.column)) {
			return false;
		}
	}
	return read_text(r_from, r_report.excerpt) && read_text(r_from, r_report.text);
}

bool read_export(wire::Reader &r_from, ExportRow &r_row) {
	return wire::read(r_from, r_row.name) && r_from.word(r_row.usage) && r_from.word(r_row.hint) &&
			wire::read(r_from, r_row.kind) && wire::read(r_from, r_row.class_name) && wire::read(r_from, r_row.text) &&
			wire::read(r_from, r_row.parts) && wire::read(r_from, r_row.numbers) && wire::read(r_from, r_row.type) && wire::read(r_from, r_row.initial);
}

bool read_enum(wire::Reader &r_from, Numbered &r_enum) {
	return wire::read(r_from, r_enum.decl) && wire::read(r_from, r_enum.cases);
}

bool read_class(wire::Reader &r_from, ExportClass &r_cls) {
	return wire::read(r_from, r_cls.decl) && wire::read(r_from, r_cls.inner) && wire::read(r_from, r_cls.parent) &&
			wire::read(r_from, r_cls.generic_bases) && read_list(r_from, r_cls.properties, read_export);
}

bool read_checked(wire::Reader &r_from, CheckedScript &r_script) {
	return read_text(r_from, r_script.path) && read_list(r_from, r_script.reports, read_report) &&
			read_list(r_from, r_script.enums, read_enum) && read_list(r_from, r_script.classes, read_class);
}

// What the answers of both calls have in common: a part for each source, and the scenes.
template <typename Script>
std::string read_answer(const wire::Bytes &p_answer, const std::vector<Source> &p_sources, bool (*p_read)(wire::Reader &, Script &), std::vector<Script> &r_scripts, std::optional<std::vector<SceneReport>> &r_scenes) {
	wire::Reader from(p_answer);
	uint32_t revision;
	if (!from.word(revision) || revision != tag::REVISION) {
		return "the answer has a different protocol revision";
	}
	uint32_t count;
	if (!from.count(count) || count != p_sources.size()) {
		return "the answer is not about each script";
	}
	r_scripts.resize(count);
	for (uint32_t i = 0; i < count; i++) {
		if (!p_read(from, r_scripts[i])) {
			return "unreadable answer at byte " + std::to_string(from.at);
		}
		if (r_scripts[i].path != p_sources[i].path) {
			return "the answer is about " + r_scripts[i].path + " in the place of " + p_sources[i].path;
		}
	}
	bool checked;
	if (!wire::read(from, checked) || (checked && !read_list(from, r_scenes.emplace(), read_scene))) {
		return "unreadable answer about scenes at byte " + std::to_string(from.at);
	}
	return from.done() ? "" : "extra bytes after the answer";
}

// The type of the answer is that of the question.
template <typename Question>
bool put(wire::Bytes &r_bytes, const typename Question::Answer &p_answer) {
	wire::write(r_bytes, p_answer);
	return true;
}

bool of_engine(const wire::ClassRef &p_class) {
	return p_class.if_is<wire::ClassRef::Engine>() != nullptr;
}

// The call in progress.
struct Call {
	const BuildFacts &facts;
	const StopFlag &stop;
	wire::Bytes &result;
	wire::Bytes answer; // It has to stay until the next question.
	std::string error;

	// Then the result counts for nothing, and every answer is empty.
	bool over() const { return stop != Stop::No || !error.empty(); }

	static void ask(void *p_context, const uint8_t *p_question, size_t p_size, PetrichorBytes *r_answer) noexcept {
		Call &call = *static_cast<Call *>(p_context);
		*r_answer = {};
		if (call.over()) {
			return;
		}
		wire::Reader from(p_question, p_size);
		wire::Question question;
		if (!wire::read(from, question) || !from.done()) {
			call.error = "Unreadable question about a project at byte " + std::to_string(from.at);
			return;
		}
		call.answer.clear();
		if (!call.facts.answer(question, call.answer)) {
			call.error = "Expected an engine class in host question " + std::to_string(question.v.index());
			return;
		}
		*r_answer = { call.answer.data(), call.answer.size() };
	}

	static void receive(void *p_context, const PetrichorBytes *p_answer) noexcept {
		Call &call = *static_cast<Call *>(p_context);
		if (!call.over() && p_answer->size) {
			call.result.assign(p_answer->data, p_answer->data + p_answer->size);
		}
	}
};

} // namespace

wire::Bytes build_input(bool p_debug, const std::vector<Source> &p_sources, const World *p_world, const snapshot::EngineApiTable &p_engine) {
	wire::Bytes bytes;
	wire::write_word(bytes, tag::REVISION);
	wire::write(bytes, p_debug);
	put_list(bytes, p_sources, [&](const Source &p_source) {
		put_bytes(bytes, p_source.path);
		put_bytes(bytes, p_source.bytes);
	});
	wire::write(bytes, p_world != nullptr);
	if (p_world) {
		put_world(bytes, *p_world, p_engine);
	}
	return bytes;
}

std::string read_build(const wire::Bytes &p_answer, const std::vector<Source> &p_sources, BuildAnswer &r_answer) {
	BuildAnswer answer;
	if (std::string why = read_answer(p_answer, p_sources, read_script, answer.scripts, answer.scenes); !why.empty()) {
		return why;
	}
	for (const Compiled &script : answer.scripts) {
		const bool done = script.status == Compiled::Status::Done;
		if (done ? script.artifact.empty() || !script.errors.empty() : !script.artifact.empty() || !script.lines.empty() || script.errors.empty()) {
			return "the build gives " + script.path + (done ? " no program, or errors beside it" : " no reason, or a program beside its errors");
		}
	}
	r_answer = std::move(answer);
	return "";
}

std::string read_check(const wire::Bytes &p_answer, const std::vector<Source> &p_sources, CheckAnswer &r_answer) {
	CheckAnswer answer;
	if (std::string why = read_answer(p_answer, p_sources, read_checked, answer.scripts, answer.scenes); !why.empty()) {
		return why;
	}
	const auto place = [](const ScriptReport &p_report) {
		const base::SourcePosition at = p_report.at.value_or(base::SourcePosition());
		return std::make_tuple(!p_report.at, at.line, at.column);
	};
	for (CheckedScript &script : answer.scripts) {
		std::stable_sort(script.reports.begin(), script.reports.end(), [&](const ScriptReport &p_a, const ScriptReport &p_b) { return place(p_a) < place(p_b); });
	}
	r_answer = std::move(answer);
	return "";
}

BuildFacts::BuildFacts(base::NameTable &p_names, const snapshot::Snapshot &p_snapshot, const engine::HostFacts &p_host) :
		names_(p_names), host_(p_host) {
	for (const names::OutsideName &name : names::outside_names(p_snapshot)) {
		const wire::Unsupplied what = name.autoload ? wire::Unsupplied::Autoload : wire::Unsupplied::Script;
		outside_[name.name.index()].push_back(wire::Global{ wire::Global::Unsupplied{ what } });
	}
}

// The project's before the engine's. Lean puts those of its scripts in front.
std::vector<wire::Global> BuildFacts::global(wire::NameId p_name) const {
	const auto found = outside_.find(p_name);
	std::vector<wire::Global> meanings = found == outside_.end() ? std::vector<wire::Global>() : found->second;
	if (const std::optional<wire::Global> engine = host_.global(p_name)) {
		meanings.push_back(*engine);
	}
	return meanings;
}

bool BuildFacts::answer(const wire::Question &p_question, wire::Bytes &r_bytes) const {
	using F = wire::Question;
	switch (p_question.kind()) {
		case F::Kind::Text: {
			const base::NameId name = names_.at(p_question.if_is<F::Text>()->n);
			return put<F::Text>(r_bytes, name.is_valid() ? std::string(names_.text(name)) : std::string());
		}
		case F::Kind::Name:
			return put<F::Name>(r_bytes, names_.intern(p_question.if_is<F::Name>()->s).index());
		case F::Kind::Global:
			return put<F::Global>(r_bytes, global(p_question.if_is<F::Global>()->n));
		case F::Kind::HostClass: {
			const wire::ClassRef &cls = p_question.if_is<F::HostClass>()->c;
			return of_engine(cls) && put<F::HostClass>(r_bytes, host_.host_class(cls));
		}
		case F::Kind::HostNames: {
			const wire::ClassRef &cls = p_question.if_is<F::HostNames>()->c;
			return of_engine(cls) && put<F::HostNames>(r_bytes, host_.names(cls));
		}
		case F::Kind::HostMember: {
			const F::HostMember &member = *p_question.if_is<F::HostMember>();
			const wire::HostRef::Cls *cls = member.h.if_is<wire::HostRef::Cls>();
			return (!cls || of_engine(cls->c)) && put<F::HostMember>(r_bytes, host_.member(member.h, member.n));
		}
		case F::Kind::HostEnum: {
			const F::HostEnum &host_enum = *p_question.if_is<F::HostEnum>();
			return put<F::HostEnum>(r_bytes, host_.host_enum(host_enum.owner, host_enum.n));
		}
		case F::Kind::Builtin:
			return put<F::Builtin>(r_bytes, host_.builtin(p_question.if_is<F::Builtin>()->b));
		case F::Kind::Operators: {
			const F::Operators &op = *p_question.if_is<F::Operators>();
			return put<F::Operators>(r_bytes, host_.operators(op.unary, op.op, op.left));
		}
	}
	return false;
}

Ended run_project(PetrichorFront p_front, PetrichorFrontJob p_job, const BuildFacts &p_facts, const wire::Bytes &p_input, const StopFlag &p_stop, wire::Bytes &r_answer) {
	Call call{ p_facts, p_stop, r_answer, {}, {} };
	const PetrichorFrontStatus status = p_front(p_job, p_input.data(), p_input.size(), Call::ask, &call, Call::receive, &call);
	switch (p_stop.load()) {
		case Stop::GiveWay:
			return GaveWay{};
		case Stop::Drop:
			return Dropped{};
		case Stop::No:
			break;
	}
	if (!call.error.empty()) {
		return Failed{ std::move(call.error) };
	}
	if (status != PETRICHOR_FRONT_DONE) {
		return Failed{ "Front end job " + std::to_string(p_job) + " returned status " + std::to_string(status) };
	}
	return Done{};
}

} // namespace petrichor::compiler::front
