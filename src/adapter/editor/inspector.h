#pragma once

#ifdef TOOLS_ENABLED
#include "compiler/front/build.h"

#include <godot_cpp/classes/script.hpp>
#include <godot_cpp/core/property_info.hpp>

#include <memory>
#include <set>

namespace petrichor {

class PetScript;
struct InspectorTable;

struct ScriptExports {
	std::shared_ptr<const InspectorTable> table;
	godot::Ref<godot::Script> inner;
	std::set<uint64_t> instances;

	static void watch(PetScript *p_script, const godot::String &p_path);
	static bool requested();
	static void publish(const compiler::front::CheckAnswer &p_answer, const compiler::base::NameTable &p_names, bool p_new_only);
	static void clear();

	void *create(godot::Object *p_owner, const PetScript *p_script);
	godot::Ref<godot::Script> parent() const;
	godot::TypedArray<godot::Dictionary> properties() const;
	bool initial(const godot::StringName &p_name, godot::Variant *r_value) const;
};

} // namespace petrichor
#endif
