#pragma once

#ifdef TOOLS_ENABLED
#include "compiler/front/build.h"

#include <godot_cpp/classes/editor_undo_redo_manager.hpp>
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
	static void container_edit(godot::EditorUndoRedoManager *p_history, godot::Object *p_object, const godot::String &p_name, const godot::Variant &p_value);

	void *create(godot::Object *p_owner, const PetScript *p_script);
	godot::Ref<godot::Script> parent() const;
	godot::TypedArray<godot::Dictionary> properties() const;
	bool initial(const godot::StringName &p_name, godot::Variant *r_value) const;
	bool restore_tags(const godot::StringName &p_name) const;
};

} // namespace petrichor
#endif
