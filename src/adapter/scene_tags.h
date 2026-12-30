#pragma once

#include <godot_cpp/classes/packed_scene.hpp>
#include <godot_cpp/classes/resource_format_saver.hpp>

namespace petrichor {

class PetSceneSaver : public godot::ResourceFormatSaver {
	GDCLASS(PetSceneSaver, godot::ResourceFormatSaver);

protected:
	static void _bind_methods() {}

public:
	bool _recognize(const godot::Ref<godot::Resource> &p_resource) const override;
	bool _recognize_path(const godot::Ref<godot::Resource> &p_resource, const godot::String &p_path) const override;
	godot::Error _save(const godot::Ref<godot::Resource> &p_resource, const godot::String &p_path, uint32_t p_flags) override;
};

} // namespace petrichor
