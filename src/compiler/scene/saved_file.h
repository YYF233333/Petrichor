#pragma once

// What a scene or resource file stores, as the front end sees it (Front.Saved in
// lean/Front/Decls.lean), and where in the file it stands.

#include "compiler/scene/open_scene.h"

#include <functional>
#include <map>
#include <memory>
#include <string>
#include <utility>
#include <vector>

namespace petrichor::compiler::scene {

// The properties of a resource without a file of its own, or of a resource file.
struct Resource {
	const File *in = nullptr;
	std::string_view type;
	uint32_t first = 0;
	uint32_t count = 0;
	std::vector<uint32_t> values; // Of a resource that stands in a value: its properties.
	Span header;

	explicit operator bool() const { return in; }

	template <typename F>
	void each(F &&p_take) const {
		for (uint32_t i = 0; i < count; i++) {
			const PropertyValue &property = in->model->properties[first + i];
			p_take(in->text(property.name), property.value, property.span);
		}
		for (const uint32_t at : values) {
			const Value &property = in->value(at);
			p_take(in->text(property.text), in->model->children[property.first_child], property.span);
		}
	}
	const Value *find(std::string_view p_name) const {
		const Value *found = nullptr;
		each([&](std::string_view p_property, uint32_t p_value, Span) {
			if (p_property == p_name) {
				found = &in->value(p_value);
			}
		});
		return found;
	}
	bool local() const {
		const Value *flag = find("resource_local_to_scene");
		return flag && flag->kind == ValueKind::Bool && flag->integer;
	}
};

Resource own_resource(const File &p_file);
// Without a file where there is none with the id.
Resource sub_resource(const File &p_file, uint32_t p_id);

bool engine_inherits(const snapshot::EngineApiTable &p_engine, std::string_view p_class, std::string_view p_base);

// The answer to `saved`, and what a report needs beside it.
struct Built {
	std::shared_ptr<const wire::Saved> saved;
	OpenPtr open; // Of a scene.
	std::vector<FilePtr> from;
	uint64_t since = 1;

	// Where each part stands that the file writes itself.
	std::vector<Span> objects;
	std::map<std::pair<uint32_t, std::string>, Span> given;
	std::vector<std::pair<Span, Span>> connections;
	std::vector<std::pair<FilePtr, Span>> uses; // Also in the file of an animation.
};

// What the rest of the project gives. `file` is null while the engine has to read one.
struct Around {
	base::NameTable &names;
	const snapshot::EngineApiTable &engine;
	std::function<FilePtr(uint32_t)> file;
};
// `p_open` is null for a resource file.
std::shared_ptr<Built> build(const FilePtr &p_file, const OpenPtr &p_open, wire::SavedRole p_role, const Around &p_around);

} // namespace petrichor::compiler::scene
