#include "compiler/scene/scene_model.h"

namespace petrichor::compiler::scene {

namespace {

size_t heap_of(const std::string &p_text) {
	return p_text.capacity() > std::string().capacity() ? p_text.capacity() + 1 : 0;
}

template <typename T>
size_t heap_of(const std::vector<T> &p_vector) {
	return p_vector.capacity() * sizeof(T);
}

} // namespace

size_t SceneModel::heap_bytes() const {
	size_t bytes = heap_of(key.embedded) + heap_of(strings) + heap_of(values) + heap_of(children) + heap_of(properties);
	for (const std::string &text : strings) {
		bytes += heap_of(text);
	}
	bytes += heap_of(nodes);
	for (const Node &node : nodes) {
		bytes += heap_of(node.parent_id_path) + heap_of(node.owner_id_path) + heap_of(node.groups);
	}
	bytes += heap_of(connections);
	for (const Connection &connection : connections) {
		bytes += heap_of(connection.from_id_path) + heap_of(connection.to_id_path) + heap_of(connection.binds);
	}
	bytes += heap_of(editable_children) + heap_of(ext_resources) + heap_of(sub_resources) + heap_of(diagnostics);
	for (const base::Diagnostic &diagnostic : diagnostics) {
		bytes += heap_of(diagnostic.message) + heap_of(diagnostic.warning) + heap_of(diagnostic.related);
		for (const base::Related &related : diagnostic.related) {
			bytes += heap_of(related.message);
		}
	}
	return bytes;
}

} // namespace petrichor::compiler::scene
