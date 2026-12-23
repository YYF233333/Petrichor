#include "compiler/snapshot/engine_api.h"

#include <algorithm>

namespace petrichor::compiler::snapshot {

namespace {

size_t heap_of(const std::string &p_text) {
	return p_text.capacity() > std::string().capacity() ? p_text.capacity() + 1 : 0;
}

size_t heap_of(const EngineType &p_type) {
	return heap_of(p_type.class_name) + heap_of(p_type.hint_string);
}

size_t heap_of(const std::vector<EngineParam> &p_params) {
	size_t bytes = p_params.capacity() * sizeof(EngineParam);
	for (const EngineParam &param : p_params) {
		bytes += heap_of(param.name) + heap_of(param.type) + heap_of(param.default_value);
	}
	return bytes;
}

size_t heap_of(const EngineClass &p_class) {
	size_t bytes = heap_of(p_class.name) + heap_of(p_class.parent);
	bytes += p_class.methods.capacity() * sizeof(EngineMethod);
	for (const EngineMethod &method : p_class.methods) {
		bytes += heap_of(method.name) + heap_of(method.owner) + heap_of(method.params) + heap_of(method.return_type);
	}
	bytes += p_class.properties.capacity() * sizeof(EngineProperty);
	for (const EngineProperty &property : p_class.properties) {
		bytes += heap_of(property.name) + heap_of(property.type) + heap_of(property.owner) + heap_of(property.getter) + heap_of(property.setter);
	}
	bytes += p_class.signals.capacity() * sizeof(EngineSignal);
	for (const EngineSignal &signal : p_class.signals) {
		bytes += heap_of(signal.name) + heap_of(signal.owner) + heap_of(signal.params);
	}
	bytes += p_class.constants.capacity() * sizeof(EngineConstant);
	for (const EngineConstant &constant : p_class.constants) {
		bytes += heap_of(constant.name) + heap_of(constant.enum_name);
	}
	bytes += p_class.enums.capacity() * sizeof(EngineEnum);
	for (const EngineEnum &engine_enum : p_class.enums) {
		bytes += heap_of(engine_enum.name) + engine_enum.values.capacity() * sizeof(engine_enum.values[0]);
		for (const auto &value : engine_enum.values) {
			bytes += heap_of(value.first);
		}
	}
	return bytes;
}

void add_type(base::FingerprintBuilder &r_builder, const EngineType &p_type) {
	r_builder.add_u8(p_type.variant);
	r_builder.add_string(p_type.class_name);
	r_builder.add_u32(p_type.hint);
	r_builder.add_string(p_type.hint_string);
	r_builder.add_u32(p_type.usage);
}

void add_params(base::FingerprintBuilder &r_builder, const std::vector<EngineParam> &p_params) {
	r_builder.add_u32(uint32_t(p_params.size()));
	for (const EngineParam &param : p_params) {
		r_builder.add_string(param.name);
		add_type(r_builder, param.type);
		r_builder.add_string(param.default_value);
	}
}

// Every field of every class, each list after its length, so that no two
// different tables give the same sequence of fields.
base::Fingerprint table_fingerprint(const std::vector<EngineClass> &p_classes) {
	base::FingerprintBuilder builder;
	builder.add_u32(uint32_t(p_classes.size()));
	for (const EngineClass &engine_class : p_classes) {
		builder.add_string(engine_class.name);
		builder.add_string(engine_class.parent);
		builder.add_u8(engine_class.can_instantiate);
		builder.add_u8(engine_class.is_singleton);
		builder.add_u8(engine_class.is_extension);
		builder.add_u32(uint32_t(engine_class.methods.size()));
		for (const EngineMethod &method : engine_class.methods) {
			builder.add_string(method.name);
			builder.add_string(method.owner);
			add_params(builder, method.params);
			builder.add_u32(method.default_count);
			add_type(builder, method.return_type);
			builder.add_u8(method.is_vararg);
			builder.add_u8(method.is_static);
			builder.add_u8(method.is_virtual);
			builder.add_u32(method.hash);
		}
		builder.add_u32(uint32_t(engine_class.properties.size()));
		for (const EngineProperty &property : engine_class.properties) {
			builder.add_string(property.name);
			add_type(builder, property.type);
			builder.add_string(property.owner);
			builder.add_u8(property.writable);
			builder.add_string(property.getter);
			builder.add_string(property.setter);
			builder.add_u32(uint32_t(property.index));
		}
		builder.add_u32(uint32_t(engine_class.signals.size()));
		for (const EngineSignal &signal : engine_class.signals) {
			builder.add_string(signal.name);
			builder.add_string(signal.owner);
			add_params(builder, signal.params);
		}
		builder.add_u32(uint32_t(engine_class.constants.size()));
		for (const EngineConstant &constant : engine_class.constants) {
			builder.add_string(constant.name);
			builder.add_u64(uint64_t(constant.value));
			builder.add_string(constant.enum_name);
		}
		builder.add_u32(uint32_t(engine_class.enums.size()));
		for (const EngineEnum &engine_enum : engine_class.enums) {
			builder.add_string(engine_enum.name);
			builder.add_u8(engine_enum.is_bitfield);
			builder.add_u32(uint32_t(engine_enum.values.size()));
			for (const auto &value : engine_enum.values) {
				builder.add_string(value.first);
				builder.add_u64(uint64_t(value.second));
			}
		}
	}
	return builder.finish();
}

} // namespace

EngineApiTable::EngineApiTable(std::vector<EngineClass> p_classes) :
		classes_(std::move(p_classes)) {
	std::stable_sort(classes_.begin(), classes_.end(), [](const EngineClass &p_a, const EngineClass &p_b) {
		return p_a.name < p_b.name;
	});
	index_.reserve(classes_.size());
	for (uint32_t i = 0; i < classes_.size(); i++) {
		index_.emplace(classes_[i].name, i);
	}
	fingerprint_ = table_fingerprint(classes_);
}

const EngineClass *EngineApiTable::find_class(std::string_view p_name) const {
	const auto found = index_.find(p_name);
	return found == index_.end() ? nullptr : &classes_[found->second];
}

size_t EngineApiTable::heap_bytes() const {
	size_t bytes = classes_.capacity() * sizeof(EngineClass);
	for (const EngineClass &engine_class : classes_) {
		bytes += heap_of(engine_class);
	}
	// Buckets and nodes (the next pointer and the cached hash beside each entry).
	bytes += index_.bucket_count() * sizeof(void *) + index_.size() * (sizeof(std::pair<const std::string_view, uint32_t>) + 2 * sizeof(void *));
	return bytes;
}

} // namespace petrichor::compiler::snapshot
