#include "front/engine_table.h"

#include <cstdint>
#include <fstream>
#include <iterator>
#include <string>
#include <vector>

namespace petrichor::tests {

namespace snapshot = compiler::snapshot;

namespace {

std::vector<std::string> fields_of(const std::string &p_line) {
	std::vector<std::string> fields(1);
	for (size_t i = 0; i < p_line.size(); i++) {
		if (p_line[i] == '\t') {
			fields.emplace_back();
		} else if (p_line[i] == '\\' && i + 1 < p_line.size()) {
			i++;
			fields.back() += p_line[i] == 't' ? '\t' : (p_line[i] == 'n' ? '\n' : p_line[i]);
		} else {
			fields.back() += p_line[i];
		}
	}
	return fields;
}

// The PropertyInfo that a type in the extension API stands for.
snapshot::EngineType type_of(const std::string &p_type) {
	static const char *const NAMES[] = { "Nil", "bool", "int", "float", "String", "Vector2", "Vector2i", "Rect2", "Rect2i", "Vector3", "Vector3i", "Transform2D", "Vector4", "Vector4i", "Plane", "Quaternion", "AABB", "Basis", "Transform3D", "Projection", "Color", "StringName", "NodePath", "RID", "Object", "Callable", "Signal", "Dictionary", "Array", "PackedByteArray", "PackedInt32Array", "PackedInt64Array", "PackedFloat32Array", "PackedFloat64Array", "PackedStringArray", "PackedVector2Array", "PackedVector3Array", "PackedColorArray", "PackedVector4Array" };
	constexpr uint8_t INT = 2, OBJECT = 24, DICTIONARY = 27, ARRAY = 28;
	constexpr uint32_t CLASS_IS_BITFIELD = 1 << 9, CLASS_IS_ENUM = 1 << 16, NIL_IS_VARIANT = 1 << 17;
	constexpr uint32_t ARRAY_TYPE = 31, DICTIONARY_TYPE = 38;
	const size_t colons = p_type.find("::");
	const std::string kind = colons == std::string::npos ? "" : p_type.substr(0, colons);
	const std::string rest = colons == std::string::npos ? p_type : p_type.substr(colons + 2);
	if (p_type.empty()) {
		return {};
	}
	if (kind == "enum" || kind == "bitfield") {
		return { INT, rest, 0, "", kind == "enum" ? CLASS_IS_ENUM : CLASS_IS_BITFIELD };
	}
	if (kind == "typedarray") {
		return { ARRAY, "", ARRAY_TYPE, rest, 0 };
	}
	if (kind == "typeddictionary") {
		return { DICTIONARY, "", DICTIONARY_TYPE, rest, 0 };
	}
	for (uint8_t i = 1; i < std::size(NAMES); i++) {
		if (p_type == NAMES[i] && i != OBJECT) {
			return { i, "", 0, "", 0 };
		}
	}
	if (p_type == "Variant") {
		return { 0, "", 0, "", NIL_IS_VARIANT };
	}
	// A pointer (PROPERTY_HINT_INT_IS_POINTER).
	if (p_type.find('*') != std::string::npos) {
		return { INT, "", 0, "", 0 };
	}
	return { OBJECT, p_type, 0, "", 0 };
}

std::vector<snapshot::EngineClass> read() {
	std::vector<snapshot::EngineClass> classes;
	std::ifstream file(ENGINE_API_FILE, std::ios::binary);
	for (std::string line; std::getline(file, line);) {
		const std::vector<std::string> f = fields_of(line);
		if (f[0] == "class") {
			classes.emplace_back();
			classes.back().name = f[1];
			classes.back().parent = f[2];
			classes.back().can_instantiate = f[3] == "1";
			classes.back().is_singleton = f[4] == "1";
			continue;
		}
		snapshot::EngineClass &cls = classes.back();
		if (f[0] == "method") {
			snapshot::EngineMethod method;
			method.name = f[1];
			method.owner = cls.name;
			method.is_virtual = f[2].find('v') != std::string::npos;
			method.is_static = f[2].find('s') != std::string::npos;
			method.is_vararg = f[2].find('a') != std::string::npos;
			method.default_count = uint32_t(std::stoul(f[3]));
			method.hash = uint32_t(std::stoull(f[4]));
			method.return_type = type_of(f[5]);
			for (size_t i = 6; i + 2 < f.size(); i += 3) {
				method.params.push_back({ f[i], type_of(f[i + 1]), f[i + 2] });
			}
			cls.methods.push_back(std::move(method));
		} else if (f[0] == "property") {
			cls.properties.push_back({ f[1], type_of(f[2]), cls.name, !f[4].empty(), f[3], f[4], std::stoi(f[5]) });
		} else if (f[0] == "signal") {
			snapshot::EngineSignal signal;
			signal.name = f[1];
			signal.owner = cls.name;
			for (size_t i = 2; i + 1 < f.size(); i += 2) {
				signal.params.push_back({ f[i], type_of(f[i + 1]), "" });
			}
			cls.signals.push_back(std::move(signal));
		} else if (f[0] == "constant") {
			cls.constants.push_back({ f[1], std::stoll(f[2]), "" });
		} else if (f[0] == "enum") {
			snapshot::EngineEnum engine_enum;
			engine_enum.name = f[1];
			engine_enum.is_bitfield = f[2] == "1";
			for (size_t i = 3; i + 1 < f.size(); i += 2) {
				engine_enum.values.emplace_back(f[i], std::stoll(f[i + 1]));
			}
			cls.enums.push_back(std::move(engine_enum));
		}
	}
	return classes;
}

} // namespace

std::shared_ptr<const snapshot::EngineApiTable> engine_table() {
	static const std::shared_ptr<const snapshot::EngineApiTable> table = std::make_shared<const snapshot::EngineApiTable>(read());
	return table;
}

} // namespace petrichor::tests
