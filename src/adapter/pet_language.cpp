#include "adapter/pet_language.h"

using namespace godot;

namespace petrichor {

PetLanguage *PetLanguage::singleton = nullptr;

Dictionary PetLanguage::_validate(const String &, const String &, bool, bool, bool, bool) const {
	Dictionary result;
	result["valid"] = true;
	result["errors"] = Array();
	result["warnings"] = Array();
	result["functions"] = PackedStringArray();
	result["safe_lines"] = PackedInt32Array();
	return result;
}

Dictionary PetLanguage::_complete_code(const String &, const String &, Object *) const {
	Dictionary result;
	result["result"] = OK;
	result["options"] = Array();
	result["force"] = false;
	result["call_hint"] = String();
	return result;
}

Dictionary PetLanguage::_lookup_code(const String &, const String &, const String &, Object *) const {
	Dictionary result;
	result["result"] = ERR_UNAVAILABLE;
	return result;
}

} // namespace petrichor
