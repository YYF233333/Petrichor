#include "compiler/base/interner.h"

#include "compiler/words.gen.h"

namespace petrichor::compiler::base {

ProjectTables::ProjectTables() {
	for (const std::string_view word : LANGUAGE_WORDS) {
		names.intern(word);
	}
	paths.intern("");
	for (const char *name : { "ConversionError", "message", "CancelReason", "REQUESTED", "OWNER_FREED", "AWAITED_FREED" }) {
		names.intern(name);
	}
}

} // namespace petrichor::compiler::base
