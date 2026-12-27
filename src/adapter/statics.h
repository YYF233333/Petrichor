#pragma once

#include "exec/exec.h"

#include <cstdint>
#include <string>
#include <utility>
#include <vector>

// The static side of the scripts' classes: their variables, and that each class
// is set up once, by the first that needs it (spec §5.2). Both are one for all
// programs that take the class from its file.

namespace petrichor::exec {
class Domain;
}

namespace petrichor {

bool is_static_row(const std::string &p_name);
// static.script.C.s: a variable of the class, for all threads.
bool bind_static(const exec::Image &p_image, uint32_t p_storage, exec::StorageFns &r_fns, std::string &r_error);
// rt.ensure_class[C](Ctx, Type[C]) { ready() failed(Fault) fault }.
bool bind_ensure_class(const exec::Image &p_image, uint32_t p_request, const exec::Host::Types &p_types, exec::RequestFn &r_fn, std::string &r_error);
// constant.known.V() { done(bool) } and constant.publish.V(T) take [0] { done() }, where V
// is a static.script.C.s that whoever reads it first fills.
bool bind_constant(const exec::Image &p_image, uint32_t p_request, exec::RequestFn &r_fn, std::string &r_error);
void static_initializers(const exec::RequestFn &p_ask, std::vector<std::pair<const void *, exec::EntryRef>> &r_out);
bool static_pending(const void *p_side);

// Lets go of what the static variables of the domain's classes hold, those of the class that was
// set up last first. A variable can have an object of its own script, which keeps the script
// and so the variable. Only as the game ends, when no other thread runs scripts: a class is
// not set up again, and reading such a variable is a SlotEmpty from then on.
void clear_statics(const exec::Domain &p_domain);

} // namespace petrichor
