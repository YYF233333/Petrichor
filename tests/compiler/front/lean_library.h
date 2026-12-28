#pragma once

#include "compiler/project/project.h"
#include "front/project_files.h"

namespace petrichor::tests {

// The front end of the Lean library that PETRICHOR_LEAN_LIBRARY names, or null
// (`scons lean_library` builds it).
PetrichorFront lean_front();
void finish(const compiler::front::Ticket &p_ticket);
std::shared_ptr<const compiler::front::CheckAnswer> check_project(const FileBytes &p_files);
std::shared_ptr<const compiler::front::BuildAnswer> build_project(const FileBytes &p_files);

} // namespace petrichor::tests
