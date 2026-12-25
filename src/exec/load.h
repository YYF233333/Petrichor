#pragma once

#include "exec/exec.h"

#include <cstdint>
#include <memory>
#include <set>
#include <string>
#include <vector>

// Internal to the executor.

namespace petrichor::exec {

// One program on the way from its artifact to its code. exec/domain.cpp takes the programs of a
// group through these steps together: two that call each other both have their frames laid out
// before either has code.
class Loading {
public:
	virtual ~Loading() = default;
	// Checks Σ against the host's, and lays the frames out. The image has its forms.
	virtual bool layout() = 0;
	// Makes the code and binds the rows. The image has its classes.
	virtual bool generate() = 0;
};

// Both steps say in `r_error` why they fail. `r_slots` keeps the names of the domain's slots.
std::unique_ptr<Loading> start_loading(Image &r_image, Host &p_host, std::set<std::string> &r_slots, const std::vector<uint8_t> &p_lines, LoadError &r_error);

} // namespace petrichor::exec
