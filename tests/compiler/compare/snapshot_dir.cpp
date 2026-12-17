#include "compare/snapshot_dir.h"

#include "adapter/editor/snapshot_facts.h"

namespace petrichor::compare {

namespace {

// False, with what is wrong but not which file, when it is missing or
// malformed.
bool read_document(const std::string &p_path, snapshot_io::JsonValue &r_value, std::string &r_error) {
	const std::optional<std::string> text = snapshot_io::read_file(p_path);
	if (!text) {
		r_error = "not found";
		return false;
	}
	return snapshot_io::parse_json(*text, r_value, r_error);
}

} // namespace

std::unique_ptr<SnapshotDir> SnapshotDir::open(const std::string &p_dir, std::string &r_error) {
	const std::string path = p_dir + "/" + snapshot_io::MANIFEST_FILE;
	snapshot_io::JsonValue value;
	std::string error;
	if (!read_document(path, value, error)) {
		r_error = path + ": " + error;
		return nullptr;
	}
	// read_manifest() refuses another format.
	std::unique_ptr<SnapshotDir> snapshot(new SnapshotDir());
	snapshot_io::JsonErrors errors;
	if (!snapshot_io::read_manifest(value, snapshot->manifest_, errors) || !errors.empty()) {
		r_error = p_dir + ":";
		for (const std::string &message : errors.messages) {
			r_error += "\n" + message;
		}
		return nullptr;
	}
	for (size_t i = 0; i < snapshot->manifest_.files.size(); i++) {
		snapshot->files_.emplace(snapshot->manifest_.files[i].path, i);
	}
	snapshot->dir_ = p_dir;
	return snapshot;
}

const snapshot_io::SnapshotFile *SnapshotDir::file(const std::string &p_path) const {
	const auto found = files_.find(p_path);
	return found == files_.end() ? nullptr : &manifest_.files[found->second];
}

std::optional<std::string> SnapshotDir::bytes(const std::string &p_path) const {
	const snapshot_io::SnapshotFile *listed = file(p_path);
	if (!listed || listed->copy.empty()) {
		return std::nullopt;
	}
	return snapshot_io::read_file(dir_ + "/" + listed->copy);
}

bool SnapshotDir::godot_check(snapshot_io::GodotCheck &r_check, snapshot_io::JsonErrors &r_errors) const {
	snapshot_io::JsonValue value;
	std::string error;
	if (!read_document(dir_ + "/" + snapshot_io::CHECK_FILE, value, error)) {
		r_errors.add(snapshot_io::CHECK_FILE, error);
		return false;
	}
	const size_t before = r_errors.messages.size();
	return snapshot_io::read_check(value, r_check, r_errors) && r_errors.messages.size() == before;
}

bool SnapshotDir::project_facts(snapshot_io::ProjectFacts &r_facts, snapshot_io::JsonErrors &r_errors) const {
	const size_t before = r_errors.messages.size();
	return snapshot_io::read_project_facts(dir_, r_facts, r_errors) && r_errors.messages.size() == before;
}

bool SnapshotDir::engine_facts(snapshot_io::EngineFacts &r_facts, snapshot_io::JsonErrors &r_errors) const {
	const size_t before = r_errors.messages.size();
	return snapshot_io::read_engine_facts(dir_, r_facts, r_errors) && r_errors.messages.size() == before;
}

bool SnapshotDir::document(const std::string &p_relative, snapshot_io::JsonValue &r_value, std::string &r_error) const {
	std::string error;
	if (!read_document(dir_ + "/" + p_relative, r_value, error)) {
		r_error = p_relative + ": " + error;
		return false;
	}
	return true;
}

} // namespace petrichor::compare
