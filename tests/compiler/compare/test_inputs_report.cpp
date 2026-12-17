#include "adapter/editor/snapshot_format.h"
#include "adapter/editor/snapshot_json.h"
#include "compare/inputs_report.h"
#include "compare/snapshot_dir.h"
#include "compare/test_support.h"
#include "doctest.h"
#include "helpers.h"

#include <map>
#include <memory>
#include <string>
#include <utility>
#include <vector>

using namespace petrichor;
using namespace petrichor::compare;

namespace {

// A snapshot as write_fake_snapshot() writes it, with a binary scene added to
// its manifest and `p_documents` written as its inputs/.
std::unique_ptr<SnapshotDir> snapshot_with(const std::string &p_name, const std::map<std::string, std::string> &p_documents) {
	tests::FakeProject project;
	project.sources = { { "res://a.pet", "extends Node\n" }, { "res://b.gd", "extends Node\n" } };
	const std::string dir = testing::scratch_dir(p_name);
	std::string error;
	CHECK_MESSAGE(testing::write_fake_snapshot(project, dir, error), error);

	const std::string manifest_path = dir + "/" + snapshot_io::MANIFEST_FILE;
	snapshot_io::JsonValue value;
	CHECK_MESSAGE(snapshot_io::parse_json(snapshot_io::read_file(manifest_path).value_or(""), value, error), error);
	snapshot_io::Manifest manifest;
	snapshot_io::JsonErrors errors;
	CHECK(snapshot_io::read_manifest(value, manifest, errors));
	snapshot_io::SnapshotFile scene;
	scene.path = "res://h.scn";
	scene.type = "PackedScene";
	scene.sha256 = std::string(64, '0');
	manifest.files.push_back(scene);
	CHECK_MESSAGE(snapshot_io::write_file(manifest_path, snapshot_io::write_manifest(manifest), error), error);

	for (const auto &[relative, text] : p_documents) {
		CHECK_MESSAGE(snapshot_io::write_file(dir + "/" + relative, text, error), error);
	}
	std::unique_ptr<SnapshotDir> snapshot = SnapshotDir::open(dir, error);
	CHECK_MESSAGE(snapshot != nullptr, error);
	return snapshot;
}

std::map<std::string, std::string> inputs() {
	return {
		{ "inputs/engine.json", R"({"classes": [{"name": "Node", "parent": "Object", "can_instantiate": true}, {"name": "Object", "can_instantiate": true}]})" },
		{ "inputs/settings.json", R"({"autoloads": []})" },
		{ "inputs/global_classes.json", R"({"classes": []})" },
		{ "inputs/foreign.json", R"({"res://b.gd": {"compiled": true}})" },
		{ "inputs/models.json", R"({"res://h.scn": "inputs/models/0.json"})" },
		{ "inputs/models/0.json", R"({"nodes": [{"name": "H", "type": "Node3D"}]})" },
	};
}

std::string joined(const std::vector<std::string> &p_lines) {
	std::string text;
	for (const std::string &line : p_lines) {
		text += line + "\n";
	}
	return text;
}

} // namespace

TEST_CASE("compare inputs counts what the new pipeline's reader reads of a snapshot") {
	const std::unique_ptr<SnapshotDir> snapshot = snapshot_with("inputs-report", inputs());
	if (!snapshot) {
		return;
	}
	const InputsReport report = report_inputs(*snapshot);
	CHECK(joined(report.errors) == "");
	CHECK(report.files == 3);
	const std::vector<std::pair<std::string, size_t>> kinds = {
		{ "Script", 1 },
		{ "GDScript", 1 },
		{ "CSharp", 0 },
		{ "OtherScript", 0 },
		{ "TextScene", 0 },
		{ "TextResource", 0 },
		{ "BinaryScene", 1 },
		{ "BinaryResource", 0 },
		{ "Other", 0 },
	};
	CHECK(report.kinds == kinds);
	CHECK(report.unreadable == 0);
	CHECK(report.engine_classes == 2);
	CHECK(report.scene_models == 1);
}

TEST_CASE("compare inputs lists each message of the reader, and counts nothing then") {
	std::map<std::string, std::string> documents = inputs();
	documents.erase("inputs/models.json");
	documents["inputs/engine.json"] = R"({"classes": [{"name": "Node", "parent": "Object", "bogus": 1}]})";
	const std::unique_ptr<SnapshotDir> snapshot = snapshot_with("inputs-report-errors", documents);
	if (!snapshot) {
		return;
	}
	const InputsReport report = report_inputs(*snapshot);
	const std::string errors = joined(report.errors);
	CHECK(errors.find("inputs/models.json") != std::string::npos);
	CHECK(errors.find("bogus") != std::string::npos);
	CHECK(report.files == 0);
	CHECK(report.engine_classes == 0);
	CHECK(report.scene_models == 0);
}
