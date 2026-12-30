#include "compiler/front/build.h"
#include "doctest.h"
#include "front/project_files.h"

#include <cstdlib>
#include <string_view>

using namespace petrichor::tests;
namespace wire = petrichor::compiler::front::wire;

namespace {

template <typename T>
bool returns(const T &p_value) {
	T back;
	return wire::decode(wire::encode(p_value), back) && back == p_value;
}

} // namespace

TEST_CASE("words, numbers and texts come back as they were written") {
	CHECK(returns(uint32_t(0xFFFFFFFF)));
	CHECK(returns(int32_t(-2)));
	CHECK(returns(int64_t(-0x123456789ABCDEF)));
	CHECK(returns(uint64_t(0xFEDCBA9876543210)));
	CHECK(returns(uint8_t(255)));
	CHECK(returns(std::string("a\u00E9\u4E2D\U0001F600")));
	CHECK(returns(std::vector<std::optional<std::string>>{ std::nullopt, "", "x" }));
	// A word for each code point, after their number.
	CHECK(wire::encode(std::string("\u4E2D")) == wire::Bytes{ 1, 0, 0, 0, 0x2D, 0x4E, 0, 0 });
}

TEST_CASE("a byte that is part of no character is written as U+FFFD") {
	const std::pair<const char *, uint32_t> cases[] = {
		{ "\xFF", 1 }, { "\xC3", 1 }, { "\xE4\xB8", 2 }, { "\xC0\x80", 2 }, { "\xED\xA0\x80", 3 }, { "\xF4\x90\x80\x80", 4 }
	};
	for (const auto &[text, count] : cases) {
		wire::Bytes expected;
		wire::write_word(expected, count);
		for (uint32_t i = 0; i < count; i++) {
			wire::write_word(expected, 0xFFFD);
		}
		CHECK(wire::encode(std::string(text)) == expected);
	}
}

TEST_CASE("a type that has types in it is copied with them") {
	using wire::View;
	const View names{ View::Array{ View{ View::Builtin{ wire::Builtin::String } } } };
	View copy = names;
	CHECK(copy == names);
	std::get<View::Array>(copy.v).elem = View{ View::Variant{} };
	CHECK_FALSE(copy == names);
	CHECK(returns(View{ View::Func{ false, { names }, {}, wire::Box<View>(copy), View{ View::Void{} } } }));
}

TEST_CASE("bytes that end early or are none of the type are refused where they stand") {
	const wire::Bytes bytes = wire::encode(std::vector<uint32_t>{ 1, 2 });
	std::vector<uint32_t> out;
	for (size_t size = 0; size < bytes.size(); size++) {
		wire::Reader from(bytes.data(), size);
		CHECK_FALSE(wire::read(from, out));
	}
	wire::Severity kind;
	CHECK_FALSE(wire::decode(wire::encode(uint32_t(10)), kind));
	bool flag;
	CHECK_FALSE(wire::decode(wire::encode(uint32_t(2)), flag));
}

TEST_CASE("whole project input and answer agree with Lean") {
	const char *folder = std::getenv("PETRICHOR_FRONT_SAMPLES");
	const char *lean = std::getenv("PETRICHOR_LEAN_LIBRARY");
	if ((folder && std::string_view(folder) == "none") || (!folder && lean && std::string_view(lean) == "none")) {
		MESSAGE("skipping front wire sample check");
		return;
	}
	CHECK_MESSAGE(folder, "set PETRICHOR_FRONT_SAMPLES to the folder that front-test writes, or `none` to skip");
	if (!folder) {
		return;
	}
	using namespace petrichor::compiler;
	using front::World;
	const std::vector<front::Source> sources{ { "res://café.pet", "extends Node\n" } };
	auto model = std::make_shared<scene::SceneModel>();
	model->kind = scene::ModelKind::Resource;
	model->strings = { "Resource", "values", "家" };
	model->type = 0;
	model->values.resize(3);
	model->values[0].kind = scene::ValueKind::Array;
	model->values[0].child_count = 2;
	model->children = { 1, 2 };
	model->values[1].kind = scene::ValueKind::Int;
	model->values[1].integer = -7;
	model->values[2].kind = scene::ValueKind::String;
	model->values[2].text = 2;
	model->properties.push_back({ 1, 0, {}, false });
	model->own_property_count = 1;
	World world;
	world.files = {
		{ "res://a.tres", "Resource", World::Layer{ model, nullptr } },
		{ "res://b.gd", "Script", World::Foreign{ "B", "", "Node", { sources[0].path } } },
		{ "res://c.scn", "PackedScene", World::Unread::NotAsked },
		{ "res://d.png", "", World::Other{} },
	};
	world.skipped = { "res://skip/" };
	world.uids = { { "uid://a", sources[0].path } };
	world.main = "res://c.scn";
	world.autoloads = { { "Game", sources[0].path, true } };
	const snapshot::EngineApiTable engine(std::vector<snapshot::EngineClass>{});
	CHECK(front::build_input(true, sources, &world, engine) == file_bytes(std::filesystem::path(folder) / "build.input"));

	front::BuildAnswer answer;
	REQUIRE(front::read_build(file_bytes(std::filesystem::path(folder) / "build.answer"), sources, answer).empty());
	REQUIRE(answer.scripts.size() == 1);
	const auto &script = answer.scripts[0];
	CHECK(script.status == front::Compiled::Status::Unsupported);
	CHECK(script.errors == std::vector<std::string>{ "missing" });
	REQUIRE(script.notices.size() == 1);
	CHECK(script.notices[0].hint);
	CHECK(script.notices[0].code == "unused");
	CHECK(script.notices[0].text == "家");
	REQUIRE(answer.scenes);
	REQUIRE(answer.scenes->size() == 1);
	const auto &report = answer.scenes->front();
	CHECK(report.path == "res://a.tres");
	REQUIRE(report.errors.size() == 1);
	CHECK(report.errors[0].code == "broken");
	CHECK(report.errors[0].text == "line 3");
	REQUIRE(report.gaps.size() == 1);
	CHECK_FALSE(report.gaps[0].unsupported);
	CHECK(report.gaps[0].text == "file");
}
