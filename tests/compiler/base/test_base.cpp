#include "compiler/base/arena.h"
#include "compiler/base/decl_id.h"
#include "compiler/base/diagnostic.h"
#include "compiler/base/fingerprint.h"
#include "compiler/base/interner.h"
#include "compiler/base/source.h"
#include "compiler/base/stack.h"
#include "doctest.h"

#include <algorithm>
#include <atomic>
#include <mutex>
#include <numeric>
#include <ostream>
#include <random>
#include <string>
#include <thread>
#include <type_traits>
#include <utility>
#include <vector>

#ifdef _WIN32
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#ifndef NOMINMAX
#define NOMINMAX
#endif
#include <windows.h>
#else
#include <pthread.h>
#endif

namespace base = petrichor::compiler::base;

namespace {

base::Fingerprint fingerprint(uint64_t p_low, uint64_t p_high) {
	base::Fingerprint result;
	result.low = p_low;
	result.high = p_high;
	return result;
}

std::string bytes_up_to(size_t p_count) {
	std::string bytes;
	for (size_t i = 0; i < p_count; i++) {
		bytes.push_back(char(i));
	}
	return bytes;
}

} // namespace

// The fingerprint is SipHash-1-3 with 128-bit output (fingerprint.h) under the
// key 00 01 … 0f. The expected values are the reference vectors of rustc's
// SipHasher128 for the inputs 00 01 … of each length
// (github.com/rust-lang/rustc-stable-hash 588c1f4c, src/sip128/tests.rs:27-92,
// read as two little-endian words at 95-125), so they hold on every platform.
TEST_CASE("fingerprints are SipHash-1-3 with 128 bits, however the bytes are fed") {
	const std::pair<size_t, base::Fingerprint> vectors[] = {
		{ 0, fingerprint(0xbea58827b2bc7ee7ull, 0x013030dd6adb62fdull) },
		{ 1, fingerprint(0xa8edd36004376ffcull, 0x63f02f2bcc73055eull) },
		{ 4, fingerprint(0x5a282bac714e780cull, 0x252cbf8fe7928e9full) },
		{ 7, fingerprint(0xc3e0aaf223b98410ull, 0x77ab4808c82e2fa6ull) },
		{ 8, fingerprint(0xb4dae3d5e1fe12aaull, 0x99c7f935ab164f72ull) },
		{ 9, fingerprint(0x9439f32c04b8dd81ull, 0x427c1394000e72f4ull) },
		{ 15, fingerprint(0x6c52bdb205557ec1ull, 0x09017e1eeccd2129ull) },
		{ 16, fingerprint(0xeb8e511557d9a8d0ull, 0x93179e3df8b013b5ull) },
		{ 63, fingerprint(0x6f42fe4ee300584cull, 0xad6052a70a6b9f07ull) },
	};
	for (const auto &vector : vectors) {
		const size_t length = vector.first;
		const base::Fingerprint &expected = vector.second;
		INFO(length, " bytes");
		const std::string input = bytes_up_to(length);
		CHECK(base::fingerprint_of(input) == expected);
		base::FingerprintBuilder by_byte;
		for (const char c : input) {
			by_byte.add_u8(uint8_t(c));
		}
		CHECK(by_byte.finish() == expected);
		base::FingerprintBuilder in_pieces;
		const size_t cut = std::min<size_t>(length, 3);
		in_pieces.add_bytes(input.data(), cut);
		in_pieces.add_bytes(input.data() + cut, length - cut);
		CHECK(in_pieces.finish() == expected);
	}
	// Integers are little-endian at their width.
	base::FingerprintBuilder four;
	four.add_u32(0x03020100);
	CHECK(four.finish() == vectors[2].second);
	base::FingerprintBuilder eight;
	eight.add_u64(0x0706050403020100ull);
	CHECK(eight.finish() == vectors[4].second);
}

// The same fields give the same fingerprint on every platform. The expected
// values are the SipHash of the bytes 2a | 78563412 | efcdab8967452301 |
// 0300000000000000 e99ba8 | 0000000000000000 | 0100000000000000
// 0200000000000000, and of the two pairs of strings so encoded, computed by a
// separate implementation that gives the 64 reference vectors above.
TEST_CASE("fields go into a fingerprint at fixed widths, strings after their lengths") {
	base::FingerprintBuilder builder;
	builder.add_u8(0x2A);
	builder.add_u32(0x12345678);
	builder.add_u64(0x0123456789ABCDEFull);
	builder.add_string("\xE9\x9B\xA8");
	builder.add_string("");
	builder.add(fingerprint(1, 2));
	CHECK(builder.finish() == fingerprint(0x8d3acd8b037b54b5ull, 0xdafc0d6916e8b8daull));

	const auto of = [](const char *p_first, const char *p_second) {
		base::FingerprintBuilder fields;
		fields.add_string(p_first);
		fields.add_string(p_second);
		return fields.finish();
	};
	CHECK(of("ab", "c") == fingerprint(0x9dbbd2f8612bcf00ull, 0x057dd4208aae6122ull));
	CHECK(of("a", "bc") == fingerprint(0x7241901cce6d7c59ull, 0x90275d52ac47a1e8ull));
	CHECK(of("ab", "c") != of("a", "bc"));
}

TEST_CASE("names that 8 threads intern at once get one id each, whose text stays") {
	constexpr int THREADS = 8;
	constexpr int SHARED = 6000; // Interned by every thread, past several chunks.
	constexpr int OWN = 200; // Interned by one thread.
	base::NameTable names;
	std::vector<std::vector<base::NameId>> ids(THREADS, std::vector<base::NameId>(SHARED));
	std::atomic<int> wrong_texts{ 0 };
	std::vector<std::thread> threads;
	for (int t = 0; t < THREADS; t++) {
		threads.emplace_back([&, t] {
			std::vector<int> order(SHARED + OWN);
			std::iota(order.begin(), order.end(), 0);
			std::shuffle(order.begin(), order.end(), std::mt19937(t));
			for (const int i : order) {
				const std::string name = i < SHARED ? "n" + std::to_string(i) : "t" + std::to_string(t) + "_" + std::to_string(i);
				const base::NameId id = names.intern(name);
				if (i < SHARED) {
					ids[t][i] = id;
				}
				// Read without the lock while the other threads append.
				if (names.text(id) != name) {
					wrong_texts++;
				}
			}
		});
	}
	for (std::thread &thread : threads) {
		thread.join();
	}
	CHECK(wrong_texts == 0);
	CHECK(names.size() == uint32_t(SHARED + THREADS * OWN));
	int differing = 0;
	for (int i = 0; i < SHARED; i++) {
		for (int t = 1; t < THREADS; t++) {
			differing += ids[t][i] != ids[0][i];
		}
		CHECK(names.text(ids[0][i]) == "n" + std::to_string(i));
	}
	CHECK(differing == 0);
	CHECK(names.find("n0") == ids[0][0]);
	CHECK(!names.find("absent").is_valid());
}

TEST_CASE("entries of an append-only table keep their addresses as it grows, and are read without the lock") {
	base::AppendOnlyTable<uint64_t> table;
	std::mutex lock;
	const auto append = [&](uint64_t p_value) {
		std::lock_guard<std::mutex> guard(lock);
		return table.append(p_value);
	};
	for (uint64_t i = 0; i < 1024; i++) {
		append(i * 3);
	}
	const uint64_t *first = &table[0];
	const uint64_t *last = &table[1023];
	std::atomic<bool> done{ false };
	std::atomic<int> wrong{ 0 };
	std::thread reader([&] {
		std::mt19937 random(1);
		while (!done) {
			const uint32_t size = table.size();
			const uint32_t at = random() % size;
			if (table[size - 1] != uint64_t(size - 1) * 3 || table[at] != uint64_t(at) * 3) {
				wrong++;
			}
		}
	});
	// Into the sixth chunk.
	for (uint64_t i = 1024; i < 40000; i++) {
		append(i * 3);
	}
	done = true;
	reader.join();
	CHECK(wrong == 0);
	CHECK(table.size() == 40000);
	CHECK(&table[0] == first);
	CHECK(&table[1023] == last);
	CHECK(table[39999] == 39999 * 3);
}

namespace {

struct Step {
	const char *name;
	base::DeclKind kind;
	uint32_t ordinal;
};

struct Written {
	const char *file;
	std::vector<Step> steps;
};

// Declarations of two files, each step with the ordinal the outline gives it:
// a second `var x` beside a `func x` is the second of its kind.
const std::vector<Written> &declarations() {
	using K = base::DeclKind;
	static const std::vector<Written> written = {
		{ "res://b.pet", {} },
		{ "res://b.pet", { { "Inner", K::InnerClass, 0 }, { "f", K::Func, 0 } } },
		{ "res://a.pet", { { "x", K::Var, 0 } } },
		{ "res://a.pet", { { "x", K::Func, 0 } } },
		{ "res://a.pet", { { "x", K::Var, 1 } } },
		{ "res://a.pet", {} },
		{ "res://a.pet", { { "Shape", K::Enum, 0 }, { "Circle", K::EnumValue, 0 }, { "radius", K::Field, 0 } } },
		{ "res://b.pet", { { "Inner", K::InnerClass, 0 } } },
	};
	return written;
}

base::DeclId declare(base::ProjectTables &r_tables, const Written &p_written) {
	base::DeclId id;
	id.file = r_tables.paths.intern(p_written.file);
	id.path = r_tables.decl_paths.root();
	for (const Step &written : p_written.steps) {
		base::DeclStep step;
		step.parent = id.path;
		step.name = r_tables.names.intern(written.name);
		step.kind = written.kind;
		step.ordinal = written.ordinal;
		id.path = r_tables.decl_paths.intern(step);
		CHECK(step.parent.index() < id.path.index());
		CHECK(r_tables.decl_paths.step(id.path) == step);
	}
	return id;
}

// The texts of the declarations interned in `p_order`, sorted by id and by
// text.
std::pair<std::vector<std::string>, std::vector<std::string>> texts_in_order(const std::vector<size_t> &p_order) {
	base::ProjectTables tables;
	std::vector<std::pair<base::DeclId, std::string>> declared;
	for (const size_t i : p_order) {
		const base::DeclId id = declare(tables, declarations()[i]);
		declared.push_back({ id, base::decl_text(tables, id) });
	}
	std::sort(declared.begin(), declared.end(), [](const auto &p_a, const auto &p_b) { return p_a.first < p_b.first; });
	std::vector<std::string> by_id;
	for (const auto &each : declared) {
		by_id.push_back(each.second);
	}
	std::vector<std::string> by_text = by_id;
	std::sort(by_text.begin(), by_text.end());
	return { by_id, by_text };
}

} // namespace

TEST_CASE("a declaration path is interned after its parent, and its text orders as no id does") {
	base::ProjectTables tables;
	const base::DeclId root = declare(tables, declarations()[0]);
	const base::DeclId nested = declare(tables, declarations()[6]);
	CHECK(root.path == tables.decl_paths.root());
	CHECK(tables.decl_paths.depth(root.path) == 0);
	CHECK(tables.decl_paths.depth(nested.path) == 3);
	CHECK(base::decl_text(tables, root) == "res://b.pet");
	CHECK(base::decl_text(tables, nested) == "res://a.pet/Shape#Enum@0/Circle#EnumValue@0/radius#Field@0");
	CHECK(declare(tables, declarations()[6]) == nested);

	std::vector<size_t> order(declarations().size());
	std::iota(order.begin(), order.end(), 0);
	const std::vector<size_t> reversed(order.rbegin(), order.rend());
	const auto forward = texts_in_order(order);
	const auto backward = texts_in_order(reversed);
	CHECK(forward.first != backward.first);
	CHECK(forward.second == backward.second);
	const std::vector<std::string> expected = {
		"res://a.pet",
		"res://a.pet/Shape#Enum@0/Circle#EnumValue@0/radius#Field@0",
		"res://a.pet/x#Func@0",
		"res://a.pet/x#Var@0",
		"res://a.pet/x#Var@1",
		"res://b.pet",
		"res://b.pet/Inner#InnerClass@0",
		"res://b.pet/Inner#InnerClass@0/f#Func@0",
	};
	CHECK(forward.second == expected);
}

// Only a sink makes the proof (diagnostic.h). A class whose only constructor
// is private but defaulted is an aggregate in C++17, which `ErrorReported{}`
// would make from outside.
static_assert(!std::is_default_constructible<base::ErrorReported>::value);
static_assert(!std::is_aggregate<base::ErrorReported>::value);
static_assert(!std::is_constructible<base::ErrorReported, bool>::value);
static_assert(std::is_same<decltype(std::declval<base::DiagnosticSink &>().error(base::Location(), std::string())), base::ErrorReported>::value);
static_assert(std::is_void<decltype(std::declval<base::DiagnosticSink &>().warning(base::Location(), std::string(), std::string()))>::value);
static_assert(std::is_void<decltype(std::declval<base::DiagnosticSink &>().hint(base::Location(), std::string(), std::string()))>::value);
static_assert(std::is_void<decltype(std::declval<base::DiagnosticSink &>().report(base::Diagnostic()))>::value);

TEST_CASE("a sink has errors when it keeps an error, reported or reused") {
	base::DiagnosticSink sink;
	sink.warning(base::Location(), "unused_variable", "The local variable \"a\" is never used.");
	sink.hint(base::Location(), "hint", "A hint.");
	CHECK(!sink.has_errors());
	sink.error(base::Location(), "An error.");
	CHECK(sink.has_errors());
	REQUIRE(sink.diagnostics().size() == 3);
	CHECK(sink.diagnostics()[0].severity == base::Severity::Warning);
	CHECK(sink.diagnostics()[0].warning == "unused_variable");
	CHECK(sink.diagnostics()[1].severity == base::Severity::Hint);
	CHECK(sink.diagnostics()[2].severity == base::Severity::Error);
	CHECK(sink.diagnostics()[2].warning.empty());

	base::DiagnosticSink reused;
	reused.report(sink.diagnostics()[0]);
	CHECK(!reused.has_errors());
	reused.report(sink.diagnostics()[2]);
	CHECK(reused.has_errors());
}

TEST_CASE("diagnostics are shown by path text, offset and message, whatever order they come in") {
	base::ProjectTables tables;
	// Interned against the order of their texts, so that ids order them wrongly.
	const base::FileId z = tables.paths.intern("res://z.pet");
	const base::FileId a = tables.paths.intern("res://a.pet");
	const auto at = [](base::FileId p_file, uint32_t p_begin, uint32_t p_end) {
		base::Location location;
		location.file = p_file;
		location.span = { p_begin, p_end };
		return location;
	};
	const auto made = [](base::Location p_location, const char *p_message, base::Severity p_severity = base::Severity::Error) {
		base::Diagnostic diagnostic;
		diagnostic.location = p_location;
		diagnostic.message = p_message;
		diagnostic.severity = p_severity;
		return diagnostic;
	};
	std::vector<base::Diagnostic> diagnostics = {
		made(at(z, 0, 1), "A."),
		made(at(a, 10, 11), "B."),
		made(at(a, 10, 11), "A."),
		made(at(a, 10, 12), "A."),
		made(at(a, 10, 11), "A.", base::Severity::Warning),
		made(at(a, 2, 3), "Z."),
		made(at(a, 10, 11), "A."),
	};
	diagnostics.back().related.push_back({ at(z, 4, 5), "The other one." });
	// The file and offset, the message and the number of related places,
	// then what only breaks ties: the end and the severity.
	const auto shown = [&](std::vector<base::Diagnostic> p_diagnostics) {
		base::sort_for_output(tables.paths, p_diagnostics);
		std::vector<std::pair<std::string, std::string>> lines;
		for (const base::Diagnostic &d : p_diagnostics) {
			lines.push_back({ std::string(tables.paths.text(d.location.file)) + ":" + std::to_string(d.location.span.begin) + " " + d.message + " " + std::to_string(d.related.size()), std::to_string(d.location.span.end) + " " + std::to_string(int(d.severity)) });
		}
		return lines;
	};
	const auto expected = shown(diagnostics);
	std::vector<std::string> keys;
	for (const auto &line : expected) {
		keys.push_back(line.first);
	}
	CHECK(keys == std::vector<std::string>{ "res://a.pet:2 Z. 0", "res://a.pet:10 A. 0", "res://a.pet:10 A. 1", "res://a.pet:10 A. 0", "res://a.pet:10 A. 0", "res://a.pet:10 B. 0", "res://z.pet:0 A. 0" });
	std::mt19937 random(7);
	for (int i = 0; i < 50; i++) {
		std::shuffle(diagnostics.begin(), diagnostics.end(), random);
		CHECK(shown(diagnostics) == expected);
	}
}

TEST_CASE("an arena aligns what it gives, takes values larger than a block, rewinds and counts") {
	base::Arena arena;
	size_t given = 0;
	for (const size_t align : { 1, 2, 4, 8, 16, 32, 64, 128, 4096 }) {
		for (const size_t size : { 1, 3, 24 }) {
			const uintptr_t at = reinterpret_cast<uintptr_t>(arena.allocate(size, align));
			CHECK(at % align == 0);
			given += size;
		}
	}
	struct alignas(64) Line {
		unsigned char bytes[64];
	};
	CHECK(reinterpret_cast<uintptr_t>(arena.make<Line>()) % 64 == 0);
	given += sizeof(Line);
	CHECK(arena.used_bytes() == given);

	const base::Arena::Mark mark = arena.mark();
	const size_t held = arena.heap_bytes();
	int *kept = arena.make<int>(42);
	given += sizeof(int);
	const base::Arena::Mark after_kept = arena.mark();
	const size_t held_after_kept = arena.heap_bytes();
	// Three times the largest block (1 MiB).
	const size_t large = 3 << 20;
	unsigned char *big = static_cast<unsigned char *>(arena.allocate(large, 16));
	big[0] = 1;
	big[large - 1] = 2;
	CHECK(arena.heap_bytes() >= held + large);
	const int numbers[] = { 7, 8, 9 };
	const int *copied = arena.copy_array(numbers, 3);
	CHECK(copied[2] == 9);
	CHECK(arena.used_bytes() == given + large + sizeof(numbers));
	CHECK(arena.heap_bytes() >= arena.used_bytes());

	arena.rewind(after_kept);
	CHECK(*kept == 42);
	CHECK(arena.used_bytes() == given);
	CHECK(arena.heap_bytes() == held_after_kept);
	arena.rewind(mark);
	CHECK(arena.used_bytes() == given - sizeof(int));
	CHECK(arena.heap_bytes() == held);
	CHECK(*arena.make_array<int>(4) == 0);
}

namespace {

// The size of the stack of the calling thread, as the platform reports it.
size_t stack_size_here() {
#ifdef _WIN32
	ULONG_PTR low = 0;
	ULONG_PTR high = 0;
	GetCurrentThreadStackLimits(&low, &high);
	return size_t(high - low);
#elif defined(__APPLE__)
	return pthread_get_stacksize_np(pthread_self());
#else
	pthread_attr_t attributes;
	void *address = nullptr;
	size_t size = 0;
	if (pthread_getattr_np(pthread_self(), &attributes) == 0) {
		pthread_attr_getstack(&attributes, &address, &size);
		pthread_attr_destroy(&attributes);
	}
	return size;
#endif
}

// The bytes from the lowest to the highest of the frames' arrays, which are all
// live at once. Not the distance from the first array to the deepest: gcc may
// lay out the arrays of a call inlined into its caller in either order.
struct Spanned {
	uintptr_t low = UINTPTR_MAX;
	uintptr_t high = 0;
};

// Recurses `p_depth` times with 4 KiB of stack per call.
uint8_t descend(int p_depth, Spanned &r_spanned) {
	volatile unsigned char frame[4096];
	frame[0] = uint8_t(p_depth);
	frame[sizeof(frame) - 1] = uint8_t(p_depth);
	r_spanned.low = std::min(r_spanned.low, reinterpret_cast<uintptr_t>(&frame[0]));
	r_spanned.high = std::max(r_spanned.high, reinterpret_cast<uintptr_t>(&frame[sizeof(frame) - 1]) + 1);
	const uint8_t below = p_depth == 0 ? 0 : descend(p_depth - 1, r_spanned);
	// Read after the call, so that it is no tail call.
	return uint8_t(below + frame[sizeof(frame) - 1] - uint8_t(p_depth));
}

} // namespace

// The criteria of the syntax layer run on a 512 KiB thread. Without
// STACK_SIZE_PARAM_IS_A_RESERVATION, Windows takes the size as what is
// committed first and reserves the executable's 8 MiB (SConstruct /STACK);
// without an attribute, Linux and macOS give a new thread their default of
// 8 MiB. Either would let a test meant for 512 KiB pass on far more.
TEST_CASE("work given a stack size runs on a new thread with that stack") {
	const std::thread::id caller = std::this_thread::get_id();
	std::thread::id worker;
	size_t size = 0;
	REQUIRE(base::run_on_stack(base::TEST_STACK_BYTES, [&] {
		worker = std::this_thread::get_id();
		size = stack_size_here();
	}));
	CHECK(worker != caller);
	INFO(size, " bytes of stack for ", base::TEST_STACK_BYTES, " asked");
	CHECK(size >= base::TEST_STACK_BYTES);

	// About 400 KiB of a 512 KiB stack.
	Spanned spanned;
	uint8_t changed = 1;
	REQUIRE(base::run_on_stack(base::TEST_STACK_BYTES, [&] { changed = descend(100, spanned); }));
	CHECK(changed == 0);
	// The budget only in plain builds: under the sanitizers, Linux gave the
	// thread 16 MiB for 4 MiB asked (CI run 50135972750), and AddressSanitizer
	// may keep frames apart from the stack.
#ifndef ASAN_ENABLED
	CHECK(size <= 2 * base::TEST_STACK_BYTES);
	CHECK(spanned.high - spanned.low >= 400 * 1024);
#endif
}

TEST_CASE("an empty text has one line") {
	CHECK(base::LineTable().line_count() == 1);
	CHECK(base::LineTable("").line_count() == 1);
	CHECK(base::LineTable().line_of(0) == 0);
	CHECK(base::LineTable("a\nb").line_of(3) == 1);
}

// Ported from tests/compiler/test_lexer.cpp, whose functions moved to
// base/source.h.
TEST_CASE("columns count code points") {
	const std::string text = "\"雨后\" x";
	CHECK(base::LineTable(text).position(text, uint32_t(text.find('x'))).column == 6);
}

// LSP 3.17, Position: lines end at \n, \r\n or \r; columns count UTF-16 code
// units, so an emoji takes two; a column past the line's end is its end.
TEST_CASE("LSP positions count UTF-16 code units") {
	const std::string text = "a😀b\r\n雨x\rz";
	const std::vector<base::Utf16Position> at = base::utf16_positions(text, { 13, 5, 7, 11, 99 });
	CHECK((at[0].line == 2 && at[0].character == 0));
	CHECK((at[1].line == 0 && at[1].character == 3));
	CHECK((at[2].line == 0 && at[2].character == 4));
	CHECK((at[3].line == 1 && at[3].character == 1));
	CHECK((at[4].line == 2 && at[4].character == 1));
	CHECK(base::utf16_offset(text, { 0, 3 }) == 5);
	CHECK(base::utf16_offset(text, { 0, 2 }) == 1);
	CHECK(base::utf16_offset(text, { 0, 99 }) == 6);
	CHECK(base::utf16_offset(text, { 1, 1 }) == 11);
	CHECK(base::utf16_offset(text, { 2, 0 }) == 13);
	CHECK(base::utf16_offset(text, { 9, 0 }) == 14);
}
