// The comparison tool of the compiler's rewrite (tests/compare/format.md §8):
// it parses the command line, calls the library in tests/compiler/compare/
// and gives the exit code.

#include "adapter/editor/snapshot_json.h"
#include "compare/diff.h"
#include "compare/inputs_report.h"
#include "compare/observations.h"
#include "compare/pipeline.h"
#include "compare/snapshot_dir.h"

#include <charconv>
#include <cstdint>
#include <cstdio>
#include <cwchar>
#include <map>
#include <memory>
#include <optional>
#include <set>
#include <string>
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
#endif

using namespace petrichor;
using namespace petrichor::compare;

namespace {

constexpr int DONE = 0;
constexpr int FOUND = 1; // an unclassified difference, or inputs that do not decode
constexpr int FAILED = 2;

const char *const USAGE = R"(usage:
  compare run --pipeline=old --snapshot=<dir> --out=<file> [--seed=N] [--kinds=<kind>,...]
  compare godot --snapshot=<dir> --out=<file>
  compare diff <A> <B> --ledger=<file> --out=<file> [--previous=<file>]
  compare inputs <dir>

run     the old compiler on a snapshot as pet check runs it in the editor; seed 0
        keeps pet check's order, another shuffles the scripts and the scenes
godot   what pet check reported in the editor that exported the snapshot
diff    the records of B against those of A, classified by the ledger
inputs  the snapshot's inputs for the new pipeline, read by its reader

kinds: summary, diagnostic, reference, node_path, module, verify
exit:  0 done; 1 diff found an unclassified difference, or inputs an input that
       does not decode; 2 error, such as a command or a file that is wrong
)";

struct Command {
	std::vector<std::string> operands;
	std::map<std::string, std::string> options;

	const std::string *option(const std::string &p_name) const {
		const auto found = options.find(p_name);
		return found == options.end() ? nullptr : &found->second;
	}
};

int fail(const std::string &p_message) {
	std::fprintf(stderr, "compare: %s\n", p_message.c_str());
	return FAILED;
}

// Each "--<name>=<value>" with a name of `p_names`, at most once; the other
// arguments after the command are its operands.
bool parse(const std::vector<std::string> &p_args, const std::set<std::string> &p_names, Command &r_command, std::string &r_error) {
	for (size_t i = 1; i < p_args.size(); i++) {
		const std::string &arg = p_args[i];
		if (arg.compare(0, 2, "--") != 0) {
			r_command.operands.push_back(arg);
			continue;
		}
		const size_t equals = arg.find('=');
		const std::string name = arg.substr(2, equals == std::string::npos ? std::string::npos : equals - 2);
		if (!p_names.count(name)) {
			r_error = "the command takes no option " + arg;
			return false;
		}
		if (equals == std::string::npos || equals + 1 == arg.size()) {
			r_error = "--" + name + " takes a value, as --" + name + "=<value>";
			return false;
		}
		if (!r_command.options.emplace(name, arg.substr(equals + 1)).second) {
			r_error = "--" + name + " is given twice";
			return false;
		}
	}
	return true;
}

// The options every use of the command gives, and how many operands.
bool complete(const Command &p_command, const std::vector<std::string> &p_required, size_t p_operands, std::string &r_error) {
	for (const std::string &name : p_required) {
		if (!p_command.option(name)) {
			r_error = "--" + name + " is required";
			return false;
		}
	}
	if (p_command.operands.size() != p_operands) {
		r_error = "the command takes " + std::to_string(p_operands) + " operands, not " + std::to_string(p_command.operands.size());
		return false;
	}
	return true;
}

void print_notes(const Observations &p_observations, const char *p_indent) {
	for (const std::string &note : p_observations.notes) {
		std::printf("%snote: %s\n", p_indent, note.c_str());
	}
}

int write(Observations &r_observations, const std::string &p_out) {
	r_observations.sort();
	std::string error;
	if (!write_observations(r_observations, p_out, error)) {
		return fail(error);
	}
	print_notes(r_observations, "");
	std::printf("%zu records to %s\n", r_observations.records.size(), p_out.c_str());
	return DONE;
}

int run_pipeline(const std::vector<std::string> &p_args) {
	Command command;
	std::string error;
	if (!parse(p_args, { "pipeline", "snapshot", "out", "seed", "kinds" }, command, error) || !complete(command, { "pipeline", "snapshot", "out" }, 0, error)) {
		return fail(error);
	}
	if (*command.option("pipeline") != "old") {
		return fail("no pipeline is named \"" + *command.option("pipeline") + "\"; there is only old");
	}
	RunOptions options;
	if (const std::string *seed = command.option("seed")) {
		const char *end = seed->data() + seed->size();
		const std::from_chars_result read = std::from_chars(seed->data(), end, options.seed);
		if (read.ec != std::errc() || read.ptr != end) {
			return fail("--seed takes a whole number from 0 to 2^64 - 1, not " + *seed);
		}
	}
	if (const std::string *kinds = command.option("kinds")) {
		for (size_t start = 0; start <= kinds->size();) {
			size_t end = kinds->find(',', start);
			if (end == std::string::npos) {
				end = kinds->size();
			}
			RecordKind kind = RecordKind::Summary;
			if (!kind_named(std::string_view(*kinds).substr(start, end - start), kind)) {
				return fail("no kind of record is named \"" + kinds->substr(start, end - start) + "\"");
			}
			options.kinds.insert(kind);
			start = end + 1;
		}
	}
	const std::unique_ptr<SnapshotDir> snapshot = SnapshotDir::open(*command.option("snapshot"), error);
	if (!snapshot) {
		return fail(error);
	}
	Observations observations;
	if (!make_old_pipeline()->run(*snapshot, options, observations)) {
		print_notes(observations, "");
		return fail("the old pipeline did not run on " + snapshot->dir());
	}
	return write(observations, *command.option("out"));
}

int run_godot(const std::vector<std::string> &p_args) {
	Command command;
	std::string error;
	if (!parse(p_args, { "snapshot", "out" }, command, error) || !complete(command, { "snapshot", "out" }, 0, error)) {
		return fail(error);
	}
	const std::unique_ptr<SnapshotDir> snapshot = SnapshotDir::open(*command.option("snapshot"), error);
	if (!snapshot) {
		return fail(error);
	}
	Observations observations;
	if (!godot_observations(*snapshot, observations, error)) {
		return fail(error);
	}
	return write(observations, *command.option("out"));
}

bool load_ledger(const std::string &p_path, Ledger &r_ledger) {
	const std::optional<std::string> text = snapshot_io::read_file(p_path);
	if (!text) {
		fail(p_path + ": cannot be read");
		return false;
	}
	snapshot_io::JsonValue value;
	std::string error;
	if (!snapshot_io::parse_json(*text, value, error)) {
		fail(p_path + ":" + error);
		return false;
	}
	snapshot_io::JsonErrors errors;
	if (!read_ledger(value, r_ledger, errors)) {
		for (const std::string &message : errors.messages) {
			fail(p_path + ": " + message);
		}
		return false;
	}
	return true;
}

int run_diff(const std::vector<std::string> &p_args) {
	Command command;
	std::string error;
	if (!parse(p_args, { "ledger", "out", "previous" }, command, error) || !complete(command, { "ledger", "out" }, 2, error)) {
		return fail(error);
	}
	Observations a;
	Observations b;
	Ledger ledger;
	if (!read_observations(command.operands[0], a, error) || !read_observations(command.operands[1], b, error)) {
		return fail(error);
	}
	if (!load_ledger(*command.option("ledger"), ledger)) {
		return FAILED;
	}
	std::vector<Difference> previous;
	if (const std::string *path = command.option("previous")) {
		if (!read_differences(*path, previous, error)) {
			return fail(error);
		}
	}

	std::vector<RecordKind> skipped;
	const std::vector<Difference> differences = diff(a, b, skipped);
	const std::vector<int> classes = classify(differences, ledger);
	const Summary summary = summarize(differences, classes, ledger, command.option("previous") ? &previous : nullptr);
	if (!write_differences(differences, classes, ledger, *command.option("out"), error)) {
		return fail(error);
	}

	std::printf("a: %s (%s, seed %llu)\n", command.operands[0].c_str(), a.pipeline.c_str(), static_cast<unsigned long long>(a.seed));
	print_notes(a, "  ");
	std::printf("b: %s (%s, seed %llu)\n", command.operands[1].c_str(), b.pipeline.c_str(), static_cast<unsigned long long>(b.seed));
	print_notes(b, "  ");
	if (!skipped.empty()) {
		std::string names;
		for (const RecordKind kind : skipped) {
			names += (names.empty() ? "" : ", ") + std::string(kind_name(kind));
		}
		std::printf("not compared, as one side does not give them: %s\n", names.c_str());
	}
	std::printf("differences: %zu, new %zu, classified %zu, unclassified %zu\n", summary.total, summary.added, summary.classified, summary.unclassified);
	for (const LedgerClass &each : ledger.classes) {
		std::printf("  %s (%s): %zu\n", each.id.c_str(), conclusion_name(each.conclusion), summary.by_class.at(each.id));
	}
	return summary.unclassified ? FOUND : DONE;
}

int run_inputs(const std::vector<std::string> &p_args) {
	Command command;
	std::string error;
	if (!parse(p_args, {}, command, error) || !complete(command, {}, 1, error)) {
		return fail(error);
	}
	const std::unique_ptr<SnapshotDir> snapshot = SnapshotDir::open(command.operands[0], error);
	if (!snapshot) {
		return fail(error);
	}
	const InputsReport report = report_inputs(*snapshot);
	for (const std::string &message : report.errors) {
		std::printf("error: %s\n", message.c_str());
	}
	if (!report.errors.empty()) {
		return FOUND;
	}
	std::printf("files: %zu\n", report.files);
	for (const auto &[kind, count] : report.kinds) {
		if (count) {
			std::printf("  %s: %zu\n", kind.c_str(), count);
		}
	}
	if (report.unreadable) {
		std::printf("unreadable: %zu\n", report.unreadable);
	}
	std::printf("engine classes: %zu\nscene models: %zu\n", report.engine_classes, report.scene_models);
	return DONE;
}

int run(const std::vector<std::string> &p_args) {
	if (p_args.empty()) {
		std::fputs(USAGE, stderr);
		return FAILED;
	}
	if (p_args[0] == "--help") {
		std::fputs(USAGE, stdout);
		return DONE;
	}
	if (p_args[0] == "inputs") {
		return run_inputs(p_args);
	}
	if (p_args[0] == "run") {
		return run_pipeline(p_args);
	}
	if (p_args[0] == "godot") {
		return run_godot(p_args);
	}
	if (p_args[0] == "diff") {
		return run_diff(p_args);
	}
	std::fprintf(stderr, "compare: no command is named \"%s\"\n\n%s", p_args[0].c_str(), USAGE);
	return FAILED;
}

} // namespace

// Paths reach the library as UTF-8, which it opens through
// std::filesystem::u8path; Windows gives main() the system's code page.
#ifdef _WIN32
int wmain(int p_argc, wchar_t **p_argv) {
	std::vector<std::string> args;
	for (int i = 1; i < p_argc; i++) {
		const int wide_size = int(wcslen(p_argv[i]));
		std::string arg(WideCharToMultiByte(CP_UTF8, 0, p_argv[i], wide_size, nullptr, 0, nullptr, nullptr), '\0');
		WideCharToMultiByte(CP_UTF8, 0, p_argv[i], wide_size, arg.data(), int(arg.size()), nullptr, nullptr);
		args.push_back(std::move(arg));
	}
	return run(args);
}
#else
int main(int p_argc, char **p_argv) {
	return run(std::vector<std::string>(p_argv + 1, p_argv + p_argc));
}
#endif
