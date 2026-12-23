#include "project/edits.h"

#include "compiler/syntax/parser.h"

#include <algorithm>
#include <sstream>

namespace petrichor::tests {

namespace base = compiler::base;
namespace syntax = compiler::syntax;

namespace {

bool ends_with(const std::string &p_text, const std::string &p_end) {
	return p_text.size() >= p_end.size() && p_text.compare(p_text.size() - p_end.size(), p_end.size(), p_end) == 0;
}

struct Token {
	size_t begin;
	size_t end;
	bool name;
};

std::vector<Token> tokens_of(const std::string &p_text) {
	base::ProjectTables tables;
	const auto file = syntax::parse(tables.paths.intern("res://edited.pet"), base::SourceText::make(p_text));
	std::vector<Token> found;
	for (syntax::TokenIndex token = 0; token < file->tokens.size(); token++) {
		const base::Span span = file->tokens.span(token);
		if (!syntax::is_trivia(file->tokens.kind(token)) && span.size() > 0) {
			found.push_back({ span.begin, span.end, file->tokens.kind(token) == syntax::TokenKind::Identifier });
		}
	}
	return found;
}

std::vector<std::string> lines_of(const std::string &p_text) {
	std::vector<std::string> lines;
	std::istringstream from(p_text);
	for (std::string line; std::getline(from, line);) {
		lines.push_back(line + '\n');
	}
	return lines;
}

std::string joined(const std::vector<std::string> &p_lines) {
	std::string text;
	for (const std::string &line : p_lines) {
		text += line;
	}
	return text;
}

} // namespace

Edits::Edits(FileBytes p_files, uint64_t p_seed) :
		files_(std::move(p_files)), random_(p_seed) {
	for (const auto &[path, text] : files_) {
		before_[path].push_back(text);
		if (ends_with(path, ".pet")) {
			for (const Token &token : tokens_of(text)) {
				tokens_.push_back(text.substr(token.begin, token.end - token.begin));
				if (token.name) {
					names_.push_back(tokens_.back());
				}
			}
		}
	}
	names_.push_back("T");
	tokens_.push_back("[T]");
}

std::string Edits::any(const std::string &p_extension) {
	std::vector<std::string> paths;
	for (const auto &[path, text] : files_) {
		if (ends_with(path, p_extension)) {
			paths.push_back(path);
		}
	}
	return paths.empty() ? std::string() : paths[below(paths.size())];
}

void Edits::put(const std::string &p_path, std::string p_text) {
	before_[p_path].push_back(p_text);
	files_[p_path] = std::move(p_text);
}

std::string Edits::step() {
	std::string done;
	for (size_t count = 1 + below(3); count > 0; count--) {
		done += change() + "; ";
	}
	return done;
}

std::string Edits::change() {
	const std::string script = any(".pet");
	switch (script.empty() ? 11 : below(17)) {
		case 0:
		case 1:
		case 2:
		case 3:
			return change_token(script);
		case 4:
		case 5:
		case 6:
			return change_name(script);
		case 7:
		case 8:
		case 9:
			return change_line(script);
		case 10:
		case 11:
			return change_files();
		case 12:
			return change_autoloads();
		case 13:
			return change_resource();
		case 14:
			return change_bases(script);
		default: {
			// Back to what a file was once, also to one that was there and is not any more.
			auto at = before_.begin();
			std::advance(at, below(before_.size()));
			files_[at->first] = at->second[below(at->second.size())];
			return "an earlier text of " + at->first;
		}
	}
}

std::string Edits::change_token(const std::string &p_path) {
	std::string text = files_[p_path];
	const std::vector<Token> tokens = tokens_of(text);
	if (tokens.empty()) {
		return change_files();
	}
	const Token token = tokens[below(tokens.size())];
	const std::string old = text.substr(token.begin, token.end - token.begin);
	const std::string &other = tokens_[below(tokens_.size())];
	std::string done;
	switch (below(3)) {
		case 0:
			text.erase(token.begin, token.end - token.begin);
			done = "without `" + old + "`";
			break;
		case 1:
			text.replace(token.begin, token.end - token.begin, other);
			done = "`" + other + "` for `" + old + "`";
			break;
		default:
			text.insert(token.end, below(2) ? other : " " + other + " ");
			done = "`" + other + "` after `" + old + "`";
			break;
	}
	put(p_path, text);
	return p_path + ": " + done + " at byte " + std::to_string(token.begin);
}

std::string Edits::change_name(const std::string &p_path) {
	std::string text = files_[p_path];
	std::vector<Token> tokens = tokens_of(text);
	tokens.erase(std::remove_if(tokens.begin(), tokens.end(), [](const Token &p_token) { return !p_token.name; }), tokens.end());
	if (tokens.empty()) {
		return change_token(p_path);
	}
	const Token token = tokens[below(tokens.size())];
	const std::string old = text.substr(token.begin, token.end - token.begin);
	const std::string &other = names_[below(names_.size())];
	const bool everywhere = below(2);
	for (auto at = tokens.rbegin(); at != tokens.rend(); ++at) {
		if (at->begin == token.begin || (everywhere && text.compare(at->begin, at->end - at->begin, old) == 0)) {
			text.replace(at->begin, at->end - at->begin, other);
		}
	}
	put(p_path, text);
	return p_path + ": `" + other + "` for the name `" + old + "`" + (everywhere ? " everywhere" : " at byte " + std::to_string(token.begin));
}

std::string Edits::change_line(const std::string &p_path) {
	std::vector<std::string> lines = lines_of(files_[p_path]);
	if (lines.empty()) {
		return change_files();
	}
	const size_t at = below(lines.size());
	const std::string line = lines[at];
	const std::string of = "line " + std::to_string(at + 1) + " of " + p_path;
	const size_t kind = below(3);
	if (kind != 1) {
		lines.erase(lines.begin() + at);
		put(p_path, joined(lines));
	}
	if (kind == 0) {
		return "without " + of;
	}
	const std::string to = below(2) ? p_path : any(".pet");
	std::vector<std::string> others = lines_of(files_[to]);
	const size_t place = below(others.size() + 1);
	others.insert(others.begin() + place, line);
	put(to, joined(others));
	return of + (kind == 1 ? " also" : " moved") + " to line " + std::to_string(place + 1) + " of " + to;
}

// The class of the file extends that of another one, which often extends it in turn.
std::string Edits::change_bases(const std::string &p_path) {
	const std::string other = any(".pet");
	const auto extend = [&](const std::string &p_class, const std::string &p_base) {
		std::vector<std::string> lines = lines_of(files_[p_class]);
		const std::string clause = "extends \"res://" + p_base + "\"";
		for (std::string &line : lines) {
			if (const size_t at = line.find("extends "); at != std::string::npos && line[0] != '\t') {
				line = line.substr(0, at) + clause + '\n';
				put(p_class, joined(lines));
				return;
			}
		}
		put(p_class, clause + '\n' + files_[p_class]);
	};
	extend(p_path, other);
	const bool circle = below(2);
	if (circle) {
		extend(other, p_path);
	}
	return p_path + (circle ? " and " : " extends ") + other + (circle ? " extend each other" : "");
}

std::string Edits::change_files() {
	static const char *const EXTENSIONS[] = { ".pet", ".pet", ".tscn", ".tres", ".gd", ".png" };
	const std::string extension = EXTENSIONS[below(6)];
	const std::string path = any(extension);
	if (path.empty() || below(3) == 0) {
		const std::string made = "copy" + std::to_string(++copies_ % 4) + extension;
		put(made, path.empty() ? std::string() : files_[path]);
		return made + " as " + path;
	}
	files_.erase(path);
	return "no " + path;
}

std::string Edits::change_autoloads() {
	std::string &text = files_["project.godot"];
	std::vector<std::string> lines = lines_of(text);
	size_t section = size_t(std::find(lines.begin(), lines.end(), "[autoload]\n") - lines.begin());
	if (section == lines.size()) {
		lines.push_back("[autoload]\n");
	}
	size_t end = section + 1;
	while (end < lines.size() && lines[end][0] != '[') {
		end++;
	}
	std::string done;
	const size_t at = section + 1 + below(end - section);
	if (at < end && below(2)) {
		done = "without the autoload " + lines[at];
		lines.erase(lines.begin() + at);
	} else {
		static const char *const EXTENSIONS[] = { ".pet", ".tscn", ".gd" };
		const std::string made = names_[below(names_.size())] + "=\"" + (below(3) ? "*" : "") + "res://" + any(EXTENSIONS[below(3)]) + "\"\n";
		lines.insert(lines.begin() + at, made);
		done = "the autoload " + made;
	}
	text = joined(lines);
	done.erase(std::remove(done.begin(), done.end(), '\n'), done.end());
	return done;
}

std::string Edits::change_resource() {
	const std::string path = any(".tres");
	const size_t at = files_[path].find(" type=\"");
	if (path.empty() || at == std::string::npos) {
		files_.erase("");
		return change_files();
	}
	static const char *const TYPES[] = { "Resource", "PackedScene", "Theme" };
	std::string text = files_[path];
	const std::string type = TYPES[below(3)];
	text.replace(at + 7, text.find('"', at + 7) - at - 7, type);
	put(path, text);
	return path + " as " + type;
}

std::string shown(const base::Diagnostic &p_report, const base::ProjectTables &p_tables) {
	std::ostringstream text;
	const auto show = [&](const base::Location &p_location) {
		if (p_location.file.is_valid()) { // Else the message says where.
			text << p_tables.paths.text(p_location.file) << ':' << p_location.span.begin << '-' << p_location.span.end;
		}
	};
	show(p_report.location);
	text << ' ' << p_report.code << p_report.warning << ": " << p_report.message;
	for (const base::Related &related : p_report.related) {
		text << "; " << related.message << " at ";
		show(related.location);
	}
	return text.str();
}

} // namespace petrichor::tests
