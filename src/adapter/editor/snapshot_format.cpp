#include "adapter/editor/snapshot_format.h"

#include <charconv>

namespace petrichor::snapshot_io {

namespace {

void put_text(JsonWriter &r_writer, const char *p_key, const std::string &p_text) {
	if (!p_text.empty()) {
		r_writer.key(p_key);
		r_writer.string(p_text);
	}
}

void put_number(JsonWriter &r_writer, const char *p_key, int64_t p_number) {
	if (p_number != 0) {
		r_writer.key(p_key);
		r_writer.integer(p_number);
	}
}

void put_texts(JsonWriter &r_writer, const char *p_key, const std::vector<std::string> &p_texts) {
	if (p_texts.empty()) {
		return;
	}
	r_writer.key(p_key);
	r_writer.begin_array();
	for (const std::string &text : p_texts) {
		r_writer.string(text);
	}
	r_writer.end_array();
}

void get_texts(JsonFields &r_fields, const char *p_key, std::vector<std::string> &r_texts) {
	const JsonValue *array = r_fields.optional(p_key, JsonKind::Array);
	if (!array) {
		return;
	}
	for (size_t i = 0; i < array->array().size(); i++) {
		const JsonValue &item = array->array()[i];
		if (item.is(JsonKind::String)) {
			r_texts.push_back(item.string());
		} else {
			r_fields.errors().add(r_fields.where(p_key) + "[" + std::to_string(i) + "]", "is not a string");
		}
	}
}

// A 64-bit hash as "0x" and 16 lower-case hexadecimal digits.
std::string hash_text(uint64_t p_hash) {
	static const char HEX[] = "0123456789abcdef";
	std::string text = "0x";
	for (int shift = 60; shift >= 0; shift -= 4) {
		text += HEX[(p_hash >> shift) & 0xF];
	}
	return text;
}

bool read_hash(const std::string &p_text, uint64_t &r_hash) {
	if (p_text.size() != 18 || p_text.compare(0, 2, "0x") != 0) {
		return false;
	}
	for (size_t i = 2; i < p_text.size(); i++) {
		if (!((p_text[i] >= '0' && p_text[i] <= '9') || (p_text[i] >= 'a' && p_text[i] <= 'f'))) {
			return false;
		}
	}
	return std::from_chars(p_text.data() + 2, p_text.data() + p_text.size(), r_hash, 16).ec == std::errc();
}

} // namespace

std::string write_manifest(const Manifest &p_manifest) {
	JsonWriter writer;
	writer.begin_object();
	// Always written: a reader of another format must not take the default
	// for its own.
	writer.key("format");
	writer.integer(p_manifest.format);
	put_text(writer, "build", p_manifest.build);
	if (p_manifest.compiler_id != 0) {
		writer.key("compiler_id");
		writer.string(hash_text(p_manifest.compiler_id));
	}
	put_text(writer, "godot", p_manifest.godot);
	put_text(writer, "project", p_manifest.project);
	put_text(writer, "exported_at", p_manifest.exported_at);
	if (!p_manifest.files.empty()) {
		writer.key("files");
		writer.begin_array();
		for (const SnapshotFile &file : p_manifest.files) {
			writer.begin_object();
			writer.key("path");
			writer.string(file.path);
			put_text(writer, "type", file.type);
			put_text(writer, "copy", file.copy);
			put_text(writer, "sha256", file.sha256);
			put_text(writer, "import_sha256", file.import_sha256);
			writer.end_object();
		}
		writer.end_array();
	}
	put_texts(writer, "pet_order", p_manifest.pet_order);
	put_texts(writer, "limits", p_manifest.limits);
	writer.end_object();
	return writer.take();
}

bool read_manifest(const JsonValue &p_value, Manifest &r_manifest, JsonErrors &r_errors) {
	const size_t before = r_errors.messages.size();
	r_manifest = Manifest();
	JsonFields fields(p_value, MANIFEST_FILE, r_errors);
	if (!fields.required("format", r_manifest.format)) {
		return false;
	}
	if (r_manifest.format != SNAPSHOT_FORMAT) {
		r_errors.add(fields.where("format"), "is " + std::to_string(r_manifest.format) + ", and this build reads format " + std::to_string(SNAPSHOT_FORMAT) + " only; export the snapshot again");
		return false;
	}
	fields.optional("build", r_manifest.build);
	const JsonValue *compiler_id = fields.optional("compiler_id", JsonKind::String);
	if (compiler_id && !read_hash(compiler_id->string(), r_manifest.compiler_id)) {
		r_errors.add(fields.where("compiler_id"), "is \"" + compiler_id->string() + "\", not 0x and 16 lower-case hexadecimal digits");
	}
	fields.optional("godot", r_manifest.godot);
	fields.optional("project", r_manifest.project);
	fields.optional("exported_at", r_manifest.exported_at);
	if (const JsonValue *files = fields.optional("files", JsonKind::Array)) {
		for (size_t i = 0; i < files->array().size(); i++) {
			const std::string where = fields.where("files") + "[" + std::to_string(i) + "]";
			JsonFields entry(files->array()[i], where, r_errors);
			SnapshotFile file;
			entry.required("path", file.path);
			entry.optional("type", file.type);
			entry.optional("copy", file.copy);
			entry.optional("sha256", file.sha256);
			entry.optional("import_sha256", file.import_sha256);
			entry.finish();
			if (!r_manifest.files.empty() && file.path <= r_manifest.files.back().path) {
				r_errors.add(where, "\"" + file.path + "\" comes after \"" + r_manifest.files.back().path + "\"; the files are sorted by path, each once");
			}
			r_manifest.files.push_back(std::move(file));
		}
	}
	get_texts(fields, "pet_order", r_manifest.pet_order);
	get_texts(fields, "limits", r_manifest.limits);
	fields.finish();
	return r_errors.messages.size() == before;
}

std::string write_check(const GodotCheck &p_check) {
	JsonWriter writer;
	writer.begin_object();
	put_number(writer, "scripts", p_check.scripts);
	put_number(writer, "scenes", p_check.scenes);
	put_number(writer, "resources", p_check.resources);
	put_number(writer, "failed", p_check.failed);
	if (!p_check.diagnostics.empty()) {
		writer.key("diagnostics");
		writer.begin_array();
		for (const CheckDiagnostic &diagnostic : p_check.diagnostics) {
			writer.begin_object();
			put_text(writer, "file", diagnostic.file);
			put_number(writer, "begin", diagnostic.begin);
			put_number(writer, "end", diagnostic.end);
			put_number(writer, "line", diagnostic.line);
			put_number(writer, "column", diagnostic.column);
			put_text(writer, "severity", diagnostic.severity);
			put_text(writer, "warning", diagnostic.warning);
			put_text(writer, "message", diagnostic.message);
			put_text(writer, "scene", diagnostic.scene);
			put_text(writer, "node", diagnostic.node);
			if (diagnostic.runs) {
				writer.key("runs");
				writer.boolean(true);
			}
			writer.end_object();
		}
		writer.end_array();
	}
	writer.end_object();
	return writer.take();
}

bool read_check(const JsonValue &p_value, GodotCheck &r_check, JsonErrors &r_errors) {
	const size_t before = r_errors.messages.size();
	r_check = GodotCheck();
	JsonFields fields(p_value, CHECK_FILE, r_errors);
	fields.optional("scripts", r_check.scripts);
	fields.optional("scenes", r_check.scenes);
	fields.optional("resources", r_check.resources);
	fields.optional("failed", r_check.failed);
	if (const JsonValue *diagnostics = fields.optional("diagnostics", JsonKind::Array)) {
		for (size_t i = 0; i < diagnostics->array().size(); i++) {
			JsonFields entry(diagnostics->array()[i], fields.where("diagnostics") + "[" + std::to_string(i) + "]", r_errors);
			CheckDiagnostic diagnostic;
			entry.optional("file", diagnostic.file);
			entry.optional("begin", diagnostic.begin);
			entry.optional("end", diagnostic.end);
			entry.optional("line", diagnostic.line);
			entry.optional("column", diagnostic.column);
			entry.optional("severity", diagnostic.severity);
			entry.optional("warning", diagnostic.warning);
			entry.optional("message", diagnostic.message);
			entry.optional("scene", diagnostic.scene);
			entry.optional("node", diagnostic.node);
			entry.optional("runs", diagnostic.runs);
			entry.finish();
			r_check.diagnostics.push_back(std::move(diagnostic));
		}
	}
	fields.finish();
	return r_errors.messages.size() == before;
}

std::string copy_path(const std::string &p_res_path) {
	const std::string res = "res://";
	const bool below_res = p_res_path.compare(0, res.size(), res) == 0;
	return std::string(FILES_DIR) + "/" + (below_res ? p_res_path.substr(res.size()) : p_res_path);
}

} // namespace petrichor::snapshot_io
