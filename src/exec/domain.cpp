#include "exec/domain.h"

#include "exec/function.h"
#include "exec/load.h"
#include "exec/print.h"

#include <algorithm>
#include <atomic>
#include <functional>
#include <string_view>
#include <utility>

namespace petrichor::exec {

namespace {

using namespace k;

const std::string ATTACH = "class.attach";
const std::string READY = "class.ready";
const std::string EXTENDS = "extends.";
const std::string DEFAULT = "default.";
const std::string MEMBER = "member.";
constexpr uint64_t MAX_INSTANCE = 1 << 24; // Slots, to keep an instance of reasonable size.

bool starts_with(const std::string &p_text, const std::string &p_prefix) {
	return p_text.compare(0, p_prefix.size(), p_prefix) == 0;
}

template <typename T>
bool has(const std::vector<T> &p_items, const T &p_item) {
	return std::find(p_items.begin(), p_items.end(), p_item) != p_items.end();
}

bool is_script(const std::string &p_unit) {
	return p_unit != "engine" && p_unit != "library";
}

std::string row_line(const Image &p_image, const Image::Row &p_row) {
	switch (p_row.table) {
		case Image::Row::TYPE:
			return print_type_decl(p_image.artifact(), p_row.index);
		case Image::Row::DECL:
			return print_decl(p_image.artifact(), p_row.index);
		case Image::Row::CONTRACT:
			return print_contract(p_image.artifact(), p_row.index);
		case Image::Row::STORAGE:
			return p_image.storage_text(p_row.index);
	}
	return "";
}

const Image::Row *row_of(const Image &p_image, const std::string &p_name, Image::Row::Table p_table) {
	const auto found = p_image.rows.find(p_name);
	if (found == p_image.rows.end()) {
		return nullptr;
	}
	const auto row = std::find_if(found->second.begin(), found->second.end(), [&](const Image::Row &r) { return r.table == p_table; });
	return row == found->second.end() ? nullptr : &*row;
}

const Contract *contract_named(const Image &p_image, const std::string &p_name) {
	const Image::Row *row = row_of(p_image, p_name, Image::Row::CONTRACT);
	return row ? &p_image.program().contracts[row->index] : nullptr;
}

// The type of a class or interface by itself: of an Unowned or a borrow of it, that of the object.
TyId object_type(const Image &p_image, TyId p_type) {
	const std::vector<TyNode> &types = p_image.program().types;
	if (p_type < types.size() && types[p_type].kind() == TyNode::BORROW) {
		p_type = types[p_type].as<TyNode::Borrow>().a;
	}
	const TyNode::Named *n = p_type < types.size() ? types[p_type].if_is<TyNode::Named>() : nullptr;
	return n && n->args.size() == 1 && p_image.str(n->name) == "Unowned" ? n->args[0] : p_type;
}

bool takes_context(const Contract &p_contract, ExecCtx p_context) {
	return has(p_contract.ctxs, p_context);
}

} // namespace

// Takes files from their bytes to groups of a domain, which stays locked meanwhile.
class Linker {
	struct Node {
		std::unique_ptr<Image> image; // Null where the domain has the program (`linked`).
		bool linked = false;
		Domain::Bytes bytes;
		std::vector<uint8_t> lines;
		std::vector<std::string> needs; // The paths of the scripts that it takes rows from.
		std::unique_ptr<Loading> loading;
		bool failed = false;
		LoadError error{};
		// Tarjan's algorithm.
		uint32_t number = 0, low = 0;
		bool waits = false;
	};

	Domain &domain;
	std::map<std::string, Node> nodes;
	std::vector<std::shared_ptr<const Group>> made; // Those that it needs and has, until the caller has what it asked for.
	LoadError error{}; // Of the group that is linked, and which of its files has it.
	const Image *wrong = nullptr;

	bool fail(const Image &p_image, LoadError::Kind p_kind, const std::string &p_detail) {
		error = { p_kind, p_detail };
		wrong = &p_image;
		return false;
	}

	// Files --------------------------------------------------------------

	static bool lose(Node &r_node, LoadError::Kind p_kind, const std::string &p_detail) {
		r_node.failed = true;
		r_node.error = { p_kind, p_detail };
		return false;
	}

	// The program of the bytes, with what it needs. `p_alone`: other files are not at hand.
	bool decode(Node &r_node, const std::string &p_path, const uint8_t *p_data, size_t p_size, bool p_alone, bool p_require_admission) {
		r_node.image = std::make_unique<Image>();
		Image &image = *r_node.image;
		std::string why;
		if (!k::decode(p_data, p_size, image.source, why)) {
			return lose(r_node, LoadError::CORRUPT, why);
		}
		const Header &h = image.source.header;
		const uint64_t vouched = h.admitted_hash == h.body_hash ? h.checker_id : 0;
		if (p_require_admission && vouched != CHECKER_ID && (p_alone || vouched != PARTS_ID)) {
			return lose(r_node, LoadError::NOT_ADMITTED, vouched == PARTS_ID ? "it is a part of a program, and runs only with the other parts" : "no checker of this build admitted the program");
		}
		const Program &p = image.program();
		image.file = p.home ? image.str(p.home->path) : p_path;
		if (!p_alone && (!p.home || image.file != p_path)) {
			return lose(r_node, LoadError::UNLINKED, p.home ? "the artifact is that of " + image.file : "the artifact does not say which script it is of");
		}
		for (const UnitRef &u : p.units) {
			const std::string &unit = image.str(u.name);
			if (!is_script(unit)) {
				continue;
			}
			if (p_alone || unit == p_path) {
				return lose(r_node, LoadError::UNLINKED, p_alone ? "it takes rows of " + unit + ", and is loaded by itself" : "it takes rows of itself");
			}
			if (!has(r_node.needs, unit)) {
				r_node.needs.push_back(unit);
			}
			for (Str name : u.names) {
				if (!image.foreign.try_emplace(image.str(name), unit).second) {
					return lose(r_node, LoadError::MALFORMED, "it takes " + image.str(name) + " twice");
				}
			}
		}
		return true;
	}

	// Reads the script and all that it needs. What the domain has of a script stands for its file only
	// while that is the one it was read from. The objects that are there keep the program that they
	// have, and nobody else gets it once the file is gone, is admitted no more, or is another.
	void gather(const std::string &p_path) {
		std::vector<std::string> open{ p_path };
		while (!open.empty()) {
			const std::string path = std::move(open.back());
			open.pop_back();
			const auto [at, added] = nodes.try_emplace(path);
			if (!added) {
				continue;
			}
			Node &node = at->second;
			UnitFile file;
			if (std::string why; !domain.read || !domain.read(path, file, why)) {
				lose(node, LoadError::UNLINKED, why);
				continue;
			}
			node.bytes = bytes_of(file.artifact);
			const Opened of = opened(path);
			if (of.image) {
				made.push_back(of.group);
			}
			if (of.image && of.bytes == node.bytes) {
				node.linked = true;
				for (const auto &[need, image] : of.image->needs) {
					node.needs.push_back(need);
				}
			} else {
				node.lines = std::move(file.lines);
				if (!decode(node, path, file.artifact.data(), file.artifact.size(), false, true)) {
					continue;
				}
				if (of.image) {
					// The class of an object that is there stays what it is.
					lose(node, LoadError::UNLINKED, "its artifact has changed while the game uses it, which takes a new start");
					continue;
				}
			}
			open.insert(open.end(), node.needs.begin(), node.needs.end());
		}
	}

	static Domain::Bytes bytes_of(const std::vector<uint8_t> &p_file) {
		return { p_file.size(), std::hash<std::string_view>()({ reinterpret_cast<const char *>(p_file.data()), p_file.size() }) };
	}

	struct Opened {
		std::shared_ptr<const Group> group;
		const Image *image = nullptr;
		Domain::Bytes bytes;
	};

	// The program of a script that the domain has, or null.
	Opened opened(const std::string &p_path) const {
		const auto found = domain.units.find(p_path);
		if (found == domain.units.end()) {
			return {};
		}
		std::shared_ptr<const Group> group = found->second.group.lock();
		const Image *image = group ? found->second.image : nullptr;
		return { std::move(group), image, found->second.bytes };
	}

	// Links the scripts from those that need no other on, each circle of them at once.
	void link_all() {
		uint32_t count = 0;
		std::vector<std::string> waiting;
		struct Open {
			std::string path;
			size_t next = 0;
		};
		for (auto &[root, first] : nodes) {
			if (first.number) {
				continue;
			}
			std::vector<Open> open;
			const auto start = [&](const std::string &p_path) {
				Node &node = nodes.at(p_path);
				node.number = node.low = ++count;
				node.waits = true;
				waiting.push_back(p_path);
				open.push_back({ p_path });
			};
			start(root);
			while (!open.empty()) {
				Open &o = open.back();
				Node &node = nodes.at(o.path);
				if (o.next < node.needs.size()) {
					const auto need = nodes.find(node.needs[o.next]);
					if (need == nodes.end()) {
						o.next++; // This one does not load, so nobody looked for what it needs.
					} else if (!need->second.number) {
						start(need->first); // And looks at it again after that.
					} else {
						if (need->second.waits) {
							node.low = std::min(node.low, need->second.low);
						}
						o.next++;
					}
					continue;
				}
				const std::string path = o.path;
				open.pop_back();
				if (node.low != node.number) {
					continue;
				}
				const auto from = std::find(waiting.begin(), waiting.end(), path);
				const std::vector<std::string> circle(from, waiting.end());
				waiting.erase(from, waiting.end());
				for (const std::string &one : circle) {
					nodes.at(one).waits = false;
				}
				finish(circle);
			}
		}
	}

	// Links the scripts, or says of each why it is not.
	void finish(const std::vector<std::string> &p_paths) {
		const std::string *cause = nullptr;
		for (const std::string &path : p_paths) {
			const Node &node = nodes.at(path);
			cause = !cause && node.failed ? &path : cause;
			for (const std::string &need : node.needs) {
				const auto of = nodes.find(need);
				cause = !cause && of != nodes.end() && of->second.failed ? &of->first : cause;
			}
		}
		if (!cause) {
			if (nodes.at(p_paths[0]).linked) {
				return; // Then the domain has all of them: they are of one group.
			}
			std::shared_ptr<Group> group = std::make_shared<Group>();
			group->domain = domain.shared_from_this();
			if (link(group, p_paths)) {
				made.push_back(std::move(group));
				return;
			}
			for (const std::string &path : p_paths) {
				Node &node = nodes.at(path);
				if (wrong == nullptr || wrong->file == path || p_paths.size() == 1) {
					lose(node, error.kind, error.detail);
					cause = &path;
				}
			}
		}
		const LoadError why = nodes.at(*cause).error;
		for (const std::string &path : p_paths) {
			if (Node &node = nodes.at(path); !node.failed) {
				lose(node, LoadError::UNLINKED, "it needs " + *cause + ", which does not load: " + why.detail);
			}
		}
	}

	// A group --------------------------------------------------------------

	bool link(const std::shared_ptr<Group> &p_group, const std::vector<std::string> &p_paths) {
		std::vector<Node *> group;
		for (const std::string &path : p_paths) {
			Node &node = nodes.at(path);
			Image &image = *node.image;
			image.group = p_group.get();
			image.held_by = p_group;
			image.class_of = domain.host.class_of();
			image.binding_ended = domain.host.binding_ended();
			p_group->images.push_back(std::move(node.image));
			group.push_back(&node);
			domain.units[path] = { p_group, &image, node.bytes };
		}
		for (size_t i = 0; i < group.size(); i++) {
			Image &image = *p_group->images[i];
			for (const std::string &need : group[i]->needs) {
				const Opened of = opened(need);
				image.needs[need] = of.image;
				if (of.group != p_group && !has(p_group->needs, of.group)) {
					p_group->needs.push_back(of.group);
				}
			}
			if (!name_rows(image)) {
				return unlink(p_paths);
			}
		}
		const auto each = [&](const auto &p_step) {
			return std::all_of(p_group->images.begin(), p_group->images.end(), [&](const std::unique_ptr<Image> &p_image) { return p_step(*p_image); });
		};
		std::vector<Class *> classes;
		bool ok = each([&](Image &r_image) { return compare(r_image); });
		ok = ok && each([&](Image &r_image) { return declare(p_group, r_image); });
		ok = ok && each([&](Image &r_image) { return take_classes(r_image); });
		ok = ok && settle(*p_group, classes);
		for (size_t i = 0; ok && i < group.size(); i++) {
			Image &image = *p_group->images[i];
			group[i]->loading = start_loading(image, domain.host, domain.slot_names, group[i]->lines, error);
			ok = group[i]->loading->layout() || blame(image);
		}
		for (Class *cls : classes) {
			ok = ok && fill(*cls);
		}
		for (size_t i = 0; ok && i < group.size(); i++) {
			ok = group[i]->loading->generate() || blame(*p_group->images[i]);
		}
		if (ok) {
			p_group->binds_functions = std::any_of(p_group->needs.begin(), p_group->needs.end(), [](const std::shared_ptr<const Group> &p_need) { return p_need->binds_functions; }) ||
					std::any_of(p_group->images.begin(), p_group->images.end(), [&](const std::unique_ptr<Image> &p_image) { return domain.host.needs_function_binding(*p_image); });
			if (p_group->binds_functions) {
				for (const std::unique_ptr<Image> &image : p_group->images) {
					for (const std::unique_ptr<FunctionSite> &site : image->functions) {
						domain.host.bind_function(*image, *site);
					}
				}
			} else {
				for (const std::unique_ptr<Image> &image : p_group->images) {
					for (EntryInfo &entry : image->entries) {
						std::vector<EntryRef>().swap(entry.calls);
						std::vector<uint32_t>().swap(entry.asks);
					}
				}
			}
		}
		return ok || unlink(p_paths);
	}

	bool blame(const Image &p_image) {
		wrong = &p_image;
		return false;
	}

	bool unlink(const std::vector<std::string> &p_paths) {
		for (const std::string &path : p_paths) {
			domain.units.erase(path);
		}
		return false;
	}

	// Finds the rows by their names, and gives each script's class and interface that the program
	// names a type, by whose record they are known. Then its types have their forms.
	bool name_rows(Image &r_image) {
		Program &p = r_image.source.program;
		const auto note = [&](Str p_name, Image::Row::Table p_table, size_t p_index) { r_image.rows[r_image.str(p_name)].push_back({ p_table, uint32_t(p_index) }); };
		std::unordered_map<std::string, TyId> named;
		for (TyId t = 0; t < p.types.size(); t++) {
			const TyNode::Named *n = p.types[t].if_is<TyNode::Named>();
			if (n && n->args.empty()) {
				named.try_emplace(r_image.str(n->name), t);
			}
		}
		for (size_t i = 0; i < p.type_decls.size(); i++) {
			const TypeDecl &d = p.type_decls[i];
			const Str name = std::visit([](const auto &x) { return x.name; }, d.v);
			note(name, Image::Row::TYPE, i);
			const TypeDecl::Cls *c = d.if_is<TypeDecl::Cls>();
			if (c ? c->bound : d.kind() == TypeDecl::IFACE) {
				const auto [it, added] = named.try_emplace(r_image.str(name), TyId(p.types.size()));
				if (added) {
					p.types.push_back({ TyNode::Named{ name, {} } });
				}
				r_image.script_types.try_emplace(it->first, it->second);
			}
		}
		for (size_t i = 0; i < p.decls.size(); i++) {
			note(p.decls[i].name, Image::Row::DECL, i);
		}
		for (size_t i = 0; i < p.contracts.size(); i++) {
			note(p.contracts[i].name, Image::Row::CONTRACT, i);
		}
		for (size_t i = 0; i < p.storages.size(); i++) {
			note(p.storages[i].name, Image::Row::STORAGE, i);
		}
		std::string why;
		return make_forms(r_image.source, domain.number, domain.host.records(), r_image.forms, why) || fail(r_image, LoadError::MALFORMED, why);
	}

	// Each row that the program has of another script is the script's own row (spec §8.2.2). Their
	// texts tell, as each program numbers its types for itself.
	bool compare(const Image &p_image) {
		for (const Impl &i : p_image.program().impls) {
			if (p_image.foreign.count(p_image.str(i.owner))) {
				return fail(p_image, LoadError::MALFORMED, "it says what " + p_image.str(i.owner) + " has in " + p_image.str(i.key) + ", which is up to the script of that class");
			}
		}
		for (const auto &[name, path] : p_image.foreign) {
			const Image &owner = *p_image.needs.at(path);
			const auto mine = p_image.rows.find(name);
			const auto theirs = owner.rows.find(name);
			const std::string what = "it takes " + name + " from " + path + ", ";
			if (mine == p_image.rows.end()) {
				return fail(p_image, LoadError::MALFORMED, what + "and does not say what that is");
			}
			if (theirs == owner.rows.end() || owner.foreign.count(name)) {
				return fail(p_image, LoadError::UNLINKED, what + "which does not have it");
			}
			for (const Image::Row &row : mine->second) {
				const std::string line = row_line(p_image, row);
				const bool same = std::any_of(theirs->second.begin(), theirs->second.end(), [&](const Image::Row &r) { return r.table == row.table && row_line(owner, r) == line; });
				if (!same) {
					return fail(p_image, LoadError::UNLINKED, what + "where it is another now than this script was compiled against: " + line);
				}
			}
			const auto type = p_image.script_types.find(name);
			if (type == p_image.script_types.end()) {
				continue;
			}
			// What a declaration tells others beside its rows, such as that a class between two has
			// no method of a name, is in its fingerprint (DeclInfo in lean/CoreK/Syntax.lean).
			if (!row_of(p_image, name, Image::Row::DECL)) {
				return fail(p_image, LoadError::MALFORMED, what + "and does not say by which declaration");
			}
			// Whether its references carry a holding is up to the requests of a program, not to
			// the rows (CoreK.Program.classHolds).
			if (&p_image.record(type->second) != &owner.record(owner.script_types.at(name))) {
				return fail(p_image, LoadError::UNLINKED, what + "and only one of the two scripts counts its references");
			}
		}
		return true;
	}

	// Classes ----------------------------------------------------------------

	// The program's own classes, by their names alone.
	bool declare(const std::shared_ptr<Group> &p_group, Image &r_image) {
		TypeRecords &records = domain.host.records();
		for (const auto &[name, t] : r_image.script_types) {
			const TypeDecl &d = r_image.program().type_decls[row_of(r_image, name, Image::Row::TYPE)->index];
			if (r_image.foreign.count(name) || d.kind() != TypeDecl::CLS) {
				continue;
			}
			const TypeRecord &type = r_image.record(t);
			if (type.kind != ValueKind::BINDING) {
				return fail(r_image, LoadError::UNSUPPORTED, "the executor has no form for " + name);
			}
			const std::lock_guard<std::mutex> lock(records.mutex);
			if (const std::shared_ptr<const Class> other = type.declared.lock()) {
				return fail(r_image, LoadError::UNLINKED, other->image->file + " has a class " + name + " too");
			}
			Class &cls = p_group->classes.emplace_back();
			cls.name = name;
			cls.image = &r_image;
			cls.type = &type;
			r_image.classes[name] = &cls;
			type.declared = std::shared_ptr<const Class>(p_group, &cls);
		}
		return true;
	}

	// Those of the other scripts that it names.
	bool take_classes(Image &r_image) {
		for (const auto &[name, path] : r_image.foreign) {
			if (const Class *cls = r_image.script_types.count(name) ? r_image.needs.at(path)->find_class(name) : nullptr) {
				r_image.classes[name] = cls;
			}
		}
		if (const std::optional<Home> &home = r_image.program().home) {
			const std::string &root = r_image.str(home->root);
			const Class *cls = r_image.find_class(root);
			return (cls && cls->image == &r_image) || fail(r_image, LoadError::MALFORMED, "it has no class " + root + ", which it says is that of the file");
		}
		return true;
	}

	// What each class has from its declaration, the bases first. `r_order` gets them so.
	bool settle(Group &r_group, std::vector<Class *> &r_order) {
		std::unordered_map<const Class *, Class *> left;
		for (Class &cls : r_group.classes) {
			left[&cls] = &cls;
		}
		for (Class &first : r_group.classes) {
			// Up to a base that has it, and back down.
			std::vector<Class *> chain;
			for (Class *cls = &first; cls;) {
				const auto at = left.find(cls);
				if (at == left.end()) {
					if (has(chain, cls)) {
						return fail(*cls->image, LoadError::MALFORMED, cls->name + " extends itself");
					}
					break;
				}
				left.erase(at);
				chain.push_back(cls);
				if (!find_base(*cls)) {
					return false;
				}
				// One of another group is const, and has it.
				cls = cls->base && cls->base->image->group == &r_group ? const_cast<Class *>(cls->base) : nullptr;
			}
			for (; !chain.empty(); chain.pop_back()) {
				if (!complete(*chain.back())) {
					return false;
				}
				r_order.push_back(chain.back());
			}
		}
		return true;
	}

	bool find_base(Class &r_class) {
		const Image &image = *r_class.image;
		const TypeDecl::Cls &d = image.program().type_decls[row_of(image, r_class.name, Image::Row::TYPE)->index].as<TypeDecl::Cls>();
		const std::string base = d.base ? image.str(*d.base) : "RefCounted";
		r_class.base = image.find_class(base);
		if (!r_class.base) {
			r_class.engine = base;
			return !image.script_types.count(base) || fail(image, LoadError::MALFORMED, r_class.name + " extends " + base + ", which is no class");
		}
		return true;
	}

	bool complete(Class &r_class) {
		const Image &image = *r_class.image;
		const Program &p = image.program();
		if (const Class *base = r_class.base) {
			r_class.engine = base->engine;
			r_class.lineage = base->lineage;
			r_class.above = base->above;
			r_class.open = base->open;
			r_class.slots = base->slots;
			r_class.required = base->required;
		}
		r_class.lineage.push_back(&r_class);
		// The class and its interfaces, with those that they extend. All of them have rows here.
		std::vector<std::string> names{ r_class.name };
		for (size_t i = 0; i < names.size(); i++) {
			const auto type = image.script_types.find(names[i]);
			if (type == image.script_types.end()) {
				return fail(image, LoadError::MALFORMED, r_class.name + " has the interface " + names[i] + ", of which there is no declaration");
			}
			const TypeRecord *record = &image.record(type->second);
			if (!has(r_class.above, record)) {
				r_class.above.push_back(record);
				open_slots(names[i], image, r_class.open);
			}
			const TypeDecl &d = p.type_decls[row_of(image, names[i], Image::Row::TYPE)->index];
			const TypeDecl::Iface *extended = d.if_is<TypeDecl::Iface>();
			const TypeDecl::Cls *declared = d.if_is<TypeDecl::Cls>();
			if (i == 0 ? !declared : !extended) {
				return fail(image, LoadError::MALFORMED, r_class.name + " has the interface " + names[i] + ", which is none");
			}
			for (TyId t : extended ? extended->parents : declared->ifaces) {
				const TyNode::Named *n = t < p.types.size() ? p.types[t].if_is<TyNode::Named>() : nullptr;
				const std::string name = n ? image.str(n->name) : image.type_text(t);
				if (!has(names, name)) {
					names.push_back(name);
				}
			}
		}
		// The members in the order of the program, behind those of the base.
		uint64_t at = r_class.slots;
		const std::string prefix = MEMBER + r_class.name + ".";
		for (const Storage &st : p.storages) {
			const std::string &name = image.str(st.name);
			if (!starts_with(name, prefix) || name.find('.', prefix.size()) != std::string::npos) {
				continue;
			}
			const TypeRecord *state = image.form(st.content).stored;
			if (!state) {
				return fail(image, LoadError::UNSUPPORTED, name + " holds a type the executor has no form for");
			}
			r_class.members.push_back({ name.substr(prefix.size()), { state }, uint32_t(at) });
			at += state->width;
			if (at > MAX_INSTANCE) {
				return fail(image, LoadError::UNSUPPORTED, r_class.name + " has too many members");
			}
		}
		r_class.slots = uint32_t(at);
		for (const HostProperty &x : p.properties) {
			if (image.str(x.owner) == r_class.name) {
				r_class.properties.push_back(&x);
			}
		}
		for (const HostSignal &x : p.signals) {
			if (image.str(x.owner) == r_class.name) {
				r_class.signals.push_back(&x);
			}
		}
		for (const HostRpc &x : p.rpcs) {
			if (image.str(x.owner) == r_class.name) {
				r_class.rpcs.push_back(&x);
			}
		}
		if (const Image::Row *decl = row_of(image, r_class.name, Image::Row::DECL)) {
			// All members are there now, and keep their addresses.
			for (const auto &[name, loc] : p.decls[decl->index].required) {
				const Member *member = member_of(r_class, image.str(name));
				if (!member) {
					return fail(image, LoadError::MALFORMED, r_class.name + " requires " + image.str(name) + ", which is no member of it or of a base");
				}
				// A base has said so of its own.
				if (const auto own = std::find_if(r_class.members.begin(), r_class.members.end(), [&](const Member &m) { return &m == member; }); own != r_class.members.end()) {
					own->loc = &loc;
				}
				if (!has(r_class.required, member)) {
					r_class.required.push_back(member);
				}
			}
		}
		return true;
	}

	// The member that the storage family is, of the class or of a base in whichever file, or null.
	static const Member *member_of(const Class &p_class, const std::string &p_storage) {
		for (const Class *cls = &p_class; cls; cls = cls->base) {
			const std::string prefix = MEMBER + cls->name + ".";
			for (const Member &m : cls->members) {
				if (prefix + m.name == p_storage) {
					return &m;
				}
			}
		}
		return nullptr;
	}

	// Adds the slots through which the class or interface is seen, from the program that has it.
	void open_slots(const std::string &p_name, const Image &p_image, std::vector<const std::string *> &r_open) {
		const Image &owner = p_image.owner(p_name);
		const TypeRecord *type = &owner.record(owner.script_types.at(p_name));
		for (const Contract &c : owner.program().contracts) {
			if (c.slot && c.type_params.empty() && c.inputs.size() >= 2 && !owner.foreign.count(owner.str(c.name)) && &owner.record(object_type(owner, c.inputs[1])) == type) {
				r_open.push_back(&*domain.slot_names.insert(owner.str(c.name)).first);
			}
		}
	}

	// What the class has in its slots and for the host, from its rows and those of its base.
	bool fill(Class &r_class) {
		const Image &image = *r_class.image;
		const Program &p = image.program();
		if (r_class.base) {
			r_class.dispatch = r_class.base->dispatch;
			r_class.functions = r_class.base->functions;
			r_class.ready = r_class.base->ready;
		}
		std::vector<const std::string *> filled;
		for (const Impl &i : p.impls) {
			if (image.str(i.owner) != r_class.name) {
				continue;
			}
			const std::string &key = image.str(i.key), &name = image.str(i.entry);
			const std::string line = "impl " + r_class.name + ": " + key + " = " + name;
			const EntryRef entry = image.find(name);
			if (!entry) {
				return fail(image, LoadError::UNLINKED, line + ": there is no such entry");
			}
			if (starts_with(key, DEFAULT)) {
				const EntryInfo &info = entry.info();
				if (info.final || !takes_context(*info.contract, ExecCtx::SYNC) || info.params.size() != 1 || !info.params[0]->is_context() || info.outputs.size() != 1) {
					return fail(image, LoadError::MALFORMED, line + ": expected a sync entry (Ctx) -> (T)");
				}
				r_class.defaults.emplace(key.substr(DEFAULT.size()), entry);
				continue;
			}
			if (key == ATTACH || key == READY || starts_with(key, EXTENDS)) {
				if (!for_host(r_class, entry)) {
					return false;
				}
				if (key == ATTACH) {
					r_class.attach = entry;
				} else if (key == READY) {
					if (entry.info().params.size() != 2) {
						return fail(image, LoadError::MALFORMED, line + ": it takes arguments, and the host has none for it");
					}
					r_class.ready = entry;
				} else {
					r_class.host.push_back({ key.substr(EXTENDS.size()), entry });
				}
				continue;
			}
			const Contract *slot = contract_named(image, key);
			const auto open = std::find_if(r_class.open.begin(), r_class.open.end(), [&](const std::string *p_slot) { return *p_slot == key; });
			if (!slot || !slot->slot || open == r_class.open.end()) {
				return fail(image, LoadError::MALFORMED, line + ": that is no slot of the class");
			}
			if (std::string why; !stands(image, *slot, entry, why)) {
				return fail(image, LoadError::MALFORMED, line + ": " + why);
			}
			r_class.dispatch[*open] = entry;
			filled.push_back(*open);
		}
		for (const std::string *slot : filled) {
			// The last class above that declares the method has a slot of its own for it.
			const size_t method = slot->find(".self.");
			EntryRef function = r_class.dispatch[slot];
			for (auto cls = r_class.lineage.rbegin(); method != std::string::npos && cls != r_class.lineage.rend(); ++cls) {
				const std::string own = (*cls)->name + slot->substr(method);
				const auto found = std::find_if(r_class.open.begin(), r_class.open.end(), [&](const std::string *p_slot) { return *p_slot == own; });
				if (found != r_class.open.end() && r_class.dispatch.count(*found)) {
					function = r_class.dispatch[*found];
					break;
				}
			}
			if (function == r_class.dispatch[slot]) {
				r_class.functions.erase(slot);
			} else {
				r_class.functions[slot] = function;
			}
		}
		const Image::Row *row = row_of(image, r_class.name, Image::Row::DECL);
		if (!row && p.home) {
			return fail(image, LoadError::MALFORMED, "it does not say whether " + r_class.name + " is abstract");
		}
		if (!row && !r_class.attach && r_class.host.empty() && !by_names(r_class)) {
			return false;
		}
		for (const auto &[slot, entry] : r_class.dispatch) {
			const Image &of = *entry.image;
			const TypeRecord &receiver = of.record(object_type(of, entry.info().contract->inputs[1]));
			if (!r_class.derives(receiver) || (r_class.type->holds && !receiver.holds)) {
				return fail(image, LoadError::MALFORMED, r_class.name + ": " + entry.info().name + " in the slot " + *slot + " takes no object of the class");
			}
		}
		const auto empty = std::find_if(r_class.open.begin(), r_class.open.end(), [&](const std::string *p_slot) { return !r_class.dispatch.count(p_slot); });
		r_class.can_instantiate = empty == r_class.open.end() && (!row || p.decls[row->index].form == DeclForm::CONCRETE);
		if (row && p.decls[row->index].form == DeclForm::CONCRETE && (!r_class.can_instantiate || !r_class.attach)) {
			return fail(image, LoadError::MALFORMED, r_class.name + " is not abstract, and has nothing in the slot " + (empty == r_class.open.end() ? ATTACH : **empty));
		}
		return true;
	}

	// Of a program without declarations, such as one that a test writes by hand, what the entries
	// are called says what they are for (lean/Front/Naming.lean).
	bool by_names(Class &r_class) {
		const Image &image = *r_class.image;
		const std::string attach = r_class.name + "." + ATTACH, extends = r_class.name + "." + EXTENDS;
		for (uint32_t i = 0; i < image.entries.size(); i++) {
			const std::string &name = image.entries[i].name;
			const EntryRef entry{ &image, i };
			if (name != attach && !starts_with(name, extends)) {
				continue;
			}
			if (!for_host(r_class, entry)) {
				return false;
			}
			if (name == attach) {
				r_class.attach = entry;
			} else {
				r_class.host.push_back({ name.substr(extends.size()), entry });
			}
		}
		return true;
	}

	// The host enters it with sync(i), an object of the class and the arguments.
	bool for_host(const Class &p_class, const EntryRef &p_entry) {
		const EntryInfo &info = p_entry.info();
		const Image &of = *p_entry.image;
		const std::vector<TyId> &inputs = info.contract->inputs;
		bool fits = takes_context(*info.contract, ExecCtx::SYNC) && inputs.size() >= 2 && of.record(inputs[0]).is_context() && &of.record(object_type(of, inputs[1])) == p_class.type;
		// The host fills the parameters by their types.
		for (size_t i = 1; fits && i < inputs.size(); i++) {
			fits = info.params[i] == &of.record(inputs[i]);
		}
		if (!fits) {
			return fail(*p_class.image, LoadError::MALFORMED, info.name + " is no entry for the host: (Ctx, " + p_class.name + " or an Unowned of it, ...) with the context sync");
		}
		return takes_arguments(of, inputs, 2) || fail(*p_class.image, LoadError::MALFORMED, info.name + " takes the arguments of the host neither one by one nor together, with a case A<j> for each number j of them");
	}

	// Whether a call by the slot's contract is one by the entry's, but for the class of the receiver
	// (CoreK.Program.stands). The types are compared by their texts, as they can be of two programs.
	static bool stands(const Image &p_image, const Contract &p_slot, const EntryRef &p_entry, std::string &r_why) {
		const Contract &c = *p_entry.info().contract;
		const Image &of = *p_entry.image;
		const auto same = [&](TyId a, TyId b) { return p_image.type_text(a) == of.type_text(b) && &p_image.record(a) == &of.record(b); };
		const auto all = [&](const std::vector<TyId> &a, const std::vector<TyId> &b, size_t p_but) {
			bool equal = a.size() == b.size();
			for (size_t i = 0; equal && i < a.size(); i++) {
				equal = i == p_but || same(a[i], b[i]);
			}
			return equal;
		};
		if (c.final || c.slot || !c.type_params.empty()) {
			r_why = "no call enters it";
		} else if (!all(p_slot.inputs, c.inputs, 1) || !all(p_slot.outputs, c.outputs, c.outputs.size()) || of.record(c.inputs[1]).kind != ValueKind::BINDING || of.record(c.inputs[1]).holds) {
			r_why = "it takes or gives other values than the slot";
		} else if (!std::all_of(p_slot.ctxs.begin(), p_slot.ctxs.end(), [&](ExecCtx x) { return takes_context(c, x); })) {
			r_why = "it does not run in each context that the slot is called in";
		} else if (!std::all_of(c.exits.begin(), c.exits.end(), [&](const ExitSpec &x) { return std::any_of(p_slot.exits.begin(), p_slot.exits.end(), [&](const ExitSpec &y) { return x.kind == y.kind; }); })) {
			r_why = "it ends in a way that the slot does not have";
		} else if (c.delta.value_or(false) && !p_slot.delta.value_or(false)) {
			r_why = "it counts a layer of calls, and the slot none";
		}
		return r_why.empty();
	}

public:
	explicit Linker(Domain &p_domain) :
			domain(p_domain) {}

	std::shared_ptr<const Image> open(const std::string &p_path, LoadError &r_error) {
		gather(p_path);
		return linked(p_path, r_error);
	}

	std::shared_ptr<const Image> open_alone(const uint8_t *p_data, size_t p_size, const std::vector<uint8_t> &p_lines, const std::string &p_path, bool p_require_admission, LoadError &r_error) {
		Node &node = nodes[p_path];
		node.lines = p_lines;
		decode(node, p_path, p_data, p_size, true, p_require_admission);
		return linked(p_path, r_error);
	}

private:
	std::shared_ptr<const Image> linked(const std::string &p_path, LoadError &r_error) {
		link_all();
		if (const Node &node = nodes.at(p_path); node.failed) {
			r_error = node.error;
			return nullptr;
		}
		return opened(p_path).image->hold();
	}
};

void CellLayout::store(Slot *r_cell, const Slot *p_value) const {
	if (p_value) {
		std::copy_n(p_value, content().width, r_cell);
	}
	state->mark(state->cases[p_value ? 1 : 0], r_cell);
}

bool CellLayout::read(const Slot *p_cell, Slot *r_out) const {
	if (!present(p_cell)) {
		return false;
	}
	std::copy_n(p_cell, content().width, r_out);
	return true;
}

bool CellLayout::swap(Slot *r_cell, const Slot *p_value, Slot *r_old) const {
	const bool full = read(r_cell, r_old);
	store(r_cell, p_value);
	return full;
}

void CellLayout::release(Slot *r_cell) const {
	const TypeRecord &type = content();
	if (type.drop && present(r_cell)) {
		// Marking Empty may overwrite the very id that has to be released.
		// Move it out first. A callback from drop already sees the empty cell.
		std::vector<Slot> old(r_cell, r_cell + type.width);
		store(r_cell, nullptr);
		type.drop(type, old.data());
	}
}

void Class::init_members(Slot *r_members) const {
	for (const Class *cls = this; cls; cls = cls->base) {
		for (const Member &m : cls->members) {
			m.layout.store(r_members + m.offset, nullptr);
		}
	}
}

bool Class::derives(const TypeRecord &p_type) const {
	return has(above, &p_type);
}

std::shared_ptr<const Class> class_of(TypeRecords &p_records, const TypeRecord &p_type) {
	const std::lock_guard<std::mutex> lock(p_records.mutex);
	return p_type.declared.lock();
}

Image::Image() = default;
Image::~Image() = default;

std::shared_ptr<const Image> Image::hold() const {
	return { held_by.lock(), this };
}

const Class *Image::file_class(std::string &r_why) const {
	if (source.program.home) {
		return find_class(str(source.program.home->root));
	}
	// The classes inside of the one of the file have names that begin with its own.
	const Class *top = nullptr;
	for (const auto &[name, cls] : classes) {
		top = cls->image == this && (!top || name.size() < top->name.size()) ? cls : top;
	}
	if (!top) {
		r_why = "it declares no class script.<Name>";
		return nullptr;
	}
	for (const auto &[name, cls] : classes) {
		if (cls->image == this && cls != top && !starts_with(name, top->name + ".")) {
			r_why = "it has the classes " + top->name + " and " + name + ", and a file has one";
			return nullptr;
		}
	}
	return top;
}

std::shared_ptr<Domain> Domain::make(Host &p_host, Read p_read) {
	static std::atomic<uint32_t> last{ 0 };
	return std::shared_ptr<Domain>(new Domain(p_host, std::move(p_read), ++last));
}

std::shared_ptr<const Image> Domain::open(const std::string &p_path, LoadError &r_error) {
	// The linker goes after the lock. It can have the last hold of a program that another thread
	// lets go of, whose static variables then release what they hold.
	Linker linker(*this);
	const std::lock_guard<std::mutex> lock(mutex);
	return linker.open(p_path, r_error);
}

std::shared_ptr<const Image> Domain::open_alone(const uint8_t *p_data, size_t p_size, const std::vector<uint8_t> &p_lines, const std::string &p_path, bool p_require_admission, LoadError &r_error) {
	Linker linker(*this);
	const std::lock_guard<std::mutex> lock(mutex);
	return linker.open_alone(p_data, p_size, p_lines, p_path, p_require_admission, r_error);
}

std::shared_ptr<const Image> load(const uint8_t *p_data, size_t p_size, Host &p_host, bool p_require_admission, LoadError &r_error, const std::vector<uint8_t> &p_lines, const std::string &p_path) {
	return Domain::make(p_host, nullptr)->open_alone(p_data, p_size, p_lines, p_path, p_require_admission, r_error);
}

} // namespace petrichor::exec
