#include "doctest.h"
#include "exec/domain.h"
#include "fixtures.h"
#include "ops/ops.h"

#include <algorithm>
#include <cstring>
#include <functional>
#include <initializer_list>
#include <map>
#include <memory>
#include <string>
#include <vector>

// Scripts in files of their own (exec/domain.h): what one takes from another, and which file a
// program stands for. Lean has admitted the whole.k of each folder of tests/exec/k/parts, and
// found that the files beside it are its parts (tests/exec/parts.lean).

namespace {

using namespace petrichor;
using namespace petrichor::exec;
using petrichor::exec::Slot;

// Objects of the scripts' classes by their bindings, each with its members.
class ObjectHost : public Host {
	struct Site {
		ObjectHost *host;
		const Class *cls;
		const Member *member;
	};
	std::vector<std::unique_ptr<Site>> sites;
	static inline ObjectHost *current = nullptr;

	static Slot *cell(const Site &p_site, const Slot *p_reference) {
		const auto found = p_site.host->objects.find(p_reference[1]);
		REQUIRE(found != p_site.host->objects.end());
		REQUIRE(found->second.cls->extends(*p_site.cls));
		return found->second.members.data() + p_site.member->offset;
	}

	static bool load(Thread &, void *p_site, const Slot *p_reference, Slot *r_out) {
		const Site &site = *static_cast<const Site *>(p_site);
		if (site.host->on_load) {
			site.host->on_load();
		}
		return site.member->layout.read(cell(site, p_reference), r_out);
	}

	static bool swap(Thread &, void *p_site, const Slot *p_reference, const Slot *p_new, Slot *r_out) {
		const Site &site = *static_cast<const Site *>(p_site);
		return site.member->layout.swap(cell(site, p_reference), p_new, r_out);
	}

	static bool live(Thread &, void *, const Slot *p_reference, Slot *r_out) {
		r_out[0] = current->objects.count(p_reference[1]);
		return true;
	}

public:
	struct Object {
		const Class *cls;
		std::vector<Slot> members;
	};
	std::map<Slot, Object> objects;
	std::function<void()> on_load;

	ObjectHost() { current = this; }

	bool bind_storage(const Image &p_image, uint32_t p_storage, const Types &, StorageFns &r_fns, std::string &r_error) override {
		const std::string name = p_image.str(p_image.program().storages[p_storage].name);
		if (name.rfind("rt.binding_live.", 0) == 0) {
			r_fns = { live, live, nullptr, nullptr };
			return true;
		}
		// member.C.m
		const size_t start = name.find('.') + 1, end = name.rfind('.');
		const Class *cls = p_image.find_class(name.substr(start, end - start));
		if (!cls) {
			r_error = "no such class";
			return false;
		}
		const auto member = std::find_if(cls->members.begin(), cls->members.end(), [&](const Member &m) { return m.name == name.substr(end + 1); });
		REQUIRE(member != cls->members.end());
		sites.push_back(std::make_unique<Site>(Site{ this, cls, &*member }));
		r_fns = { load, load, swap, sites.back().get() };
		return true;
	}

	// rt.fail.K, whose Fault has the row of K, and no place yet.
	bool bind_request(const Image &p_image, uint32_t p_request, const Types &, RequestFn &r_fn, std::string &) override {
		const std::optional<k::Str> &fails = p_image.program().requests[p_request].fails;
		const auto fail = [](Thread &, void *p_kind, const Slot *, Slot *r_payload) -> uint32_t {
			r_payload[0] = Slot(uintptr_t(p_kind)) << 32 | NO_SITE;
			return 0;
		};
		r_fn = { fail, fails ? reinterpret_cast<void *>(uintptr_t(ops::find_fault(p_image.str(*fails)) - ops::FAULTS)) : nullptr };
		return bool(fails);
	}

	ClassOf class_of() const override {
		return [](const BindingRef &p_reference) -> std::shared_ptr<const Class> {
			const auto found = current->objects.find(p_reference.binding);
			if (found == current->objects.end()) {
				return nullptr;
			}
			const Class *cls = found->second.cls;
			return { cls->image->hold(), cls };
		};
	}

	// An object with the binding, after its class's attach.
	void make(Slot p_binding, const Class &p_class) {
		objects[p_binding] = { &p_class, std::vector<Slot>(p_class.slots) };
		p_class.init_members(objects[p_binding].members.data());
		const Slot args[] = { 0, 0, p_binding, p_binding };
		REQUIRE(bool(p_class.attach));
		const Outcome out = run_sync(this_thread(), *p_class.attach.image, p_class.attach.entry, args);
		REQUIRE(out.status == Outcome::DONE);
		CHECK(out.exit == k::ExitKind::OK);
	}
};

std::vector<uint8_t> bytes_of(const std::string &p_text) {
	return { p_text.begin(), p_text.end() };
}

std::vector<uint8_t> bytes_of(int64_t p_number) {
	std::vector<uint8_t> out(sizeof(p_number));
	std::memcpy(out.data(), &p_number, sizeof(p_number));
	return out;
}

// The artifact that another build of the file gives, where `p_new` stands for `p_old`, which it has
// once. They are a first value or the print of a declaration, by which CoreK.check goes nowhere, so
// what vouches for the one vouches for the other.
std::vector<uint8_t> rebuilt(std::vector<uint8_t> p_file, const std::vector<uint8_t> &p_old, const std::vector<uint8_t> &p_new) {
	const auto at = std::search(p_file.begin(), p_file.end(), p_old.begin(), p_old.end());
	REQUIRE(at != p_file.end());
	REQUIRE((std::search(at + 1, p_file.end(), p_old.begin(), p_old.end()) == p_file.end()));
	REQUIRE(p_old.size() == p_new.size());
	std::copy(p_new.begin(), p_new.end(), at);
	// The hash of the body, and that of the one that is vouched for (src/exec/format_gen.py).
	const uint64_t hash = k::fnv64(p_file.data() + 4 * k::HEADER_WORDS, p_file.size() - 4 * k::HEADER_WORDS);
	std::memcpy(p_file.data() + 16, &hash, sizeof(hash));
	std::memcpy(p_file.data() + 32, &hash, sizeof(hash));
	return p_file;
}

// The scripts of a folder of tests/exec/k/parts, as their files are in a project.
struct Project {
	ObjectHost host;
	std::map<std::string, std::vector<uint8_t>> files;
	std::shared_ptr<Domain> domain;
	LoadError error{};

	Project(const std::string &p_folder, std::initializer_list<const char *> p_scripts) {
		for (const char *script : p_scripts) {
			const std::string fixture = "exec/k/parts/" + p_folder + "/" + script + ".k";
			const tests::Fixture *f = tests::find_fixture(fixture);
			REQUIRE_MESSAGE(f, fixture);
			files[path(script)].assign(f->artifact, f->artifact + f->size);
		}
		domain = Domain::make(host, [this](const std::string &p_path, UnitFile &r_file, std::string &r_why) {
			const auto found = files.find(p_path);
			if (found == files.end()) {
				r_why = "the build failed";
				return false;
			}
			r_file.artifact = found->second;
			return true;
		});
	}

	static std::string path(const std::string &p_script) { return "res://" + p_script + ".pet"; }

	std::shared_ptr<const Image> open(const char *p_script) {
		error = {};
		return domain->open(path(p_script), error);
	}
	std::shared_ptr<const Image> opened(const char *p_script) {
		const std::shared_ptr<const Image> image = open(p_script);
		REQUIRE_MESSAGE(bool(image), error.detail);
		return image;
	}
};

// Armored extends Fighter. Its `hurt` keeps the hp of before in a member of its own, and gives half
// of the wound to that of Fighter, which takes it from hp.
struct Fight : Project {
	Fight() :
			Project("fighter", { "fighter", "armored" }) {}
};

const Class &class_in(const std::shared_ptr<const Image> &p_image) {
	std::string why;
	const Class *cls = p_image->file_class(why);
	REQUIRE_MESSAGE(cls, why);
	return *cls;
}

Outcome run(const EntryRef &p_entry, const std::vector<Slot> &p_args) {
	REQUIRE(bool(p_entry));
	const Outcome out = run_sync(this_thread(), *p_entry.image, p_entry.entry, p_args.data());
	REQUIRE(out.status == Outcome::DONE);
	CHECK(this_thread().depth == 0);
	return out;
}

// What the entry of Fighter for the host gives for the object and the wound.
Slot hurt(const Class &p_fighter, Slot p_binding, Slot p_wound) {
	REQUIRE(p_fighter.host.size() == 1);
	CHECK(p_fighter.host[0].first == "hurt");
	const Outcome out = run(p_fighter.host[0].second, { 0, 0, p_binding, p_binding, p_wound });
	REQUIRE(out.exit == k::ExitKind::OK);
	return out.values[0];
}

TEST_CASE("A class has the code and the members of the one that it extends in another file") {
	Fight p;
	const std::shared_ptr<const Image> image = p.opened("armored");
	const Class &armored = class_in(image);
	REQUIRE(armored.base);
	const Class &fighter = *armored.base;
	CHECK(fighter.image->path() == "res://fighter.pet");
	CHECK(armored.name == "script.Armored");
	CHECK(armored.engine == "Object");
	CHECK(armored.can_instantiate);
	CHECK(armored.extends(fighter));
	CHECK(!fighter.extends(armored));
	// Calls across files pass the same context, with no holding on its task.
	REQUIRE(bool(fighter.attach));
	REQUIRE(bool(armored.attach));
	const TypeRecord &ctx = *fighter.attach.info().params.front();
	CHECK(&ctx == armored.attach.info().params.front());
	CHECK(ctx.is_context());
	CHECK_FALSE(ctx.holds);
	// These int fields need a separate discriminator. The base comes first.
	CHECK(fighter.slots == 2);
	CHECK(armored.slots == 4);
	CHECK(fighter.required.empty());
	REQUIRE(armored.members.size() == 1);
	CHECK((armored.required == std::vector<const Member *>{ &armored.members[0] }));

	p.host.make(1, fighter);
	p.host.make(2, armored);
	CHECK(p.host.objects[2].members == std::vector<Slot>{ 1000, 1, 0, 0 });
	CHECK(hurt(fighter, 1, 40) == 960);
	// The same entry calls the method of Armored.
	CHECK(hurt(fighter, 2, 40) == 980);
	CHECK(p.host.objects[2].members == std::vector<Slot>{ 980, 1, 1000, 1 });

	// An interface of Fighter's file, whose `hurt` gives int?. Fighter does not have it.
	const EntryRef through = fighter.image->find("script.Fighter.func.through");
	REQUIRE(bool(through));
	CHECK(armored.derives(*through.info().params[1]));
	CHECK(!fighter.derives(*through.info().params[1]));
	CHECK(run(through, { 0, 0, 2, 2, 40 }).values == std::vector<Slot>{ 960, 1 });

	// No object has the binding 3 any more. The error is at the call, in Fighter's file.
	const Outcome ended = run(fighter.host[0].second, { 0, 0, 3, 3, 40 });
	CHECK(ended.exit == k::ExitKind::FAULT);
	REQUIRE(ended.at.place);
	CHECK(ended.at.place->text == "hurt#decl_2");
	CHECK(ended.at.place->image == fighter.image);

	// Whoever opens the file of the base has the same class.
	CHECK(&class_in(p.opened("fighter")) == &fighter);
}

TEST_CASE("Two projects with the same scripts have two classes of each name") {
	Fight a, b;
	const std::shared_ptr<const Image> one = a.opened("armored"), other = b.opened("armored");
	CHECK(class_in(one).type != class_in(other).type);
	CHECK(!class_in(one).derives(*class_in(other).base->type));
}

TEST_CASE("Scripts that call each other are linked together, and go together") {
	Project p("circle", { "player", "enemy" });
	std::shared_ptr<const Image> player = p.opened("player");
	const std::weak_ptr<const Image> enemy = p.opened("enemy");
	CHECK(!enemy.expired());
	// strike calls answer in the other file, which gives one more than armor in the first: 8 / 2 + 1.
	CHECK(run(player->find("script.Player.func.strike"), { 0, 0, 8 }).values == std::vector<Slot>{ 5 });
	player.reset();
	CHECK(enemy.expired());
}

TEST_CASE("A program is given out only while its file and those that it needs are the ones it was read from") {
	Fight p;
	const std::shared_ptr<const Image> image = p.opened("armored");
	const Class &fighter = *class_in(image).base;
	p.host.make(2, class_in(image));
	CHECK((p.opened("armored") == image));
	const std::string path = "res://fighter.pet";
	const std::vector<uint8_t> file = p.files[path];

	const auto refused = [&](LoadError::Kind p_kind, const std::string &p_why) {
		CHECK(!p.open("fighter"));
		CHECK(p.error.kind == p_kind);
		const std::string why = p.error.detail;
		CHECK_MESSAGE(why.find(p_why) != std::string::npos, why);
		CHECK(!p.open("armored"));
		CHECK(p.error.kind == LoadError::UNLINKED);
		CHECK(p.error.detail == "it needs res://fighter.pet, which does not load: " + why);
		CHECK(hurt(fighter, 2, 40) == 980); // The object goes on with what it has.
	};
	SUBCASE("The file is not there") {
		p.files.erase(path);
		refused(LoadError::UNLINKED, "the build failed");
	}
	SUBCASE("The file is cut short") {
		p.files[path].resize(file.size() - 4);
		refused(LoadError::CORRUPT, "");
	}
	SUBCASE("Nothing vouches for it any more") {
		std::fill_n(p.files[path].begin() + 24, 16, uint8_t(0));
		refused(LoadError::NOT_ADMITTED, "no checker of this build admitted the program");
	}
	SUBCASE("It has another body") {
		p.files[path] = rebuilt(file, bytes_of(1000), bytes_of(2000));
		refused(LoadError::UNLINKED, "its artifact has changed while the game uses it");
	}
	// Once the old file is back, its program is the one that is there.
	p.files[path] = file;
	CHECK((p.opened("armored") == image));
}

TEST_CASE("A script runs with a later build of its base unless what the base declares is another") {
	Fight p;
	const std::string path = "res://fighter.pet";
	const std::vector<uint8_t> file = p.files[path];
	p.files[path] = rebuilt(file, bytes_of(1000), bytes_of(2000));
	{
		const std::shared_ptr<const Image> image = p.opened("armored");
		p.host.make(2, class_in(image));
		CHECK(hurt(*class_in(image).base, 2, 40) == 1980);
		p.host.objects.clear();
	}
	// Nobody has the programs any more, so another build can take their place.
	p.files[path] = rebuilt(file, bytes_of("fighter-1"), bytes_of("fighter-2"));
	CHECK(bool(p.open("fighter")));
	CHECK(!p.open("armored"));
	CHECK(p.error.kind == LoadError::UNLINKED);
	CHECK_MESSAGE(p.error.detail.find("it takes script.Fighter from res://fighter.pet, where it is another now") != std::string::npos, p.error.detail);
}

TEST_CASE("The part of a program does not run by itself, nor for another file") {
	Fight p;
	const std::vector<uint8_t> &fighter = p.files["res://fighter.pet"], &armored = p.files["res://armored.pet"];
	CHECK(bool(load(fighter.data(), fighter.size(), p.host, true, p.error)));
	CHECK(!load(armored.data(), armored.size(), p.host, true, p.error));
	CHECK(p.error.kind == LoadError::NOT_ADMITTED);
	CHECK(p.error.detail == "it is a part of a program, and runs only with the other parts");
	p.files["res://moved.pet"] = fighter;
	CHECK(!p.open("moved"));
	CHECK(p.error.kind == LoadError::UNLINKED);
	CHECK(p.error.detail == "the artifact is that of res://fighter.pet");
}

TEST_CASE("Code that a call enters by a slot stays until it returns, though nobody else has it") {
	Fight p;
	const std::shared_ptr<const Image> fighter = p.opened("fighter");
	std::shared_ptr<const Image> image = p.opened("armored");
	const std::weak_ptr<const Image> armored = image;
	p.host.make(2, class_in(image));
	// Both methods read hp, that of Armored first.
	std::vector<bool> there;
	p.host.on_load = [&] {
		image.reset();
		there.push_back(!armored.expired());
	};
	CHECK(hurt(class_in(fighter), 2, 40) == 980);
	CHECK((there == std::vector<bool>{ true, true }));
	CHECK(armored.expired());
}

// Again and Plain extend Named, and Later extends Again, each in a file of its own. Named requires
// neither of its members.
TEST_CASE("A derived class can require a base field without changing the base or its siblings") {
	Project p("backing", { "named", "again", "later", "plain" });
	const std::shared_ptr<const Image> one = p.opened("later"), other = p.opened("plain");
	const Class &later = class_in(one), &plain = class_in(other);
	REQUIRE(later.base);
	const Class &again = *later.base;
	REQUIRE(again.base);
	const Class &named = *again.base;
	CHECK(plain.base == &named);
	REQUIRE(named.members.size() == 2);
	REQUIRE(again.members.size() == 1);
	const Member *target = &named.members[0], *spare = &named.members[1], *extra = &again.members[0];
	CHECK(named.required.empty());
	CHECK((again.required == std::vector<const Member *>{ target, extra }));
	// Later requires `target` too, which is there once.
	CHECK((later.required == std::vector<const Member *>{ target, extra, spare }));
	CHECK((plain.required == std::vector<const Member *>{ spare }));
}

TEST_CASE("A class cannot require a member of a class that it does not extend") {
	Project p("backing", { "named", "again", "plain" });
	std::vector<uint8_t> &file = p.files["res://plain.pet"];
	file = rebuilt(file, bytes_of("member.script.Named.spare"), bytes_of("member.script.Again.extra"));
	const std::shared_ptr<const Image> sibling = p.opened("again");
	CHECK(!p.open("plain"));
	CHECK(p.error.kind == LoadError::MALFORMED);
	CHECK(p.error.detail == "script.Plain requires member.script.Again.extra, which is no member of it or of a base");
	CHECK(class_in(sibling).required.size() == 2);
}

} // namespace
