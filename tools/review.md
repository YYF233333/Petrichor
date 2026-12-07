# Reviewing Petrichor

The owner asks for reviews from time to time, often from other vendors' models. This file is the standing brief, and the owner's message adds the scope. Read `AGENTS.md` first.

## How this repository differs

Judge by the principles of `AGENTS.md` rather than by common review taste. Where they differ most:

- **The spec leads.** Code that disagrees with the spec is a code defect. When the rule itself is wrong, the finding is against the spec instead.
- **Code is a liability.** What can go without losing behavior is a finding. Refactoring that removes code is welcome. A fix adds no more than the problem needs.
- **Tests clear a high bar.** A test below it is a finding as much as a bug is. Propose a new test only when it clears the bar.
- **Rarity excuses no crash.** A crash, memory corruption or broken type guarantee on a legal script is a finding, however rare. Only unreasonable input is out, such as thousands of nested levels or bytecode crafted by hand (architecture §6.1). Other defects count by their actual impact. A cheap fix is worth reporting before any script needs it.

These are settled and need evidence they did not weigh to reopen:

- what spec §14 leaves out of the first version or keeps open;
- the alternatives in `docs/design-notes.md`;
- the unfinished work in `BACKLOG.md`;
- optimization that does not also simplify the code (step 9 of architecture §5);
- the constraints in architecture §6.

## Scope

Review what the message names: a commit range, an area, sections of the spec or the whole repository. Without one, review the commits since the latest release tag (`git log $(git describe --tags --abbrev=0)..HEAD`). Implementation goes on while you review, so the scope is a range, not a snapshot. Note the HEAD you start from. Before writing a finding, check that it still holds at the current HEAD.

- Changes:
  - whether the code does what the spec says, including the cases its tests leave out;
  - whether the spec (§14), `docs/design-notes.md`, `docs/engine-facts.md`, the architecture and `BACKLOG.md` changed with it;
  - what it adds that could be less;
  - a shortcut that would show users behavior the final design changes;
  - engine behavior, or a rule the repository already has, that it writes a second time with nothing keeping the two in step.
- The spec:
  - sections that contradict each other;
  - rules that break one of the guarantees in spec §1;
  - rules that real code runs into, shown with that code;
  - `docs/engine-facts.md` against the engine source;
  - its design, judged by `AGENTS.md` (Design) and by these leanings of the owner:
    - a restriction that prevents no wrong meaning and keeps no later design open is a finding;
    - so is a concept users must learn where the compiler could handle it for them;
    - so are special cases that one rule could replace, since rules are a liability like code;
    - implicit behavior needs a reason;
    - rarely used features align with GDScript, but a choice GDScript made to suit its own implementation is no precedent;
    - a diagnostic is judged by its message in a concrete case, against CPython 3.10 and rustc.
- The whole repository:
  - crashes, memory corruption, deadlocks and holes in the type guarantees;
  - code and tests that can go;
  - builds and tests slower than they need to be;
  - documents that describe what the code does not do;
  - the Chinese and English READMEs, or the two getting-started guides, saying different things;
  - language features that no test runs.

A review usually looks at the roadmap too (architecture §5, `BACKLOG.md`). The task is to find what decides whether the project succeeds, and whether the work is going there. Report:

- the items of the current release's list that the range did not move;
- what the README or the roadmap promises that no test or document backs;
- the rules and checks the range added that no real code meets (`AGENTS.md`, Design);
- where the range's commits went instead.

For an item that can wait, say what would block doing it later, and in which step it is done. Do not solve it in the review.

## Proving an area

The message may ask you to prove an area rather than hunt in it, which suits a narrow area with many entry points. Then:

- Split each rule in scope into properties that can be proved one at a time, numbered P1, P2 and on, each quoting the spec. Add the forms the guarantees of spec §1.5 take in the area.
- For each property, give exactly one of:
  - mechanical evidence: a test line that fails when the property breaks, with the cases it leaves out, or a run you made;
  - a proof: every entry point that can affect the property, with the search that shows the list is complete, then for each entry point its steps, each with `path:line`, the line quoted and why it holds;
  - not proved: the step where the argument stops, what must hold there and the smallest run that would settle it.
- A property that fails is a finding like any other, with its run and severity. The table of properties follows the findings.

## Working in the shared tree

Review the shared working tree itself, with no worktree, clone or branch. A fork falls behind faster than a review takes. Write only your findings file.

- While an implementer is working, only read; assume one is unless the message says otherwise.
  - Run no builds or tests, and change no files and no git state.
  - Use git only for `log`, `show`, `diff` and `blame`.
  - A reproduction can still run in a copy of `tests/engine/project`, with its `bin/` and `.godot/` outside the repository. `<godot>` below is a Godot 4.7 editor binary.
  - `<godot> --headless -e --path <copy> -- --petrichor-build` compiles every script and prints the diagnostics.
  - `<godot> --headless --path <copy> <scene>` runs a scene. Run it under a timeout, since a script error can keep it from quitting.
- With no implementer, build and run the tests in the tree, with the commands in `scons -h` and the test scripts' docstrings.
- Check engine facts against the Godot source at the commit pinned in `docs/engine-facts.md`, never from memory.

## The findings file

Name it `review-<model>-<YYYY-MM-DD>.md` in the repository root. Write it in Chinese, with identifiers and paths as they are. It starts with the HEAD reviewed and the scope. The findings follow, numbered, most severe first. Each has:

- its severity:
  - 高 when a supported feature crashes, corrupts memory or breaks a type guarantee on a legal script;
  - 高 also when later work would build on the mistake;
  - 中 for other wrong behavior, or a document that tells a reader something untrue;
  - 中 also for a substantial amount of code or tests that can go;
  - 低 for the rest, in one line each;
- `path:line` and the problem in one sentence;
- for a defect, a minimal reproduction you ran: the script, configuration or order of events, the command, and what it printed at the HEAD you note, against what should happen by which rule;
- for a defect in the spec, which nothing can run, a concrete program worked through instead: what the rule makes it mean, and which rule or guarantee that breaks;
- for slowness, the measurement and how it was taken;
- for a defect, the `path:line` where it goes wrong;
- for something to remove, what still covers it once it is gone;
- the evidence: spec sections, and `path:line` in the repository and in the engine (at that commit);
- the smallest fix, preferably one that removes code, and a test only when one clears the bar above.

A defect with no run behind it is a lead, not a finding, however complete its trace through the source. Leads follow the findings, unnumbered and unranked, each with the smallest run that would settle it. A review may find nothing.

The roadmap follows, then one line on what was covered. Asked to look again, update the same file. Mark each item fixed (with its commit), still open or withdrawn.
