# Cases from the specification

Each program here is a `.pet` file with its cases in comments. A case says what
the host does and what a user then sees, worked out by hand from `docs/spec`
alone. Lean can run the source semantics on a checked interpretation, and
Godot can run the compiled script. Both read the same steps and expectations.

The directories follow the chapters of the spec. `lib` holds classes that every
program can use. The spec is the only authority: where a run gives something
else, the program or the case is wrong only if the text says so.

A first line with `Godot 4.8` in the place of the rules says that nobody worked
out the results from the specification: they are what Godot 4.8 prints for the
same program in GDScript.

`python tests/grammar/cases.py` checks chapter 1 directly against the syntax marks.
After `lake build` in `lean/`, run `python tests/cases/meaning.py` from the root.
Use `--only ch3/bits` to see individual results, including skipped cases.

- For a single script, the compiler proposes types, bindings and operations.
  Lean compares the tree with the source and checks its choices before running
  the steps. Only a whole accepted script can count as `same`. A check of just
  the called functions counts separately as `partial`. Unsupported forms and
  steps, Godot observations and cases requiring the engine get no credit.
- For a marked numeric operation on literals, Lean checks the rule directly
  at the marked bytes. Rejecting one choice of types cannot establish that
  the source is illegal. Other semantic refusals remain unchecked here.

`--compare TREES CASES` compares supplied `Meaning.Handed` trees with Core-E
using the steps of their files in CASES.

`python tests/cases/run.py` compares the marks in each project with what the editor would
say of it: `case_reports` asks for the same check (`Project::analyze`). Every missing or
extra diagnostic counts as a failure. An error that begins with `[unsupported]` is always an
extra one, and answers for no mark. What the check could not look at in a scene is listed as
a gap. Only `--parser` limits the comparison to diagnostics that the parser in C++ can produce.

When the project check reports a syntax error, it can miss other marks in the same file.
Run `python tests/cases/run.py --parser --only ch2/parts` to see where parsing continued.
For the files in [recovery.txt](recovery.txt), each full run also checks a copy with the lines at
fault blank, as the program `recovery/ch2/parts`. Each report listed there has to come at the
same bytes with the same severity and code, and any other error without a mark is one too much.
The original files stay as they are, and their marks still supply the expectations.

`python tests/cases/steps.py GODOT` builds the programs with steps in the editor, as
`--build-solutions` does for any project, and runs them in a headless Godot. It needs
the libraries of `scons library`. A program without code, a result that differs, any
other error, an object that is left and a bad end of Godot fail the run. Its tables
`ENGINE` and `KEPT` list the few exceptions with their reasons. A case with
`release build` waits until a runner can take that step. The run lists it and does not
fail for it.

Both commands take `--write FILE` to record results for each case and
`--against FILE` to compare results for the same cases across revisions.
`seen.txt` names the cases whose author knew what the program gives, as a case
for a repair has it. Whoever writes such a case adds it there.

`python tests/cases/functions.py GODOT` compares the type of each global function's
result, for every type of its arguments, with what Godot gives. `functions.txt` has
the differences and why.

`python tests/cases/scenes.py GODOT` compares the types of `$path` and `%Name` with the
nodes that Godot finds there, in random scenes that inherit each other and have instances
of each other.

The programs whose names begin with `tables` have many values for the built-in
functions. Their text without each `@reflect` is GDScript too, and
`python tests/cases/godot.py GODOT` runs them in Godot and compares. It does
so too with the programs of `NAME.pet` for which `NAME.gd` beside it has the same in
GDScript.

`python tests/cases/mutants.py WORK` makes programs with mistakes from the
programs that run: one change in each function, which is an error whatever the
types around it are, with its mark. They are for a runner of refused programs
and show whether the checker looks at every expression, and whether it reports
one mistake once. They are made when they are needed and are not kept here.

`python tests/cases/pairs.py SEED` makes a program of pairs: a constant, which the
compiler works out in Lean, and a function with the same expression, which the
running program works out in C++. Both have to give the same, bit by bit, or fail
together. The expressions are random, on values at the limits of their types. What
both get wrong in the same way does not show, so the values stand in the cases of
chapters 3 and 4. `python tests/cases/run.py --pairs 40` puts the programs of the
seeds 1 to 40 through the checker.

On 2026-12-23 a model of another maker, `gpt-6.3-astra`, worked out cases from
the specification alone, without a result, a title or a mark:

| Programs | Spec | Cases at | Steps | The same |
|---|---|---|---|---|
| Chapters 1 to 6 | `80c9cc41` | `e9a970c2` | 688 | 686 |
| The grids of releases and cases written since | `558356b1` | `48ecb42e` | 119 | 117 |

- Three of the four others were slips of the model. For the fourth the text
  allowed two results.
- It refused the same lines, though not always at the same place in them. One
  line more was a mistake of a case, and one was left open by the text.
- It found all 292 mistakes that `mutants.py` had made in 30 programs, and refused
  nothing else in them but the line of that same case.
- The sentences that it had to read twice were then made plainer (`558356b1`).

`python tests/cases/index.py` checks the form of the cases, names the rules
without one, and says which rules read differently since the cases were worked
out (`rules.txt`).

## A case

```gdscript
#> 4.3.2.1 3.4.4: a right side that leaves by `?` leaves the left side alone
#> call right_leaves()
#>   None
#> call right_fails()
#>   ! IntDivByZero at `1 / zero`
```

The lines of a case start with `#>`. Other comments explain a result; no runner
reads them.

- The first line names the rules by section and item, as the index does, and
  after the colon says what the program shows.
- A line with one space is a step of the host.
- The lines with three spaces below a step are all that is seen until it ends,
  in this order. Nothing below a step means that nothing is seen.

What is seen is of two kinds:

- a line that the program prints, as §6.4.2 writes it;
- `! KIND at` and a piece of the program in backquotes: a `ProgramError` that is
  reported (§4.1.3).

The programs make everything else visible by printing: accessors print when
they are entered, and an `Item` of `lib/item.pet` prints when the last hold on
it is gone.

### Errors

The piece of the program is the expression or statement whose own operation
fails, and it stands once in the program. An error matches if its position lies
in that piece. An item that fails in a loop's head is at the whole head, as in
`for x: int in items():`. The wording of an error is never compared. `KIND` is a
name of the list "Program errors" in `src/ops/methods.txt`, or `?`
for an error that the list has no name for; then the place alone is compared.

An error is reported before the holds of the functions that it leaves are
released (§4.1.3), so it stands in its place among the lines. A runner that
cannot see that order may compare the lines and the errors as two sequences, and
says so.

Godot names the file and the line of an error and no column, so `steps.py` compares
those. Where another operation in the line can fail with the same `KIND`, the
statement goes on in the next line behind a `\`.

### Steps

| Step | What the host does |
|---|---|
| `release build` | runs a release build, the default is a debug build (§4.1.1). It is the first step |
| `new` | makes an object of the file's class without arguments. Every case begins with it; it is written only if something is seen |
| `call NAME(ARGS)` | calls a method of the object by name (§6.3.2), as an entry of its own, between two frames. The arguments are literals, `INF`, `NAN`, and `bytes_to_var(PackedByteArray([...]))` for what no literal says |
| `frame` | lets one whole frame of the main loop pass, with its timers and deferred calls |

Every case is a run of its own, with no class initialized. After its last step
the host lets go of the object. What the program prints then does not count, but an
error does, and so does a line that comes only as Godot ends.

A line `#> needs Godot` directly below the first one marks a case whose result
depends on what the engine does by itself, beyond making, holding and freeing
objects, its values and containers, signals and frames: on its nodes, scenes and
files, on scripts put on an object, on calls by name, or on a function or a
method of a value that the specification leaves to the engine. A runner that has
neither Godot nor a model of these leaves out the cases with this line.

A line `#> written with CR LF` in the same place asks the runner to write the
file with a byte order mark in front and CR LF at the ends of its lines. The
repository keeps every file without them. A line `#> written in Latin-1` asks for
the file in that encoding, which is not UTF-8 where it has an accent.

A runner adds no code to a program: the host can call the methods marked
`@reflect`, as any host may. A runner that cannot take a step yet leaves out the
cases with it, and says which and why; it never passes them.

## Several files and scenes

A program that needs more than one file is a folder below that of its chapter.
The folder is the root of the project (`res://`), and `project.godot` is in it if
the case depends on a setting. A scene has at most three nodes. Cases can stand
in each of its `.pet` files, those with steps in one only: the host makes the
object of that file's class.

An error in a scene or in `project.godot` is marked there, after `;!` instead of
`#!`. Godot's reader takes `;` for the start of a comment.

## A file in which each case is a program

A file whose first line is `#> each case is a program` holds as many programs as
cases. Each is the text from its first line to that of the next case, as a file
of its own. Chapter 1 needs this: where the text breaks the grammar, no rule
says how a parser goes on, so such a program has one error, or several that are
each within one word.

## Code that is accepted or refused

A case without steps is about the checker. It is the code from its line to the
next case, and what the checker says of it:

```gdscript
#> 3.1.1.2c: a String becomes a StringName or a NodePath, these two not each other
func texts(s: String, n: StringName) -> void:
	var name: StringName = s
	var other: NodePath = n  #! mismatch at `n`
```

- `#! CODE at` and a piece of its line in backquotes: an error of that code is
  reported there. `CODE` is a code of `lean/Front/Issue.lean`, and
  `tests/front/diagnostics.txt` says at what each rule puts it. The error matches
  if its position lies in the piece, and its wording is never compared. What is
  wrong at the end of a line lies in a piece that ends there. A line with several
  errors has several marks.
- A runner takes the marks out, each with the two spaces before it. Their quotes
  would close a string that the program leaves open.
- A warning or a hint is marked the same way where a case is about it. One
  without a mark is no failure.
- Every error of the program is marked. So code without a mark is accepted, and
  a second error that follows from a marked one is a failure.
- Which type was inferred shows where it is passed on: an array's type argument
  cannot vary, so `func ints(xs: Array[int?])` takes a variable without a
  written type only if exactly that type was inferred.

A program with marks is never run. What a conversion or a narrowing does to a
value is a case with steps, whatever its chapter.
