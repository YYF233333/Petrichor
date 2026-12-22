# Cases from the specification

Each program here is a `.pet` file with its cases in comments. A case says what
the host does and what a user then sees, worked out by hand from `docs/spec`
alone. It names no part of the compiler or the run time, so two runs can use it:

- Lean's semantics of Core-E, on what the checker makes of the program;
- the compiled script in a headless Godot.

`ch4` and `ch5` follow the chapters of the spec. `lib` holds classes that every
program can use. The spec is the only authority: where a run gives something
else, the program or the case is wrong only if the text says so.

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
in that piece. Its wording is never compared. The spec gives errors no codes, so
`KIND` is one of the names below.

The spec does not say whether an error is reported before or after the holds of
the functions it leaves are released. A runner therefore compares the printed
lines of a step and its errors as two sequences.

| Kind | What was asked for | Rule |
|---|---|---|
| `Assert` | the condition of an `assert` | 4.1.1.3 |
| `BindingTerminated` | the script instance that a reference was made for | 4.2.2.2 |
| `CallDepth` | a call below the 1024th | 4.1.3.2 |
| `ElementType` | an item that fits the type asked for | 4.5.2 |
| `IndexOutOfRange` | an index in the container | 4.5.1 |
| `IntDivByZero` | a divisor other than 0 | 4.4.1 |
| `KeyMissing` | a key in the dictionary | 4.5.1 |

### Steps

| Step | What the host does |
|---|---|
| `new` | makes an object of the file's class without arguments. Every case begins with it; it is written only if something is seen |
| `call NAME(ARGS)` | calls a method of the object by name (§6.3.2), as an entry of its own. The arguments are literals |

Every case is a run of its own, with no class initialized. After its last step
the host lets go of the object; what is seen then does not count.

A runner adds no code to a program: the host can call the methods marked
`@reflect`, as any host may.
