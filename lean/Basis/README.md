# What the rules rest on

Every clause this library covers is split into claims. Each entry records what the claim rests on or which reason is still missing. `lake build` checks the references against the text. Only the language principles (`A…`) in [docs/principles.md](../../docs/principles.md) can be cited by number. The [design philosophy](../../docs/philosophy.md) explains what matters when choosing a rule. The proof starts with the actual definitions, constraints, host premises and choices.

| File | Has |
|---|---|
| `Form.lean` | the commands below |
| `Question.lean` | what Godot can be asked |
| `Engine*.lean` | the questions, each with the answer that is expected |
| `godot-4.8.json` | the answers, written by `tools/ask_godot.py` |
| `Behaviors*.lean` | the rules of Godot that the answers stand for, in words |
| `Model.lean` | an engine inside Lean that gives all of these answers, so they do not exclude each other |
| `Claims/` | the clauses |
| `Refuses.lean` | what the commands refuse, tried with every build |
| the others | the theorems and choices, by subject |

`lean/Basis.lean` imports every module and names the sections that have to be complete: `#audit "2.6"`. To add a section, add it there.

Lake builds a module again when a file changes only if the library of the module names that file in `needs`. `lean/lakefile.toml` has one library for each set of files, so that a clause that changes builds one module and an answer of Godot few. List a new module there: under `BasisAnswers` if it asks Godot, under `BasisProofs` if it reads no file.

## Ask Godot

In a file named `Engine….lean` that imports only `Basis.Form`:

```lean
/-- A path takes any text. -/
asked TextToPath : "static func g(s: String) -> NodePath: return s\n" => "compiles"
```

A question is a whole script. The answer is `refused`, `compiles`, what `static func f()` gives, or `fails` if `f()` stops with an error. On the first frame `f()` can use the scene tree but cannot wait for another frame. Where a claim is about what happens, ask for a value: that a script compiles says nothing of what it does. What a script prints is not kept. To ask for an order, let each step append to an array and return it, and put what ends early, by an error or a `return`, into a function that `f()` calls. An object can append in `NOTIFICATION_PREDELETE`, a `Logger` when an error is reported, and `f()` can emit the signal that a coroutine waits for. Then run

```
python tools/ask_godot.py GODOT --accept
```

which asks everything again in one Godot and names the version that answered. Without `--accept` it lists what another version answers otherwise and writes nothing.

`TextToPath` is not an axiom. It is a structure over an unknown engine `gives`, and a theorem that needs it says so in its type: `theorem t {gives} (h : TextToPath gives) : …`. `#premises t` lists what a theorem asks for.

A script asks about one case, and a claim takes its answer for a rule. Say which rule in `Behaviors.lean`, in Chinese and for a user of GDScript, because a person who does not read the scripts reads this:

```lean
behavior TextToPath "任何字符串都能直接当 `NodePath` 用。"
  shown by TextToPath
  open "空字符串没有问。"
```

`open` says which cases no script asks about. The rule says no more than the scripts show; what the claims take from it beyond that goes there. Give one rule what the engine would change together. `upstream "…"` takes what Godot's developers say of it. `python tools/claims.py --behaviors` prints all rules with the clauses that rest on them.

Where Godot prints an error with its answer, say which: `=> "refused" saying "1: Parse Error: …"`. The number is the line of the script. Name every error that is printed, in their order and with ` | ` between them. All questions run in one Godot, so a script that makes it crash cannot be one: no answer is written. Run it by itself, and give the line of the engine and how it ended in the reason or in `open`. The build refuses an answer with an error that no `saying` expects, so a script cannot be refused, or stop, for another reason than the one it is about, and a script that goes on after an error shows it. `python tools/ask_godot.py GODOT --accept` takes the answers in; read what Godot printed before you write it down.

Try the rule and not only the case. A script that agrees shows little if the claim says "always". What went wrong here before: an object that has been freed; an object that got another script through an alias of type `Object`; `...args` or a parameter without a type in the class above; one of two functions that waits; a warning that a project can turn off; a way around the types through `Variant`, `Callable` or `call()`; a container with another label; an object that goes when it does only because of the slot that GDScript keeps it in, where a later temporary can take the slot and end it early, and a branch or a loop that is not entered can skip the clearing and keep it until the function returns.

To ask for many cases at once, write `asked Name : (x ∈ list) question => answer`. A new constructor of `Question` needs its line in `answer` (`Model.lean`); scripts are answered there by themselves. For what no number of answers settles, write `suppose Name (gives) tried trials : statement`, and only where one example is not enough. Values in a statement for all inputs are data (`Lit`) and never code: a piece of code can hold `return true`, and the statement is false.

## Write a claim

In `Claims/`, with the address from `tests/cases/index.py` and the fingerprint from `tests/cases/rules.txt`:

```lean
clause "2.6.3.1b" "53434f3b17bb"
| "**实参个数覆盖**" : fact OverMoreOptional OverMoreRequired
| "`F` 可在末尾" : follows signature_iff from "A6.1" "A2.3"
```

A claim is named by the words that it starts with and goes to the start of the next one, so no part of the text is left out. `python tools/claims.py` checks that and counts the claims.

| Reason | Is |
|---|---|
| `fact P…` | Godot does it so, and by A1.2 so do we; `P` are answers |
| `follows T… from "n"…` | the theorems `T` show it, from the principles `n` |
| `choice C…` | a `Choice` |
| `assumed P…` | supposed for all inputs |
| `given scope "结构体"` | what the scope in `docs/spec/README.md` lists, or says of its purpose, in the words that stand there |
| `given spelling` | a mere spelling: with another name everywhere, no program is taken or refused otherwise or does anything else |
| `principle "n" "why"` | what principle `n` says here, in words |
| `worded "the other rule" "program"` | a choice whose other candidate stands in words |
| `pending "program and what it would mean"` | refused until real code asks for it, though its meaning is settled (A2.3, E4.2) |
| `unreasoned "program and what is missing"` | nobody has found a reason |
| `contradicts "what, and a program"` | it goes against a principle, a fact or another clause |
| `names` | a heading, or a pointer to the clause that has the claim. Nothing that a program shows goes here |

Behind any reason, `unlike P…` names answers that show that GDScript does otherwise. By A1.2 such a claim needs a principle or a choice.

The reasons in words are what a person vouches for. Use one only where nothing better can be had. `principle` is for what the principle asks for, so that the opposite would go against it. Where it only names the thing, write `unreasoned`: that is a result, and no reason has to be found for it.

## Write a choice

A convention settles a family of cases where the constraints allow several observable answers (E4.2). Record the choice once for that family. For instance, [innerNames](Select.lean) gives two ways to treat a name shared by an inner class and an inherited member. Both meet `NameBase`. The compiler must follow the selected rule. A `Determined` proof asks whether the premises **with** the choices fix the rule. It leaves the reasons for preferring one admissible convention to the designer.

```lean
def rounds : Choice Pair Bool Meets where
  what := "A whole number goes to the nearest number with a fraction by itself."
  reopen := "a project loses a number above 2^53 and does not see why"
  taken := …      -- the rule of the spec, a function from inputs to what is seen
  other := …      -- another rule
  taken_meets := …
  other_meets := …  -- both meet the principles and facts in `Meets`
  source := …     -- an input as a program
  example_ := (.int, .float)
  apart := by decide  -- the two rules give something else for it
  bears := [`Basis.tableRule]
```

`bears` names every rule that would be another one with `other`, also a rule of another section. The build asks for each of them that a `Determined` theorem lists the choice, so a new choice that bears on an old rule asks for its proof again. `#choices` lists the choices with their rules and proofs.

## Give an example

A theorem with hypotheses says nothing if they cannot hold. `met T by e` proves that they can and makes the theorem `T.can_be_met`: `e` applies `T` to values for which they hold, or proves the statement itself. The build asks for it for every theorem that a claim names, unless all it asks for are answers of Godot, which the model gives. The example of a theorem about the engine takes `answer`, the engine of `Model.lean`, and no other.

## Show that a rule is determined

`Determined Principles Choices rule` (`Determined.lean`) says four things at once: the base can be met, the rule meets it, nothing else does, and without any one of the choices another rule would. Only then does the rule follow from its base; a rule that merely meets it is described beside it. State it where the rule is a function or a relation, with the types that the declarations allow as its inputs, and only where the base can be said without the rule and is plainer than it. A base that repeats the rule in other words shows nothing.

`Choices` is a list of `Entry`: a registered choice, and how to read off a rule what the choice asks. A choice is left out by its place in the list, so one that stands twice, also in other words, is needed at neither (`Determined.none_follows`).

`Determined P [] rule` holds for any rule if `P` is made to fit. So whoever reads such a theorem has to read `P`. Say in the comment of the theorem where the base stands and how many lines it has.

The type of the rule is a part of the base too, and nobody proves it. A function `A → B` of Lean cannot fail, reads and changes nothing, calls nobody, and what it gives has no identity. Uniqueness is then shown among such functions only. Say in the comment what the type leaves out, by which principle or clause that is so, or that nothing says it.

## What the build refuses

- an axiom, wherever it stands in this library or in `lean/Types`, and a theorem named by a claim that rests on `sorry` or `native_decide`;
- a question without an answer, or with another one, and a premise that is not in the model or stands for no rule in `Behaviors.lean`;
- a clause without reasons, with reasons for another text, or that the spec does not have;
- a claim that names something of another kind, a principle that is not there or is one of the second part, or words that the scope does not have;
- a theorem or a choice that assumes something of the engine which nobody asked, also inside a definition or a field;
- a theorem without an example, an example that assumes what it should show, and a choice whose rules give the same;
- a choice that names no rule, one that bears on a rule whose `Determined` theorem does not list it, and one that is listed there and does not say so;
- a module that `lean/Basis.lean` does not import;
- a file that a module reads and its library does not name in `needs`.

`python tests/basis/notices.py` changes each of these around the library, builds, and shows that it fails.

## What it cannot notice

- that a theorem does not say what the words of the claim say, or a claim is cut so that it hides one;
- that a rule in `Behaviors.lean` is not one of Godot's, or that its `open` leaves something out;
- that a script does not ask what the claim says, or is refused for another reason. What Godot printed stands behind each answer for this;
- an assumption inside of what a theorem concludes, such as `P gives` where `P` is defined as `A → B`;
- that an example stands for a rule that has more cases;
- that `taken` is not the rule of the spec, unless a theorem says so, and that `source` writes down another program;
- that a law in a hypothesis, such as those of `World` in `Upcast.lean`, does not hold of the language. The example shows that something meets it, and not that the language does;
- a choice that bears on a rule and does not name it in `bears`;
- what the type of a rule leaves out: that a conversion can fail, what it reads and when, which containers it makes, and whose code it calls;
- that no law speaks of something. `World` has none for classes with type arguments, structs, enums with values and records. `⊑` between two of these is refused because nothing speaks for it, and not because something speaks against it;
- that something called a spelling is more than that;
- a mistake in a reason that stands in words.
