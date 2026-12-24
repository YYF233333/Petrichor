import Lean.Elab.Command
import Lean.Elab.Eval
import Basis.Question

/-
How a premise, a choice and the reason of a clause are written down, and what
the build refuses.

- `asked` makes a premise of an answer of the engine: a structure over an
  abstract `gives`, never an axiom. A question that has no recorded answer, or
  another one, stops the build.
- `suppose` makes one that no finite number of answers settles.
- `Choice` is data with two candidates that both meet the premises.
- `clause` gives every claim of a clause of the spec its reason.
- `#audit` holds the whole to these rules (Basis.lean).
-/

namespace Basis
open Lean Elab Command Term Meta

/-! ## Choices -/

/-- A choice of the language among the rules that `Meets` leaves open. A rule is a function that says what an input comes to, so
that both candidates run on the same `example_`, and what they give has to differ. `source` writes an input down as a program. Data
proves nothing, so a choice brings no contradiction. `bears` names every rule of the library that would be another one with `other`,
also one of another section. -/
structure Choice (Input Out : Type) (Meets : (Input → Out) → Prop) where
  what : String
  reopen : String
  taken : Input → Out
  other : Input → Out
  taken_meets : Meets taken
  other_meets : Meets other
  source : Input → String
  example_ : Input
  apart : taken example_ ≠ other example_
  bears : List Name := []

/-! ## Registers -/

structure Premise where
  name : Name
  supposed : Bool
  /-- The numbers of its scripts, each with the answer. -/
  scripts : Array (Nat × String) := #[]
  deriving Inhabited

inductive Reason where
  /-- What the engine does (principle A1.2), by these premises. -/
  | fact (premises : Array Name)
  /-- By these theorems, which rest on these principles. -/
  | follows (theorems : Array Name) (principles : Array String)
  | choice (choices : Array Name)
  /-- A choice whose two candidates stand in words only: a person vouches that they differ. -/
  | worded (other program : String)
  /-- What the language has by name: something that the scope in docs/spec/README.md lists, or what it says there of the purpose, or, for
  `none`, a mere spelling. Nobody vouches for a consequence here. -/
  | given (scope : Option String)
  /-- What a principle says at this place, in words only. -/
  | principle (number why : String)
  | supposed (premises : Array Name)
  /-- Refused though what it would mean is settled, until real code asks for it (principles A2.3 and E4.2). -/
  | pending (what : String)
  | unreasoned (why : String)
  | contradicts (why : String)
  /-- Gives something a name, and claims nothing. -/
  | names
  deriving Inhabited

structure Claim where
  start : String
  reason : Reason
  /-- Answers of the engine that show that GDScript does otherwise. Principle A1.2 asks for the reason of every such claim. -/
  differs : Array Name := #[]
  deriving Inhabited

structure Clause where
  address : String
  print : String
  claims : Array Claim
  deriving Inhabited

/-- `example_` proves that there are values for the variables of `theorem_` with which all of its hypotheses hold. -/
structure Met where
  theorem_ : Name
  example_ : Name
  deriving Inhabited

/-- A general rule of Godot in words, for a person to read: what the scripts show for some cases and the claims take to hold for all. -/
structure Behavior where
  name : Name
  law : String
  shownBy : Array Name
  /-- The cases that no script asks about. -/
  left : String
  /-- What Godot's developers say of it, once somebody has looked. -/
  upstream : String := ""
  deriving Inhabited

initialize behaviors : SimplePersistentEnvExtension Behavior (Array Behavior) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun as => as.foldl (· ++ ·) #[] }
initialize premises : SimplePersistentEnvExtension Premise (Array Premise) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun as => as.foldl (· ++ ·) #[] }
initialize clauses : SimplePersistentEnvExtension Clause (Array Clause) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun as => as.foldl (· ++ ·) #[] }
initialize mets : SimplePersistentEnvExtension Met (Array Met) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := fun as => as.foldl (· ++ ·) #[] }

/-! ## Files that the library reads -/

initialize filesRead : IO.Ref (Std.HashMap String String) ← IO.mkRef {}

/-- The text of a file, which one run of Lean opens once. -/
def textOf (path : System.FilePath) : IO String := do
  if let some text := (← filesRead.get)[path.toString]? then return text
  let text ← IO.FS.readFile path
  filesRead.modify (·.insert path.toString text)
  return text

/-- What stands between quotes in the value of `key` in a table of lakefile.toml. -/
def tomlStrings (table key : String) : Option (List String) :=
  match table.splitOn s!"\n{key} = " with
  | _ :: rest :: _ =>
    let value := if rest.startsWith "[" then rest.splitOn "]" else rest.splitOn "\n"
    some (((value.headD "").splitOn "\"").zipIdx.filterMap fun (s, i) => if i % 2 == 1 then some s else none)
  | _ => none

/-- Whether Lake can take `module` for one of this library, by its `roots` or its `globs`. -/
def ofLibrary (table : String) (module : Name) : Bool :=
  let named (key : String) := tomlStrings table key
  ((named "roots").getD ((named "name").getD [])).any (·.toName.isPrefixOf module) ||
  ((named "globs").getD []).any fun glob =>
    match (glob.splitOn ".").getLast? with
    | some "*" => ((glob.dropEnd 2).toString.toName).isPrefixOf module
    | some "+" => let above := (glob.dropEnd 2).toString.toName; above.isPrefixOf module && above != module
    | _ => glob.toName == module

/-- Where the input `name` of lakefile.toml lies, for a module that Lake builds again when it changes: each library that the module can belong to
has it in its `needs`. Everything that this library reads it finds here, since a change to another file would go unnoticed. -/
def needed (name : String) : CommandElabM System.FilePath := do
  let tables := (← textOf "lakefile.toml").splitOn "\n[["
  let some input := tables.find? fun t => t.startsWith "input_" && tomlStrings t "name" == some [name] | throwError "lakefile.toml has no input {name}"
  let some [path] := tomlStrings input "path" | throwError "lakefile.toml does not say where {name} lies"
  let module := (← getEnv).mainModule
  -- `lean FILE` by itself is no build.
  unless module == `_stdin do
    let mine := tables.filter fun t => t.startsWith "lean_lib" && ofLibrary t module
    if mine.isEmpty || !mine.all fun t => ((tomlStrings t "needs").getD []).contains name then
      throwError "{module} reads {name}, and its library in lakefile.toml does not have that in `needs`: a change to it would go unnoticed"
  return path

/-! ## Answers -/

/-- An answer, and what Godot printed with it: when it loaded the script, and when that ran. -/
structure Answer where
  out : String
  said : String

initialize answersRead : IO.Ref (Option (Std.HashMap String Answer)) ← IO.mkRef none

def answers : CommandElabM (Std.HashMap String Answer) := do
  if let some m ← answersRead.get then return m
  let text ← IO.FS.readFile (← needed "godot_answers")
  let read : Except String (Std.HashMap String Answer) := do
    let all ← (← (← Json.parse text).getObjVal? "answers").getObj?
    all.foldlM (init := {}) fun m code answer => do
      let part (i : Nat) : Except String String := do (← answer.getArrVal? i).getStr?
      return m.insert code ⟨← part 0, " | ".intercalate ([← part 1, ← part 2].filter (· ≠ ""))⟩
  let m ← ofExcept read
  answersRead.set (some m)
  return m

/-- With this variable of the environment, `asked` writes its questions to the file that it names. -/
def asking : IO (Option String) := IO.getEnv "BASIS_ASK"

/-- `words` has a part for each error that is printed, in their order, with ` | ` between them. So an error that nobody meant shows, though it
comes behind the one that was. -/
def expects (words said : String) : Bool :=
  let (words, said) := (words.splitOn " | ", said.splitOn " | ")
  words.length == said.length && (words.zip said).all fun (w, s) => w != "" && (s.splitOn w).length > 1

/-- Godot gives these answers, and prints what stands behind them: words of each error, or nothing. So a script that is refused or stops
says which error it is about, and one that goes on after an error says so. -/
def check (asked : List (Question × String × String)) : CommandElabM Unit := do
  if let some path ← asking then
    let h ← IO.FS.Handle.mk path .append
    for (q, _, _) in asked do h.putStrLn (Json.str q.code).compress
    return
  let known ← answers
  for (q, out, words) in asked do
    match known[q.code]? with
    | none => throwError "Godot has not been asked this (tools/ask_godot.py):\n{q.code}"
    | some k =>
      unless k.out == out do throwError "Godot gives \"{k.out}\" and not \"{out}\" for:\n{q.code}"
      if words == "" && k.said != "" then throwError "Godot also prints \"{k.said}\", and no `saying` expects it, for:\n{q.code}"
      unless words == "" || expects words k.said do throwError "Godot prints \"{k.said}\" and not \"{words}\" for:\n{q.code}"

def scriptsOf (asked : List (Question × String × String)) : Array (Nat × String) :=
  asked.toArray.filterMap fun | (.script n _, out, _) => some (n, out) | _ => none

def evalAsked (e : Term) : CommandElabM (List (Question × String × String)) := liftTermElabM do
  let type ← elabType (← `(List (Question × String × String)))
  let e ← elabTermEnsuringType e type
  synthesizeSyntheticMVarsNoPostponing
  unsafe evalExpr (List (Question × String × String)) type (← instantiateMVars e)

/-- What Godot prints with an answer. -/
syntax sayingWords := " saying " term
syntax upstreamWords := &" upstream " str

def wordsOf : Option (TSyntax ``sayingWords) → CommandElabM Term
  | some s => match s with
    | `(sayingWords| saying $t) => return t
    | _ => throwUnsupportedSyntax
  | none => `("")

/-- `asked Name : code => out saying words`: the engine answers `out` to the script `code` and prints `words`, with the line in the script
before them. Where it prints nothing, `saying` is left out. -/
elab doc:(docComment)? "asked " id:ident " : " code:term:max " => " out:term said:(sayingWords)? : command => do
  let words ← wordsOf said
  let number := (hash ((← getCurrNamespace) ++ id.getId).toString).toNat
  let q ← `(Question.script $(Syntax.mkNumLit (toString number)) $code)
  let told ← evalAsked (← `([($q, $out, $words)]))
  check told
  let gives := mkIdent `gives
  elabCommand (← `($[$doc]? structure $id ($gives : Question → String) : Prop where
    $(mkIdent `says):ident : $gives $q = $out))
  modifyEnv (premises.addEntry · ⟨(← getCurrNamespace) ++ id.getId, false, scriptsOf told⟩)

/-- `asked Name : (x ∈ all) question => out saying words`: the engine answers `out` to `question` for each `x`. A `question` that is a script
needs a number for each `x` that no other script has. -/
elab doc:(docComment)? "asked " id:ident " : " "(" x:ident " ∈ " all:term ") " q:term:max " => " out:term said:(sayingWords)? : command => do
  let words ← wordsOf said
  let told ← evalAsked (← `(List.map (fun $x => ($q, $out, $words)) $all))
  check told
  let gives := mkIdent `gives
  elabCommand (← `($[$doc]? structure $id ($gives : Question → String) : Prop where
    $(mkIdent `says):ident : ∀ $x:ident ∈ $all, $gives $q = $out))
  modifyEnv (premises.addEntry · ⟨(← getCurrNamespace) ++ id.getId, false, scriptsOf told⟩)

/-- `suppose Name (gives) tried trials : statement`: a premise for more values than the engine can be asked about. The
answers to `trials`, a list of questions with what they gave and printed, stand behind it. -/
elab doc:(docComment)? "suppose " id:ident "(" g:ident ")" " tried " trials:term:max " : " says:term : command => do
  check (← evalAsked trials)
  elabCommand (← `($[$doc]? structure $id ($g : Question → String) : Prop where $(mkIdent `says):ident : $says))
  modifyEnv (premises.addEntry · ⟨(← getCurrNamespace) ++ id.getId, true, #[]⟩)

/-- `behavior Name "a rule of Godot" shown by P… open "what is not asked" upstream "what is said there"`: the rule for which the answers `P`
stand. It is written for a user of GDScript. -/
elab "behavior " id:ident law:str &" shown " &"by " ps:ident+ " open " left:str said:(upstreamWords)? : command => do
  let known := premises.getState (← getEnv)
  let mut shown := #[]
  for p in ps do
    let n ← liftCoreM (realizeGlobalConstNoOverloadWithInfo p)
    unless known.any (·.name == n) do throwErrorAt p "{n} is no answer of Godot"
    shown := shown.push n
  let upstream := match said with
    | some s => match s with
      | `(upstreamWords| upstream $text) => text.getString
      | _ => ""
    | none => ""
  modifyEnv (behaviors.addEntry · ⟨id.getId, law.getString, shown, left.getString, upstream⟩)

/-! ## What a theorem rests on -/

def isEngine (type : Expr) : MetaM Bool := do
  match ← whnf type with
  | .forallE _ d b _ => return (← whnfR d).isConstOf ``Question && (← whnfR b).isConstOf ``String
  | _ => return false

/-- Whether something speaks of the engine, also inside a definition or a field of a structure: it reaches `Question` through what
the modules of this repository define. -/
def speaksOfEngine (e : Expr) : MetaM Bool := do
  let env ← getEnv
  let own (n : Name) := match env.getModuleIdxFor? n with
    | some i => let m := env.header.moduleNames[i.toNat]!.getRoot; m == `Basis || m == `Types || m == `SpecAudit
    | none => true
  let mut todo := e.getUsedConstants.toList
  let mut seen : NameSet := {}
  for _ in [0:100000] do
    match todo with
    | [] => return false
    | n :: rest =>
      todo := rest
      if n == ``Question then return true
      if seen.contains n || !own n then continue
      seen := seen.insert n
      match env.find? n with
      | some (.defnInfo d) => todo := d.type.getUsedConstants.toList ++ d.value.getUsedConstants.toList ++ todo
      | some (.inductInfo d) => todo := d.type.getUsedConstants.toList ++ d.ctors ++ todo
      | some (.ctorInfo d) => todo := d.type.getUsedConstants.toList ++ todo
      | some (.opaqueInfo d) => todo := d.type.getUsedConstants.toList ++ todo
      | _ => pure ()
  return true

/-- What a theorem asks for. -/
structure Asks where
  /-- Premises that `asked` or `suppose` made, about an engine that the theorem leaves open. -/
  premises : Array Premise := #[]
  /-- What else it says of the engine: nobody has asked Godot for that. -/
  byHand : Array MessageData := #[]
  others : Array MessageData := #[]

def asksOf (type : Expr) : MetaM Asks :=
  forallTelescope type fun xs _ => do
    let all := premises.getState (← getEnv)
    let mut asks : Asks := {}
    let mut engines : Array Expr := #[]
    for x in xs do
      let t ← inferType x
      if ← isEngine t then
        engines := engines.push x
        continue
      let shown ← addMessageContextFull m!"{x} : {t}"
      match all.find? (some ·.name == t.getAppFn.constName?) with
      | some p =>
        if t.getAppNumArgs == 1 && engines.contains t.appArg! then asks := { asks with premises := asks.premises.push p }
        else asks := { asks with byHand := asks.byHand.push shown }
      | none =>
        if engines.any (fun g => t.containsFVar g.fvarId!) || (← speaksOfEngine t) then asks := { asks with byHand := asks.byHand.push shown }
        else if ← isProp t then asks := { asks with others := asks.others.push shown }
        -- A variable of a type that is not known to have a value.
        else if (← try synthInstance? (← mkAppM ``Nonempty #[t]) catch _ => pure none).isNone then
          asks := { asks with others := asks.others.push shown }
    return asks

/-- Lists the premises in the type of a theorem. -/
elab "#premises " id:ident : command => liftTermElabM do
  let name ← realizeGlobalConstNoOverloadWithInfo id
  let asks ← asksOf (← getConstInfo name).type
  let part (which : Bool) := (asks.premises.filter (·.supposed == which)).toList.map (·.name)
  logInfo m!"{name}\n  answers of the engine: {part false}\n  supposed: {part true}\n  of the engine, but not asked: {asks.byHand.toList}\n  other hypotheses: {asks.others.toList}"

/-- The engine of Basis/Model.lean, in which all premises hold together. -/
def sharedEngine : MetaM Expr := do
  unless (← getEnv).contains `Basis.answer do
    throwError "the theorem speaks of the engine, so its example takes the one of Basis/Model.lean: put it in a file that imports that"
  return Lean.mkConst `Basis.answer

/-- That the hypotheses of a theorem hold together for some values of its variables: its type with `∃` for each `∀`, and nothing
claimed at the end. For the engine it takes the shared one and no other. -/
partial def canBeMet : Expr → MetaM Expr
  | .forallE n d b bi => do
    if ← isEngine d then canBeMet (b.instantiate1 (← sharedEngine)) else
      withLocalDecl n bi d fun x => do mkAppM ``Exists #[← mkLambdaFVars #[x] (← canBeMet (b.instantiate1 x))]
  | .mdata _ e => canBeMet e
  | _ => return Lean.mkConst ``True

/-- A proof of `canBeMet` from the arguments that the theorem was applied to. -/
def metBy : List Expr → Expr → MetaM Expr
  | [], _ => return Lean.mkConst ``True.intro
  | a :: as, statement => do
    if ← isEngine (← inferType a) then
      unless ← isDefEq a (← sharedEngine) do throwError "the example is about another engine than the one of Basis/Model.lean: {a}"
      metBy as statement
    else match statement with
      | .app (.app (.const ``Exists us) sort) body => return mkApp4 (.const ``Exists.intro us) sort body a (← metBy as (body.beta #[a]))
      | _ => throwError "not an existence: {statement}"

/-- The applications of `t` to `n` arguments in `e` that stand under no binder, so that their arguments are values and not
assumed. -/
partial def closedUses (t : Name) (n : Nat) (e : Expr) : List (Array Expr) :=
  let here := if e.isAppOf t && e.getAppNumArgs ≥ n && !e.hasLooseBVars then [e.getAppArgs.extract 0 n] else []
  here ++ match e with
    | .app f a => closedUses t n f ++ closedUses t n a
    | .lam _ d b _ | .forallE _ d b _ => closedUses t n d ++ closedUses t n b
    | .letE _ d v b _ => closedUses t n d ++ closedUses t n v ++ closedUses t n b
    | .mdata _ b | .proj _ _ b => closedUses t n b
    | _ => []

/-- `met T by e`: shows that the hypotheses of the theorem `T` can hold together, and makes the theorem `T.can_be_met` that says
so. `e` is a proof of that statement, or a theorem whose proof applies `T` to values that meet its hypotheses. -/
elab "met " t:ident " by " e:ident : command => liftTermElabM do
  let t ← realizeGlobalConstNoOverloadWithInfo t
  let e ← realizeGlobalConstNoOverloadWithInfo e
  let type := (← getConstInfo t).type
  let statement ← canBeMet type
  let info ← getConstInfo e
  let some value := info.value? (allowOpaque := true) | throwError "{e} has no proof"
  let proof ← if ← isDefEq info.type statement then pure (Lean.mkConst e (info.levelParams.map .param)) else do
    unless value.getUsedConstants.contains t do throwError "{e} does not use {t}"
    let n ← forallTelescope type fun xs _ => return xs.size
    match closedUses t n value with
    | [] => throwError "{e} does not show that the hypotheses of {t} can hold together: it applies {t} only to what it assumes itself. To show is{indentExpr statement}"
    | args :: _ => metBy args.toList statement
  let name := t ++ `can_be_met
  addDecl (.thmDecl { name, levelParams := (← getConstInfo t).levelParams, type := statement, value := ← instantiateMVars proof })
  modifyEnv (mets.addEntry · ⟨t, name⟩)

/-! ## Reasons -/

declare_syntax_cat basis_reason (behavior := both)
syntax &"fact " ident+ : basis_reason
syntax &"follows " ident+ (" from " str+)? : basis_reason
syntax &"choice " ident+ : basis_reason
syntax &"worded " str str : basis_reason
syntax &"principle " str str : basis_reason
syntax &"assumed " ident+ : basis_reason
syntax &"given " &"scope " str : basis_reason
syntax &"given " &"spelling" : basis_reason
syntax &"pending " str : basis_reason
syntax &"unreasoned " str : basis_reason
syntax &"contradicts " str : basis_reason
syntax &"names" : basis_reason

def principleNumbers : CommandElabM (Array String) := do
  let text ← textOf (← needed "principles")
  return (text.splitOn "\n").toArray.filterMap fun line =>
    let line := line.trimAscii.toString
    if line.startsWith "- " then ((line.drop 2).toString.splitOn " ").head? else none

def holdNumber (n : TSyntax `str) : CommandElabM String := do
  unless (← principleNumbers).contains n.getString do throwErrorAt n "docs/principles.md has no {n.getString}"
  unless n.getString.startsWith "A" do throwErrorAt n "{n.getString} is about how the project is built, and no reason for a rule of the language"
  return n.getString

def names (ids : Array (TSyntax `ident)) (kind : String) (ok : ConstantInfo → CommandElabM Bool) : CommandElabM (Array Name) :=
  ids.mapM fun id => do
    let n ← liftCoreM (realizeGlobalConstNoOverloadWithInfo id)
    unless ← ok (← getConstInfo n) do throwErrorAt id "{n} is no {kind}"
    return n

/-- A theorem or a choice that a claim names says nothing of the engine that Godot was not asked for. -/
def onlyAsked (c : ConstantInfo) : CommandElabM Unit := do
  let asks ← liftTermElabM (asksOf c.type)
  unless asks.byHand.isEmpty do throwError "{c.name} assumes something of the engine that no `asked` or `suppose` gives: {asks.byHand.toList}"

def isPremise (supposed : Bool) (c : ConstantInfo) : CommandElabM Bool := do
  return (premises.getState (← getEnv)).any fun p => p.name == c.name && p.supposed == supposed

def readReason : TSyntax `basis_reason → CommandElabM Reason
  | `(basis_reason| fact $ids*) => return .fact (← names ids "answer of the engine" (isPremise false))
  | `(basis_reason| follows $ids* $[from $ns*]?) => do
    let theorems ← names ids "theorem" fun c => do onlyAsked c; return c matches .thmInfo _
    return .follows theorems (← (ns.getD #[]).mapM holdNumber)
  | `(basis_reason| choice $ids*) => return .choice (← names ids "choice" fun c => do
      onlyAsked c
      liftTermElabM (forallTelescopeReducing c.type fun _ t => return t.getAppFn.isConstOf ``Choice))
  | `(basis_reason| worded $o $p) => return .worded o.getString p.getString
  | `(basis_reason| principle $n $w) => return .principle (← holdNumber n) w.getString
  | `(basis_reason| assumed $ids*) => return .supposed (← names ids "supposed premise" (isPremise true))
  | `(basis_reason| given spelling) => return .given none
  | `(basis_reason| given scope $w) => do
    let text ← textOf (← needed "scope")
    -- The sentence and the list behind it, up to the next empty line.
    let scope := "\n".intercalate (((text.splitOn "\n").dropWhile (!·.startsWith "在 GDScript 已有的类型之外")).takeWhile (!·.trimAscii.isEmpty))
    if scope.isEmpty then throwError "docs/spec/README.md does not list the types of the scope"
    unless (scope.splitOn w.getString).length > 1 do throwErrorAt w "the scope in docs/spec/README.md does not list {w.getString}"
    return .given (some w.getString)
  | `(basis_reason| pending $w) => return .pending w.getString
  | `(basis_reason| unreasoned $w) => return .unreasoned w.getString
  | `(basis_reason| contradicts $w) => return .contradicts w.getString
  | `(basis_reason| names) => return .names
  | _ => throwUnsupportedSyntax

syntax basisClaim := ppLine "| " str " : " basis_reason (" unlike " ident+)?

/-- `clause "2.6.1a" "fingerprint" | "start" : reason …`: the claims of a clause in the order of its text. A claim goes
from its `start` to that of the next one, so nothing of the text is left out (tools/claims.py). The fingerprint is
that of the text which the reasons were given for. -/
syntax (name := clauseCommand) "clause " str str basisClaim* : command

elab_rules : command
  | `(command| clause $address:str $print:str $claims:basisClaim*) => do
    let read ← claims.mapM fun
      | `(basisClaim| | $start:str : $reason $[unlike $ids*]?) => do
        let other ← names (ids.getD #[]) "answer of the engine" (isPremise false)
        return { start := start.getString, reason := ← readReason reason, differs := other : Claim }
      | _ => throwUnsupportedSyntax
    if (clauses.getState (← getEnv)).any (·.address == address.getString) then
      throwErrorAt address "{address.getString} has its reasons already"
    modifyEnv (clauses.addEntry · ⟨address.getString, print.getString, read⟩)

end Basis
