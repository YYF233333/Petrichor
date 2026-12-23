/-
Runs the cases of tests/cases on the trees that are handed over, by the meaning alone, and
compares each run with one of the Core-E that is handed over with them.

    lake env lean --run Meaning/CasesMain.lean TREES CASES

TREES has a line for each program (`Handed.line`), CASES is the directory of the programs, as
tests/cases, or as random_pet.py writes them: a case without results counts for the comparison
alone. What the text leaves open (`Obs.anyOrder`) may come in any order. An error has to be of
the kind that the case names, and begin in the piece of the program that it quotes.

"The same" is said only of a program that the verifier accepts (`Report.accepted`): no breach, and
nothing in it outside of the slice. A run of a program with something outside is counted "in part",
and a program with a breach is not run. Every case is counted once, with why it was not run.

`Item` of tests/cases/lib prints `drop NAME` from a function that the slice does not have. Where a
program is handed over without it and marked so (`HandedFile.cut`), these lines of a case are held
to `Obs.gone`: the last hold goes, which is when the function would be called. Such results are
counted by themselves.
-/
import Meaning.Compare
import Meaning.Coverage

namespace Meaning.Cases
open CoreK (Value)

/-! ## Cases -/

structure Step where
  /-- §6.3.2.1 `none` where the host makes the object. -/
  call : Option (String × List Value)
  seen : List String := []

structure Case where
  line : Nat
  rules : String
  title : String
  steps : List Step := []
  /-- What this runner does not do. -/
  other : Option String := none

/-- A literal as a step writes it. -/
def value (s : String) : Option Value :=
  let digits := (s.replace "_" "").toList
  let (sign, digits) := match digits with | '-' :: ds => (true, ds) | ds => (false, ds)
  let nat (ds : List Char) : Nat := ds.foldl (fun n c => n * 10 + (c.toNat - 48)) 0
  if s == "true" || s == "false" then some (.bool (s == "true"))
  else if s == "INF" then some (.float (1.0 / 0.0 : Float).toBits)
  else if s == "-INF" then some (.float (-1.0 / 0.0 : Float).toBits)
  else if s == "NAN" then some (.float (0.0 / 0.0 : Float).toBits)
  else if s.startsWith "\"" && s.endsWith "\"" && 2 ≤ s.length then
    some (.text .string (String.ofList (s.toList.drop 1).dropLast))
  else if digits.isEmpty then none
  else if digits.all Char.isDigit then
    let n := nat digits
    some (.int (Int64.ofInt (if sign then -(n : Int) else n)))
  else match (String.ofList digits).splitOn "." with
    | [a, b] =>
      if a.toList.all Char.isDigit && b.toList.all Char.isDigit then
        let x := Float.ofScientific (nat (a.toList ++ b.toList)) true b.length
        some (.float (if sign then -x else x).toBits)
      else none
    | _ => none

/-- The arguments of a step, at the commas outside of quotes. -/
def split (s : String) : List String :=
  let (parts, last, _) := s.foldl (init := (([] : List String), "", false)) fun (parts, now, quoted) c =>
    if c == ',' && !quoted then (parts ++ [now], "", false) else (parts, now.push c, if c == '"' then !quoted else quoted)
  (parts ++ [last]).map (·.trimAscii.toString) |>.filter (!·.isEmpty)

/-- A line of a case behind `#> `. -/
def Case.add (c : Case) (s : String) : Case :=
  if s.startsWith "  " then
    let seen := (s.drop 2).toString
    match c.steps.reverse with
    | [] => { c with other := some "a line without a step" }
    | last :: before => { c with steps := (({ last with seen := last.seen ++ [seen] } : Step) :: before).reverse }
  else if s == "new" then { c with steps := c.steps ++ [{ call := none }] }
  else if s.startsWith "call " && s.endsWith ")" then
    match ((s.drop 5).dropEnd 1).toString.splitOn "(" with
    | name :: rest =>
      let args := (split ("(".intercalate rest)).map value
      if args.all Option.isSome then { c with steps := c.steps ++ [{ call := some (name, args.filterMap _root_.id) }] }
      else { c with other := some "an argument" }
    | [] => { c with other := some "a call" }
  else { c with other := some s }

/-- The cases of a program with steps. -/
def cases (text : String) : List Case :=
  let lines := (text.replace "\r" "").splitOn "\n"
  let (all, now) := lines.zipIdx.foldl (init := (([] : List Case), (none : Option Case))) fun (all, now) (l, i) =>
    if l.startsWith "#> " then
      let s := (l.drop 3).toString
      match now with
      | some c => (all, some (c.add s))
      | none => match s.splitOn ": " with
        | rules :: title :: rest => (all, some { line := i + 1, rules, title := ": ".intercalate (title :: rest) })
        | _ => (all, none)
    else (all ++ now.toList, none)
  (all ++ now.toList).filter fun c => !c.steps.isEmpty

/-! ## An `Item` that goes -/

/-- The function of tests/cases/lib/item.pet that shows when an `Item` goes, as it stands there. -/
def itemDrop : String := "func _notification(what: int) -> void:\n\tif what == NOTIFICATION_PREDELETE:\n\t\tprint(\"drop \", name)"

/-- A text without what an editor may change at the ends of its lines. -/
def plain (s : String) : String := (s.replace "\r" "").trimAscii.toString

/-- Whether the lines `drop NAME` of a case can be held to `Obs.gone`: only that function was cut, and out of that class, which is
otherwise what it is there, and no class has the function from it. `false`: nothing was cut. An error: something else was. -/
def dropsByGone (h : Handed) : Except String Bool :=
  match (h.files.zip h.program.files).filter (·.1.cut.isSome) with
  | [] => .ok false
  | [(f, trees)] =>
    if f.path != "lib/item.pet" || f.cut.map plain != some itemDrop then .error s!"something was cut out of {f.path}" else
    match trees.classes with
    | [c] =>
      let text := h.program.text
      let vars := c.vars.map fun v => (text v.head.name, v.ty == .builtin .string)
      if c.key != "script.Item" || vars != [("name", true)] || c.funcs.map (text ·.head.name) != ["_init"]
          || !(c.statics ++ c.consts).isEmpty || !trees.structs.isEmpty || !trees.outside.isEmpty then
        .error "lib/item.pet has another `Item`"
      else if h.program.classes.any (·.base == .script c.id) then .error "a class derives from `Item` and has the function too"
      else .ok true
    | _ => .error "lib/item.pet has another class"
  | _ => .error "something was cut out of several files"

/-! ## What a run shows -/

/-- §4.3.1.4 What a user sees, with what may come in any order. -/
inductive Shown where
  | line (s : String)
  | fault (kind : String) (loc : CoreK.Loc)
  | any (parts : List (List Shown))
  deriving Inhabited

mutual

/-- `drops`: an `Item` that goes says so, with its name as it was then. Nothing changes it after that: a statement holds every
object that it reaches (`Slot.locate`), so none is written that is gone. -/
def shown (drops : Bool) (w : World) : Obs → List Shown
  | .line s => (s.splitOn "\n").map .line
  | .fault kind loc => [.fault kind loc]
  | .gone n => match w.objects[n]? with
    | some o => if drops && o.cls == "script.Item" then match (o.slots.lookup ("script.Item", "name")).join with
        | some (.text _ s) => (s!"drop {s}".splitOn "\n").map .line
        | _ => [.line "drop, and no name"]
      else []
    | none => [.line "an object that is not there is gone"]
  | .made .. | .prop .. => []
  | .anyOrder parts => [.any (shownParts drops w parts)]

def shownAll (drops : Bool) (w : World) : List Obs → List Shown
  | [] => []
  | o :: os => shown drops w o ++ shownAll drops w os

def shownParts (drops : Bool) (w : World) : List (List Obs) → List (List Shown)
  | [] => []
  | p :: ps => shownAll drops w p :: shownParts drops w ps

end

/-- Whether an error at `loc` is the one that a case quotes as `piece`. -/
abbrev Places := CoreK.Loc → String → Bool

/-- What is left of the lines of a case behind what a run shows, in every order that is open. -/
def eat (at_ : Places) : Nat → List Shown → List String → List (List String)
  | 0, _, _ => []
  | _, [], ls => [ls]
  | fuel + 1, .line s :: rest, l :: ls => if s == l then eat at_ fuel rest ls else []
  | fuel + 1, .fault kind loc :: rest, l :: ls =>
    match (l.dropEnd 1).toString.splitOn " at `" with
    | k :: piece => if (k == "! " ++ kind || k == "! ?") && at_ loc (" at `".intercalate piece) then eat at_ fuel rest ls else []
    | [] => []
  | fuel + 1, .any parts :: rest, ls =>
    if parts.isEmpty then eat at_ fuel rest ls else
    (List.range parts.length).flatMap fun i =>
      (eat at_ fuel (parts[i]?.getD []) ls).flatMap fun ls => eat at_ fuel (.any (parts.eraseIdx i) :: rest) ls
  | _, _ :: _, [] => []

/-- As a case writes it. -/
partial def write (quote : CoreK.Loc → String) : Shown → List String
  | .line s => [s]
  | .fault kind loc => [s!"! {kind} at {quote loc}"]
  | .any parts => ["any order {"] ++ parts.flatMap (fun p => p.flatMap (write quote) ++ ["|"]) ++ ["}"]

/-! ## Programs -/

/-- The place in bytes where `piece` stands in the program outside of its comments, and its end. -/
def find (text piece : String) : Option (Nat × Nat) :=
  let n := piece.utf8ByteSize
  let rec go (start : Nat) : List String → Option (Nat × Nat)
    | [] => none
    | l :: ls =>
      let behind := go (start + l.utf8ByteSize + 1) ls
      if l.trimAsciiStart.startsWith "#" then behind else match l.splitOn piece with
        | before :: _ :: _ => some (start + before.utf8ByteSize, start + before.utf8ByteSize + n)
        | _ => behind
  -- A piece of several lines is searched in the whole text.
  if piece.contains '\n' then match text.splitOn piece with
    | before :: _ :: _ => some (before.utf8ByteSize, before.utf8ByteSize + n)
    | _ => none
  else go 0 (text.splitOn "\n")

inductive Answer where
  | same
  | differs (want got : List String)
  /-- The case is not of the slice, or the trees lack something. -/
  | notRun (why : String)
  deriving Repr

/-- §6.3.2.1d The arguments of the host as the parameters take them. -/
def arguments (p : Program) (name : String) (args : List Value) : Option (List Value) := do
  let c ← p.classes.head?
  let f ← (p.supers c).findSome? fun d => d.funcs.find? (p.text ·.head.name == name)
  if f.params.length != args.length then none else
  (f.params.zip args).mapM fun (x, v) => received x.ty v

/-- Why the host cannot take a step, if it cannot. -/
def absent (p : Program) (name : String) (args : List Value) : Option String :=
  if (arguments p name args).isSome then none else some s!"no tree of `{name}` that takes these arguments"

/-- The steps of a case for the comparison, which begin with the object of the program's class, or why there are none. -/
def Case.hosts (c : Case) (p : Program) : Except String (List HostStep) := do
  if let some what := c.other then throw s!"the step `{what}`"
  let steps ← c.steps.mapM fun s => match s.call with
    | none => pure HostStep.new
    | some (f, args) => match arguments p f args with
      | some vs => pure (.call f vs)
      | none => throw ((absent p f args).getD "")
  return if (c.steps.head?.map (·.call.isNone)).getD false then steps else .new :: steps

/-- One case, from a new world on. -/
def Case.run (c : Case) (p : Program) (drops : Bool) (at_ : Places) (quote : CoreK.Loc → String) : Answer :=
  match c.other with
  | some what => .notRun s!"the step `{what}`"
  | none =>
    let steps := if (c.steps.head?.map (·.call.isNone)).getD false then c.steps else { call := none } :: c.steps
    go steps p.start none
where
  go : List Step → World → Option Value → Answer
    | [], _, _ => .same
    | s :: rest, w, root =>
      let step := match s.call with
        | none => some HostStep.new
        | some (f, args) => (arguments p f args).map (.call f)
      match step with
      | none => .notRun ((s.call.bind fun (f, args) => absent p f args).getD "")
      | some step => match p.step { w with log := #[] } root step with
        | .error (.later what) => .notRun what
        | .error .fault => .notRun "a fault"
        | .ok (w, root) =>
          let seen := shownAll drops w w.log.toList
          -- What the first object shows as it is made counts only where the case has the step.
          if s.call.isNone && s.seen.isEmpty && c.steps.length < rest.length + 1 then go rest w root
          else if (eat at_ 10000 seen s.seen).any (·.isEmpty) then go rest w root
          else .differs s.seen (seen.flatMap (write quote))

/-! ## The count -/

/-- §1.4.1.2a What the verifier says of a program. -/
inductive Standing where
  | accepted
  /-- Nothing is wrong in what was compared, but something was not: why, for each. -/
  | outside (why : List String)
  | breach (rules : List String)
  /-- The line cannot be read, or has no file. -/
  | unread (why : String)
  deriving Repr

def standing (r : Report) : Standing :=
  if r.accepted then .accepted
  else if r.breaches.isEmpty then .outside (r.outside.map (·.why))
  else .breach (r.breaches.map fun b => s!"{b.rule} at {b.file}:{b.node}")

/-- What came of the runs of one case, on the trees and against Core-E. `none`: the case has no results to hold the trees to. -/
structure Outcome where
  case_ : Case
  tree : Option Answer
  core : Compare.Answer

/-- A program with all its cases. -/
structure Verdict where
  name : String
  standing : Standing
  /-- `drop NAME` is held to `Obs.gone`. -/
  marked : Bool := false
  outcomes : List Outcome := []
  items : Nat := 0
  compared : Nat := 0

/-- All that is said of a program, from what was handed over and the text of its first file. -/
def judge (h : Handed) (text : String) : Verdict :=
  let text := text.replace "\r" ""
  let report := h.program.reportOf (h.files.map (·.source))
  let drops := dropsByGone h
  let stands := match standing report, drops with
    | .accepted, .error why => .outside [why]
    | .outside whys, .error why => .outside (whys ++ [why])
    | s, _ => s
  let marked := drops matches .ok true
  -- What the engine calls by itself can print, and the tree does not have it.
  let called := (report.outside.map (·.why)).find? (·.startsWith "the engine calls")
  -- What an object of such a class has and who holds it, nothing here says.
  let beyond := h.program.classes.findSome? fun c =>
    (h.program.native (.script c.id)).filter fun n => (engineClasses.lookup n).isNone
  let unknown := (called.map fun why => s!"{why}, and the tree leaves it out").orElse fun _ =>
    beyond.map fun n => s!"a class extends {n}"
  let v : Verdict := { name := h.name, standing := stands, marked, items := report.items, compared := report.compared }
  match h.files.head?, stands with
  | none, _ => { v with standing := .unread "no file" }
  | some _, .breach rules =>
    -- Trees that break a rule mean nothing, so nothing is run.
    let why := s!"the verifier refuses the program: {rules}"
    { v with outcomes := (cases text).map fun c => { case_ := c, tree := some (.notRun why), core := .notRun why } }
  | some first, _ =>
    let byte (loc : CoreK.Loc) := (first.starts.find? (·.place == loc)).map (·.byte)
    let at_ (loc : CoreK.Loc) (piece : String) : Bool :=
      match byte loc, find text piece with
      | some b, some (first, stop) => first ≤ b && b < stop
      | _, _ => false
    let quote (loc : CoreK.Loc) := match byte loc with
      | some b => s!"byte {b}, line {((String.fromUTF8! (text.toUTF8.extract 0 b)).splitOn "\n").length}, {reprStr loc}"
      | none => reprStr loc
    { v with outcomes := (cases text).map fun c =>
      { case_ := c
        tree := if c.steps.all (·.seen.isEmpty) then none else some (match unknown with
          | some why => .notRun why
          | none => c.run h.program marked at_ quote)
        core := match beyond, c.hosts h.program with
          | some n, _ => .notRun s!"a class extends {n}"
          | none, .error why => .notRun why
          | none, .ok steps => Compare.Handed.compare h steps } }

/-- What is counted of the runs of one kind. A run of a program that is not accepted has names of its own. -/
structure Row where
  same : Nat := 0
  differs : Nat := 0
  /-- Of the comparison: only the places of errors differ. -/
  places : Nat := 0
  partSame : Nat := 0
  partDiffers : Nat := 0
  partPlaces : Nat := 0
  notRun : Nat := 0
  why : Coverage.Counts := []
  deriving Repr

/-- What a run gave, whatever it was. -/
inductive Gave where
  | same | differs | places
  | notRun (why : String)

def Row.add (r : Row) (accepted : Bool) : Gave → Row
  | .notRun why => { r with notRun := r.notRun + 1, why := r.why.add why }
  | .same => if accepted then { r with same := r.same + 1 } else { r with partSame := r.partSame + 1 }
  | .differs => if accepted then { r with differs := r.differs + 1 } else { r with partDiffers := r.partDiffers + 1 }
  | .places => if accepted then { r with places := r.places + 1 } else { r with partPlaces := r.partPlaces + 1 }

def Row.runs (r : Row) : Nat := r.same + r.differs + r.places + r.partSame + r.partDiffers + r.partPlaces + r.notRun

structure Total where
  accepted : Nat := 0
  outside : Nat := 0
  breach : Nat := 0
  unread : Nat := 0
  /-- Why something was not compared, by item. -/
  left : Coverage.Counts := []
  cases : Row := {}
  /-- The cases of programs in which `drop NAME` is held to `Obs.gone`. -/
  marked : Row := {}
  core : Row := {}
  items : Nat := 0
  compared : Nat := 0
  /-- Of the accepted programs alone. -/
  coverage : Coverage.Report := {}

def Total.add (t : Total) (v : Verdict) : Total :=
  let t := { t with items := t.items + v.items, compared := t.compared + v.compared }
  let (t, ok) := match v.standing with
    | .accepted => ({ t with accepted := t.accepted + 1 }, true)
    | .outside why => ({ t with outside := t.outside + 1, left := why.foldl (·.add ·) t.left }, false)
    | .breach _ => ({ t with breach := t.breach + 1 }, false)
    | .unread _ => ({ t with unread := t.unread + 1 }, false)
  v.outcomes.foldl (init := t) fun t o =>
    let gave := o.tree.map fun
      | .same => Gave.same
      | .differs .. => .differs
      | .notRun why => .notRun why
    let t := match gave with
      | none => t
      | some g => if v.marked then { t with marked := t.marked.add ok g } else { t with cases := t.cases.add ok g }
    let core := t.core.add ok (match o.core with
      | .same => .same
      | .differs .. => .differs
      | .places .. => .places
      | .notRun why => .notRun why)
    { t with core }

/-- Something accepted ran and gave the same, and nothing at all is wrong. What was not run or lies outside is no fault, but alone
it is no success either. -/
def Total.good (t : Total) : Bool :=
  0 < t.cases.same + t.marked.same + t.core.same && t.breach + t.unread == 0
    && [t.cases, t.marked, t.core].all fun r => r.differs + r.places + r.partDiffers + r.partPlaces == 0

def Row.lines (r : Row) (what : String) : List String :=
  [s!"{what}: {r.runs}, of these on accepted programs: {r.same} the same, {r.differs} differ, {r.places} with other places of errors",
   s!"  in part, on programs with something outside: {r.partSame} without a difference, {r.partDiffers} differ, {r.partPlaces} with other places of errors",
   s!"  not run: {r.notRun}"] ++ r.why.map fun (why, n) => s!"    {n} {why}"

def Total.lines (t : Total) : List String :=
  [s!"programs: {t.accepted} accepted, {t.outside} with something outside, {t.breach} refused, {t.unread} not read",
   s!"items: {t.items}, of these {t.compared} with nothing outside in them"]
    ++ t.left.map (fun (why, n) => s!"  outside {n}: {why}")
    ++ t.cases.lines "cases with results" ++ t.marked.lines "cases with `drop NAME` held to when the last hold goes" ++ t.core.lines "against Core-E" ++ t.coverage.lines

/-- What there is to look at in a program. -/
def Verdict.lines (v : Verdict) : List String :=
  let part := if v.standing matches .accepted then "" else " in part"
  (match v.standing with
    | .accepted => [s!"accepted {v.name}"]
    | .outside why => [s!"outside {v.name}: {why}"]
    | .breach rules => [s!"REFUSED {v.name}: {rules}"]
    | .unread why => [s!"UNREAD {v.name}: {why}"])
  ++ v.outcomes.flatMap fun o =>
    let at_ := s!"{v.name}:{o.case_.line} {o.case_.rules}"
    (match o.tree with
      | none => []
      | some .same => [s!"{if part == "" then "same" else "no difference" ++ part} {at_}"]
      | some (.differs want got) => [s!"DIFFERS{part} {at_}: {o.case_.title}\n  want {want}\n  got  {got}"]
      | some (.notRun why) => [s!"not run {at_}: {why}"])
    ++ match o.core with
      | .same => []
      | .differs what n tree core => [s!"OTHER {what}{part} {at_}, step {n}\n  tree   {tree}\n  Core-E {core}"]
      | .places n tree core => [s!"PLACE{part} {at_}, step {n}\n  tree   {tree}\n  Core-E {core}"]
      | .notRun why => [s!"not compared {at_}: {why}"]

end Meaning.Cases
