import Front.Check.Place
import Front.Check.Loop
import Front.Check.Call

/-
`for x in source` (§3.7.3, §4.5.2).

The type of a loop variable comes from the source and the annotation.
The flow can go past the loop before the first round unless an item is
certain, and can leave from behind the body (§3.7.3 point 3).
-/

namespace Check
open Types CoreK Out
open Front (DeclView)

local infixr:60 " ≫ " => Step.seq

/-- Whether a loop can take an item or go past it. `count` reports separately. -/
def Step.asked (yes no : Way) (a b : Judge St Bool) : Step where
  run v s := s.forks yes no (a.run v s).1 (b.run v s).1 id id
  keeps h l := l.forks yes no (fun _ e => a.known h l e) (fun _ e => b.known h l e) id id

namespace Each

def intTy : View := .builtin .int

/-- An iterable object needs all three methods. `_iter_get` supplies the item type. -/
def own (c : Cx) (e : UInt32) (t : View) : Judge St View := do
  let init ← method "_iter_init" (some .bareArray)
  let next ← method "_iter_next" (some .bareArray)
  let get ← method "_iter_get"
  if init.result.ty ≠ .builtin .bool || next.result.ty ≠ .builtin .bool || get.result.ty = .void then none_ .loop
  return get.result
where
  none_ {α : Type} (why : Out.NoItems) : Judge St α := .refuse (.notIterable t.ty why) (c.at_ e)
  /-- The method takes an array, or without `array` a `Variant`. -/
  method (name : String) (array : Option Builtin := none) : Judge St Callee := do
    let found ← membersOf (← .fact (.name name)) t
    -- One of the engine is no method that a class has written: only a script or another language has them.
    let some (.script d x args) := (← Member.forAll c.site.decl found) <|> found.head? | none_ (.lacks name)
    if x.kind != .func || x.async || x.static then none_ .loop
    if !(← mayUse c.site d) then none_ .loop
    let k ← Call.ofFunction c e d x args false
    let wants : Ty := match array with | some b => .builtin b | none => .variant
    if k.least > 1 || (k.param 0).map TyN.ty != some wants then none_ .loop
    return k

/-- What the loop variable receives, before any conversion (§3.7.3). -/
def item (c : Cx) (e : UInt32) (t : View) : Judge St View := do
  match t with
  | .dict k _ => return k
  | .array t => return t
  | .builtin .bareDict | .builtin .bareArray => return .variant
  | .builtin .int | .builtin .string => return t
  | .builtin b => if let some e := b.elem? then return .builtin e
  | .param _ => Check.unwritten "flow" (c.at_ e)
  | .cls .. | .iface .. => return ← own c e t
  | _ => pure ()
  .refuse (.notIterable t.ty) (c.at_ e)

/-- The error at the type that is written, which no item can have. -/
def wrong (S T : Ty) (d : Diag) : Diag := if ["not_testable", "bad_target"].contains d.issue.code then { d with issue := .mismatch S T } else d

/-- `j`, whose reports `f` tells in other words. -/
def _root_.Out.Judge.told {α : Type} (f : Diag → Diag) (same : ∀ {d e : Diag}, d.key = e.key → (f d).key = (f e).key) (j : Judge St α) : Judge St α where
  run v s := let r := j.run v s; (r.1, r.2.map f)
  known h l e := j.known h l e
  quiet {v w s t} h l := by
    show fewer (List.map _ _) (List.map _ _)
    intro d m
    obtain ⟨e, i, rfl⟩ := List.mem_map.mp m
    obtain ⟨g, n, k⟩ := j.quiet h l e i
    exact ⟨_, List.mem_map.mpr ⟨g, n, rfl⟩, same k⟩

theorem wrong_key {S T : Ty} {d e : Diag} (h : d.key = e.key) : (wrong S T d).key = (wrong S T e).key := by
  have k : d.issue.code = e.issue.code := congrArg Prod.fst h
  unfold wrong
  rw [k]
  split
  · exact congrArg (_, ·) (congrArg Prod.snd h)
  · exact h

/-- `at_` is the type that is written. -/
def enter (c : Cx) (at_ : UInt32) (S T : View) : Judge St Unit := do
  if (← convert { at_ := c.at_ at_, Δ := c.Δ, is := S.ty, wants := T.ty } S.ty T.ty).isSome then return
  if S.ty = .variant && (T matches .builtin _ | .enum_ ..) then return
  if T matches .option _ then Check.unwritten "flow" (c.at_ at_)
  let (_, u) := S.under
  let some _ ← ((do Test.target c at_ T.ty; Test.probe c at_ u.ty T.ty : Judge St (Option Test.Probe))).told (wrong S.ty T.ty) wrong_key
    | .stop (.here (c.at_ at_))

/-- With an annotation each element of a literal is checked separately (§3.7.3).
Those without an implicit conversion must admit a test when the loop reaches them. -/
def checkItems (c : Cx) (t : View) : List Shape → Judge St Unit
  | [] => pure ()
  | s :: ss => do
    let one : Judge St Unit := do
      if ← Choice.fits c.Δ s t.ty then
        let _ ← fit c.where_ s t.ty
      else
        let u := (← together c.where_ s.at_ [s]).unnamed
        enter c s.at_ u t
        let _ ← fit c.where_ s u.ty
    let _ ← .both one (checkItems c t ss)

/-- The annotation, when present, constrains the item. -/
def variableType (c : Cx) (source : Judge St View) (type : Option (UInt32 × Judge St View)) : Judge St View := do
  let s ← source
  let some (at_, t) := type | return s
  let t ← t
  enter c at_ s t
  return t

/-! ## Whether there is an item -/

open Syntax in
/-- `some true`: at least one. `some false`: none. Else nobody knows (§3.7.3 point 3). -/
def some? (c : Cx) (e : Expr) : Judge St (Option Bool) :=
  match e with
  | .paren _ e => some? c e
  | .literal _ (.string s) => return some (!s.isEmpty)
  | .literal _ (.int n) => return some (n > 0)
  | .unary _ .negate (.literal ..) => return some false
  | .array _ es => return some (!es.isEmpty)
  | .dict _ es => return some (!es.isEmpty)
  | e => do
    if (← Test.loose e).isSome then return none
    match ← Test.worthOf c e with
    | .is (.int n) => return some (n > 0)
    | .is (.string s) => return some (!s.isEmpty)
    | .is .later => Check.unwritten "constants" (c.at_ e.id)
    | _ => return none

/-! ## Ranges -/

open Syntax in
/-- The number that `e` is, if that is known before the program runs. -/
def number (c : Cx) (e : Expr) : Judge St (Option Int) :=
  match e with
  | .paren _ e => number c e
  | .literal _ (.int n) => return some n.toInt
  | .unary _ .negate (.literal _ (.int n)) => return some (-n.toInt)
  | e => do
    if (← Test.loose e).isSome then return none
    match ← Test.worthOf c e with
    | .is (.int n) => return some n.toInt
    | .is .later => Check.unwritten "constants" (c.at_ e.id)
    | _ => return none

open Syntax in
/-- Whether a range with these ends and this step has a number in it. A step of 0 is an error where
it is known (§3.5.3). -/
def someIn (c : Cx) (first : Option Expr) (last : Expr) (step : Option Expr) : Judge St (Option Bool) := do
  let a ← match first with | some e => number c e | none => pure (some 0)
  let b ← number c last
  let s ← match step with | some e => number c e | none => pure (some 1)
  if let (some 0, some e) := (s, step) then .refuse .constFails (c.at_ e.id)
  let (some a, some b, some s) := (a, b, s) | return none
  return some (if s > 0 then a < b else a > b)

end Each

/-- A round introduces a fresh variable of the item type. -/
def Cx.each (c : Cx) (n : UInt32) (x : Option (NameId × UInt32)) (item : Judge St View)
    (count : Judge St (Option Bool)) (xs : List Loop.Assigned) (body : Step) : Step :=
  let after : Way := ⟨n, .after⟩
  let some_ : Way := ⟨n, .yes⟩
  let next : Way := ⟨n, .again⟩
  let round : Way := ⟨n, .no⟩
  let sure (f : Option Bool → Bool) : Judge St Bool := f <$> count.silent
  let declare := match x with
    | some (name, block) => Step.declareOpen { name, kind := .loop, node := n, block } (do return (← item, true))
    | none => Step.report (do let _ ← item)
  c.region after <|
    .report (do let _ ← count)
    ≫ c.region some_ (.asked some_ after (sure (· != some false)) (sure (· != some true)))
    ≫ c.loops n round c.inside.depth xs (
        c.region next (.scope (declare ≫ body) ≫ .leave next)
        ≫ .asked round ⟨n, .out⟩ (pure true) (pure true))
    ≫ .leave after

/-- `for x: type in e` at `n`, where `m` works `e` out. `literal`: it is one of an array. -/
def Cx.eachOf (c : Cx) (n : UInt32) (x : Option (NameId × UInt32)) (type : Option (UInt32 × Judge St View)) (e : UInt32) (m : Step)
    (literal : Bool) (count : Judge St (Option Bool)) (xs : List Loop.Assigned) (body : Step) : Step :=
  match type, literal with
  | some (_, t), true =>
    .want e ((fun t => some (.array t)) <$> t.silent) ≫ m ≫
      c.each n x (do
        let t ← t
        let .array _ items ← Step.shape e | .stop (.syntax e)
        Each.checkItems c t items
        return t) count xs body
  | _, _ =>
    c.valueFor e (pure none) m ≫
      c.each n x (Each.variableType c (do Each.item c e (← look (.type e))) type) count xs body

/-- `for x: type in range(first, last, step)` at `n`, without an array. Each of the three has its node and
the step that works it out. -/
def Cx.eachIn (c : Cx) (n : UInt32) (x : Option (NameId × UInt32)) (type : Option (UInt32 × Judge St View)) (first : Option (UInt32 × Step))
    (last : UInt32 × Step) (step : Option (UInt32 × Step)) (count : Judge St (Option Bool)) (xs : List Loop.Assigned) (body : Step) : Step :=
  let int : Judge St (Option View) := pure (some Each.intTy)
  let value : UInt32 × Step → Step := fun (e, m) => c.valueFor e int m
  first.elim .stay value ≫ value last ≫ step.elim .stay value ≫
    c.each n x (Each.variableType c (pure Each.intTy) type) count xs body

end Check
