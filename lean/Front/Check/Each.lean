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

/-- Each index refers to the current array, including items appended by the body. -/
def array (t : Ty) : IterSource :=
  .indexed (box := .array t) (elem := t) (Builtin.of1 (Library.array_size t) (.arg 0))
    (Builtin.indexArray t).read

/-- What the loop variable receives before any conversion (§3.7.3). -/
def item (c : Cx) (e : UInt32) (t : View) : Judge St Iteration := do
  match t with
  | .dict k v =>
    let keys : Form [.dict k.ty v.ty] (.array k.ty) := Builtin.of1 (Library.dict_keys k.ty v.ty) (.arg 0)
    return { type := k, source := .keys keys }
  | .array t => return { type := t, source := array t.ty }
  | .builtin .bareDict => return { type := .variant, source := .keys Builtin.rawKeys }
  | .builtin .bareArray =>
    let size : Form [.builtin .bareArray] Builtin.int :=
      Builtin.of1 (Library.array_size .variant) (Builtin.of1 Builtin.asArray (.arg 0))
    return { type := .variant, source := .indexed size Builtin.indexBare.read }
  | .builtin .int => return { type := t, source := .count }
  | .builtin .string =>
    let size : Form [Builtin.string] Builtin.int := Builtin.of1 Library.text_length (.arg 0)
    return { type := t, source := .indexed size (Builtin.of2 Library.text_at (.arg 0) (.arg 1)) }
  | .builtin b => if let some a := b.elem? then
      let size : Form [.builtin b] Builtin.int := Builtin.of1 (Library.packed_size (.builtin b)) (.arg 0)
      return { type := .builtin a, source := .indexed size (Builtin.indexPacked b a).read }
  | .param _ => Check.unwritten "flow" (c.at_ e)
  | .cls .. | .iface .. => return { type := ← own c e t, source := .custom }
  | _ => pure ()
  .refuse (.notIterable t.ty) (c.at_ e)

/-- The error at the type that is written, which no item can have. -/
def wrong (S T : Ty) (d : Diag) : Diag := if ["not_testable", "bad_target"].contains d.issue.code then { d with issue := .mismatch S T } else d

/-- `j`, whose reports `f` tells in other words. -/
def _root_.Out.Judge.told {α : Type} (f : Diag → Diag) (j : Judge St α) : Judge St α where
  run v s := let r := j.run v s; (r.1, r.2.map f)

section
open _root_.Check.Builtin (int float of1 of2)

/-- §6.1.2 permits integral floats in the signed 64-bit range only. Check
the range before truncating, and compare to the original without rounding. -/
def receivedInt : Form [float] int :=
  let lo : Form [float] Builtin.bool := of2 Library.leIntFloat (.int (-9223372036854775808)) (.arg 0)
  let hi : Form [float] Builtin.bool := of2 Library.leFloatInt (.arg 0) (.int 9223372036854775807)
  let exact : Form [float, int] int :=
    .case (of2 Library.eqIntFloat (.arg 1) (.arg 0)) .bool (.raise "CastFailed" (.cons (.arg 1) .nil))
  .case (.if_ lo hi (.bool false)) .bool
    (.raise "CastFailed" (.cons (.keep (of1 Library.intOfFloat (.arg 0)) exact) .nil))

/-- Test the native kind before applying its selected conversion. -/
def fromKind {s t : Ty} (how : Form [s] t) (other : Form [.variant] t) : Form [.variant] t :=
  .case (of1 (Library.variant_as s) (.arg 0)) .option
    (.cons other (.cons (.on (.cons (.arg 1) .nil) how) .nil))

def receiveInt : Form [.variant] int :=
  fromKind receivedInt (Builtin.promised "CastFailed" (of1 (Library.variant_as int) (.arg 0)))

def receive : (t : Ty) → Judge St (Form [.variant] t)
  | .builtin .int => pure receiveInt
  | .enum_ (.engine ..) [] => pure (.openEnum receiveInt)
  | t => do
    let mut result : Form [.variant] t := Builtin.promised "CastFailed" (of1 (Library.variant_as t) (.arg 0))
    for (_, b) in Front.builtinNames do
      if let some h ← widen (.builtin b) t then result := fromKind h.unary result
    return result

end

/-- `at_` is the type that is written. -/
def enter (c : Cx) (at_ : UInt32) (S T : View) : Judge St ItemStep := do
  if let some h ← convert { at_ := c.at_ at_, Δ := c.Δ, is := S.ty, wants := T.ty } S.ty T.ty then return .convert h
  if S.ty = .variant && (T matches .builtin _ | .enum_ ..) then return .receive (← receive T.ty)
  if T matches .option _ then Check.unwritten "flow" (c.at_ at_)
  let (_, u) := S.under
  let some p ← ((do Test.target c at_ T.ty; Test.probe c at_ u.ty T.ty : Judge St (Option Probe))).told (wrong S.ty T.ty)
    | .stop (.here (c.at_ at_))
  let ours := match u with
    | .cls (.script _) _ | .iface .. => true
    | _ => false
  return .test (p matches .sure) ours

/-- With an annotation each element of a literal is checked separately (§3.7.3).
Those without an implicit conversion must admit a test when the loop reaches them. -/
def checkItems (c : Cx) (t : View) : (ss : List Shape) → Judge St (IterItems ss)
  | [] => pure .nil
  | s :: ss => do
    let one : Judge St ((u : Ty) × Build s u × ItemStep) := do
      if ← Choice.fits c.Δ s t.ty then return ⟨t.ty, ← fit c.where_ s t.ty, .same⟩
      let u := (← together c.where_ s.at_ [s]).unnamed
      let step ← enter c s.at_ u t
      return ⟨u.ty, ← fit c.where_ s u.ty, step⟩
    let (⟨_, b, step⟩, xs) ← .both one (checkItems c t ss)
    return .cons b step xs

/-- The ordinary common-type builds of a literal without an annotation. -/
def commonItems {t : Ty} : {ss : List Shape} → BuildAll ss t → IterItems ss
  | _, .nil => .nil
  | _, .cons b rest => .cons b .same (commonItems rest)

def literalSource : {s : Shape} → {t : Ty} → Build s t → Option IterSource
  | _, _, .array _ bs => some (.literal (commonItems bs))
  | _, _, _ => none

/-- The annotation, when present, constrains the item. -/
def variableType (c : Cx) (source : Judge St Iteration) (type : Option (UInt32 × Judge St View)) : Judge St Iteration := do
  let s ← source
  let some (at_, t) := type | return s
  let t ← t
  return { s with type := t, step := ← enter c at_ s.type t }

/-! ## Whether there is an item -/

open Syntax in
/-- What a literal says of that. -/
def ofLiteral : Expr → Option Bool
  | .paren _ e => ofLiteral e
  | .literal _ (.string s) => some !s.isEmpty
  | .literal _ (.int n) => some (n > 0)
  | .unary _ .negate (.literal ..) => some false
  | .array _ es => some !es.isEmpty
  | .dict _ es => some !es.isEmpty
  | _ => none

open Syntax in
/-- `some true`: at least one. `some false`: none. Else nobody knows (§3.7.3 point 3). -/
def some? (c : Cx) (e : Expr) : Judge St (Option Bool) := do
  if let some b := ofLiteral e then return some b
  if (← Test.loose e).isSome then return none
  match ← Test.worthOf c e with
  | .is (.int n) => return some (n > 0)
  | .is (.string s) => return some (!s.isEmpty)
  | .is (.array _ xs) | .is (.parts _ xs) =>
    return if (← look (.trace e.id)).const then some (!xs.isEmpty) else none
  | .is (.dict _ xs) => return if (← look (.trace e.id)).const then some (!xs.isEmpty) else none
  | .is .later => Check.unwritten "constants" (c.at_ e.id)
  | _ => return none

/-! ## Ranges -/

open Syntax in
/-- The number that a literal is. -/
def numberOf : Expr → Option Int
  | .paren _ e => numberOf e
  | .literal _ (.int n) => some n.toInt
  | .unary _ .negate (.literal _ (.int n)) => some (-n.toInt)
  | _ => none

open Syntax in
/-- The number that `e` is, if that is known before the program runs. -/
def number (c : Cx) (e : Expr) : Judge St (Option Int) := do
  if let some n := numberOf e then return some n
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
def Cx.each (c : Cx) (n : UInt32) (x : Option (NameId × UInt32)) (item : Judge St Iteration)
    (count : Judge St (Option Bool)) (xs : List Loop.Assigned) (body : Step) : Step :=
  let after : Way := ⟨n, .after⟩
  let some_ : Way := ⟨n, .yes⟩
  let next : Way := ⟨n, .again⟩
  let round : Way := ⟨n, .no⟩
  let mark := Step.put count fun r s => s.put n { s.slot n with
    outcome := r.map fun first => (first != some false, first != some true) }
  let select := Step.put item fun r s => s.put n { s.slot n with iteration := r }
  let declare := match x with
    | some (name, block) => Step.declareOpen { name, kind := .loop, node := n, block } (do return ((← look (.iteration n)).type, true))
    | none => Step.stay
  c.region after <|
    mark
    ≫ c.region some_ (.asked some_ after (Prod.fst <$> look (.outcome n)) (Prod.snd <$> look (.outcome n)))
    ≫ c.loops n round c.inside.depth xs (
        c.region next (.scope (select ≫ declare ≫ body) ≫ .leave next)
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
        return { type := t, source := .literal (← Each.checkItems c t items) }) count xs body
  | _, _ =>
    let source : Judge St Iteration := do
      let result ← Each.item c e (← look (.type e))
      if literal then
        if let .made made ← look (.got e) then
          if let some xs := Each.literalSource made.build then return { result with source := xs }
      return result
    c.valueFor e (pure none) m ≫ c.each n x (Each.variableType c source type) count xs body

/-- `for x: type in range(first, last, step)` at `n`, without an array. Each of the three has its node and
the step that works it out. -/
def Cx.eachIn (c : Cx) (n : UInt32) (x : Option (NameId × UInt32)) (type : Option (UInt32 × Judge St View)) (first : Option (UInt32 × Step))
    (last : UInt32 × Step) (step : Option (UInt32 × Step)) (count : Judge St (Option Bool)) (xs : List Loop.Assigned) (body : Step) : Step :=
  let int : Judge St (Option View) := pure (some Each.intTy)
  let value : UInt32 × Step → Step := fun (e, m) => c.valueFor e int m
  first.elim .stay value ≫ value last ≫ step.elim .stay value ≫
    c.each n x (Each.variableType c (pure { type := Each.intTy, source := .range }) type) count xs body

end Check
