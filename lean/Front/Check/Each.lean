import Front.Check.Place
import Front.Check.Loop
import Front.Check.Call

/-
`for x in source` (§3.7.3, §4.5.2).

The loop keeps what it goes through and a place in it as locals that no name of a program means
(`Each.source`, `Each.index`), so the head of the loop takes them for what they are: the one stays, the
other changes. Each round asks whether there is an item at the place, takes it, moves the place on,
and then runs the body.

If it is known that there is an item, the loop asks behind the body instead (§3.7.3 point 3). So what
the body has assigned is assigned behind the loop, and nothing knows of a way around it.
-/

namespace Check
open Types CoreK Out
open Front (DeclView)

local infixr:60 " ≫ " => Step.seq

/-! ## Steps on locals that the loop has for itself -/

/-- The local `d` of the type that was found, with what is found beside it. -/
def ofType {α : View → Type} (d : LocalDecl) (x : Known ((t : View) × α t)) : Local :=
  { decl := d, type := x.map (·.1), constant := .error (.syntax d.node), alias := .ok none }

theorem ofType_le {α : View → Type} (d : LocalDecl) {x y : Known ((t : View) × α t)} (h : ∀ a, x = .ok a → y = .ok a) :
    Local.Le (ofType d x) (ofType d y) where
  decl := rfl
  type i e := by
    cases x with
    | error r => simp [ofType, Except.map] at e
    | ok a => rw [h a rfl]; exact e
  constant _ e := e
  alias _ e := e

/-- A new local of the type that `j` finds, which is what `code` gives: a variable, or another name for
one that stays. -/
def Step.brings (d : LocalDecl) {α : View → Type} (j : Judge St ((t : View) × α t))
    (code : (t : View) → α t → DeclView → St → W (Option Any)) : Step where
  run v s :=
    let (x, ds) := j.run v s
    let bare := { s with code := {} }
    let val := s.emit (match x with
      | .ok ⟨t, a⟩ => code t a v bare
      | .error _ => pure none : W (Option Any))
    (val.2.declare (ofType d x) { empty := .ok false, held := .ok {} } val.1).say ds
  keeps h l :=
    St.Le.say (St.Le.declare (l.emit _ _) (ofType_le d fun _ e => j.known h l e) (fun _ e => e) (fun _ e => e) _ _) (j.quiet h l)

/-- The code goes on with other names for what the locals have, and nothing else changes. -/
def Step.recalled (f : DeclView → St → W Flow.Called) : Step where
  run v s :=
    let bare := { s with code := {} }
    let r := s.emit (f v bare)
    r.2.mapFlow (·.revalue r.1)
  keeps _ l := (l.emit _ _).mapFlow fun k => k.revalue _ _

/-- The two ways of a question that only the loop asks. `yes` and `no` can each be known not to be
taken. -/
def Step.asked (n : UInt32) (yes no : Way) (a b : Judge St Bool) (code : DeclView → St → W (Option (Val (.builtin .bool)))) : Step where
  run v s :=
    let x := (a.run v s).1
    let y := (b.run v s).1
    let bare := { s with code := {} }
    let js := s.emit (do
      match x, y with
      | .ok true, .ok false => return ((← modifyGet (·.leave)).toList, [])
      | .ok false, .ok true => return ([], (← modifyGet (·.leave)).toList)
      | _, _ =>
        let e : Code := match ← code v bare with | some x => .atom x.x.atom | none => .gap (.syntax n) []
        match ← modifyGet (·.split e [("true", []), ("false", [])]) with
        | some [p, q] => return ([p], [q])
        | _ => return ([], []) : W (List Emit.Jump × List Emit.Jump))
    js.2.forks yes no x y id id js.1
  keeps h l := (l.emit _ _).forks yes no (fun _ e => a.known h l e) (fun _ e => b.known h l e) id id _ _

namespace Each

/-- What the loop goes through. No name of a program has these numbers. -/
def source : NameId := 0xFFFFFFFF
/-- Where it is. -/
def index : NameId := 0xFFFFFFFE
/-- The step of a range that has one. -/
def by_ : NameId := 0xFFFFFFFD

def intTy : View := .builtin .int

/-- The value of a local of the loop. -/
def valued (s : St) (x : NameId) : Option Any := (s.names.getD x []).head?.bind fun y => s.flow.vals.getD y none

def typed (x : NameId) : Judge St View := do
  let some y ← look (.named x) | .stop unset.reason
  look (.declared y)
where
  unset.reason : Reason := .syntax 0xFFFFFFFF

/-! ## What can be gone through -/

/-- An `of`, as a loop goes through it. -/
structure Items (of : Ty) where
  type : View
  has  : Form [of, .builtin .int] (.builtin .bool)
  item : Form [of, .builtin .int] type.ty

open Builtin (of1 of2 asArray) in
def items : (t : View) → Option (Items t.ty)
  | .builtin b => match b with
    | .int => some { type := intTy, has := of2 (core .ltInt) (.arg 1) (.arg 0), item := .arg 1 }
    | .string => some { type := .builtin .string, has := of2 (core .ltInt) (.arg 1) (of1 Library.text_length (.arg 0)), item := of2 Library.text_at (.arg 0) (.arg 1) }
    | .bareArray => some {
        type := .variant
        has := of2 (core .ltInt) (.arg 1) (of1 (Library.array_size · .variant) (of1 asArray (.arg 0)))
        item := of2 (Library.array_at · .variant) (of1 asArray (.arg 0)) (.arg 1) }
    | b => b.elem?.map fun e => {
        type := .builtin e
        has := of2 (core .ltInt) (.arg 1) (of1 (Library.packed_size · (.builtin b)) (.arg 0))
        item := of2 (Library.packed_at · (.builtin b) (.builtin e)) (.arg 0) (.arg 1) }
  | .array t => some {
      type := t
      has := of2 (core .ltInt) (.arg 1) (of1 (Library.array_size · t.ty) (.arg 0))
      item := of2 (if Builtin.isPacked t.ty then (Library.packed_item · t.ty) else (Library.array_at · t.ty)) (.arg 0) (.arg 1) }
  | _ => none

/-- What the loop keeps of a source: of a dictionary its keys, as they are when it begins. -/
def state (c : Cx) (e : UInt32) : View → Judge St View
  | .dict k _ => return .array k
  | .builtin .bareDict => return .array .variant
  | t@(.cls ..) | t@(.iface ..) | t@(.param _) => do let _ := t; Check.unwritten "flow" (c.at_ e)
  | t => if (items t).isSome then return t else .refuse (.notIterable t.ty) (c.at_ e)

/-- The keys of the dictionary `d`. -/
def keys (c : Cx) (e : UInt32) (t : View) (d : Any) : W (Option Any) := do
  let some k := (Builtin.methods d.1 Front.Word.keys).head? | return none
  return (← Call.write c e { target := .oneOf [k], params := [], least := 0, result := t } (some d) []).map (Sigma.mk _)

/-! ## The variable -/

/-- How an `S` becomes a `T` that is written for the variable (§3.7.3 point 2). -/
inductive Enter (S T : Ty) : Type where
  | how (h : How S T)
  /-- What a `Variant` holds, as from the engine (§6.1.2 point 1). -/
  | decode (h : S = .variant)
  /-- As `x as T`, where `None` is an error of the program. -/
  | asks (u : Ty) (p : Test.Probe u T)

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
def enter (c : Cx) (at_ : UInt32) (S T : View) : Judge St (Enter S.ty T.ty) := do
  if let some h ← convert { at_ := c.at_ at_, Δ := c.Δ, is := S.ty, wants := T.ty } S.ty T.ty then return .how h
  if h : S.ty = .variant then
    if T matches .builtin _ | .enum_ .. then return .decode h
  -- Some layers of the item go, and some stay.
  if T matches .option _ then Check.unwritten "flow" (c.at_ at_)
  let (_, u) := S.under
  let some p ← ((do Test.target c at_ T.ty; Test.probe c at_ u.ty T.ty : Judge St (Option (Test.Probe u.ty T.ty)))).told (wrong S.ty T.ty) wrong_key
    | .stop (.here (c.at_ at_))
  return .asks u.ty p

def Enter.run (c : Cx) (loc : CoreK.Loc) {S T : Ty} (x : Val S) : Enter S T → W (Option (Val T))
  | .how h => some <$> h.run c.N loc x
  | .decode h => do
    let y ← (Library.value_decode c.N T).run c.N (.cons (h ▸ x) .nil) loc
    let f : Form [.result T c.N.conversionError] T := .case (.arg 0) (fun _ => .result) (.cons (.arg 1) (.raise "CastFailed" .nil))
    some <$> f.run c.N loc (.cons y .nil)
  | .asks _ p => do
    let y ← Test.asCode c.N loc p S x
    let f : Form [.option T] T := .case (.arg 0) (fun _ => .option) (.raise "CastFailed" (.cons (.arg 1) .nil))
    some <$> f.run c.N loc (.cons y .nil)

/-- The type of the variable, and how an item becomes that. `type` is what is written, at `at_`. -/
def item (c : Cx) (type : Option (UInt32 × Judge St View)) : Judge St ((t : View) × (of : View) × (e : Items of.ty) × Enter e.type.ty t.ty) := do
  let of ← typed source
  let some e := items of | .stop (.syntax 0xFFFFFFFF)
  match type with
  | none => return ⟨e.type, of, e, .how .same⟩
  | some (at_, t) =>
    let t ← t
    return ⟨t, of, e, ← enter c at_ e.type t⟩

/-- The item at the place where the loop is. -/
def take (c : Cx) (loc : CoreK.Loc) (t : View) (a : (of : View) × (e : Items of.ty) × Enter e.type.ty t.ty) (s : St) : W (Option Any) := do
  let ⟨of, e, how⟩ := a
  let (some s, some i) := ((valued s source).bind (·.2.checked of.ty), (valued s index).bind (·.2.checked (.builtin .int))) | return none
  return (← how.run c loc (← e.item.run c.N loc (.cons s (.cons i .nil)))).map (Sigma.mk _)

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

/-- The place is one that the source has. -/
def has (c : Cx) (loc : CoreK.Loc) (v : DeclView) (s : St) : W (Option (Val (.builtin .bool))) := do
  let (.ok of, _) := (typed source).run v s | return none
  let some e := items of | return none
  let (some x, some i) := ((valued s source).bind (·.2.checked of.ty), (valued s index).bind (·.2.checked (.builtin .int))) | return none
  some <$> e.has.run c.N loc (.cons x (.cons i .nil))

/-- The places of the loop, all of them numbers. -/
def places (s : St) : (xs : List NameId) → Option (Vals (xs.map fun _ => (.builtin .int : Ty)))
  | [] => some .nil
  | x :: xs => do return .cons (← (← valued s x).2.checked _) (← places s xs)

/-- The next place, by what `f` makes of these. -/
def onward (c : Cx) (loc : CoreK.Loc) (xs : List NameId) (f : Form (xs.map fun _ => .builtin .int) (.builtin .int)) (s : St) : W Flow.Called := do
  let same := Meet.calledOn s.flow
  let some y := (s.names.getD index []).head? | return same
  let some vs := places s xs | return same
  return { same with vals := s.flow.vals.put y (some ⟨_, ← f.run c.N loc vs⟩) none }

open Builtin (of2 of3) in
/-- The place behind `#0`, by the step `#1`. Behind the last one it is the end `#2`: the sum could be
more than an `int` holds, and is then on the other side of `#0`. -/
def further : Form [.builtin .int, .builtin .int, .builtin .int] (.builtin .int) :=
  .keep (of2 (core .addInt) (.arg 0) (.arg 1)) (.if_ (of3 Library.rangeHas (.arg 0) (.arg 3) (.arg 1)) (.arg 3) (.arg 2))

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

def Each.hidden (n : UInt32) (x : NameId) : LocalDecl := { name := x, kind := .loop, node := n, block := n }

/-- A local of the loop with this number. -/
def Step.hides (n : UInt32) (x : NameId) (i : Int64) : Step :=
  .brings (Each.hidden n x) (α := fun _ => Unit) (pure ⟨Each.intTy, ()⟩) fun _ _ _ _ => return some ⟨_, .int i⟩

/-- `for x: type in ...` at `n`, once `begins` has made the locals of the loop. `count` is what is known
of the items, `has` asks for one at the place, `onward` moves the place on, and `body` runs one round, with `x` in
the block `block`. `xs` are the assignments in it. -/
def Cx.each (c : Cx) (n : UInt32) (x : Option (NameId × UInt32)) (type : Option (UInt32 × Judge St View)) (begins : Step)
    (count : Judge St (Option Bool)) (has : DeclView → St → W (Option (Val (.builtin .bool)))) (onward : St → W Flow.Called)
    (xs : List Loop.Assigned) (body : Step) : Step :=
  let loc := c.loc n
  let after : Way := ⟨n, .after⟩
  let some_ : Way := ⟨n, .yes⟩
  let next : Way := ⟨n, .again⟩
  let round : Way := ⟨n, .no⟩
  let sure (f : Option Bool → Bool) : Judge St Bool := f <$> count.silent
  .scope <| c.region after <|
    begins ≫ .report (do let _ ← count)
    ≫ c.loops n round c.inside.depth ({ name := Each.index, whole := true, node := n } :: xs) (
        c.region some_ (.asked n some_ ⟨n, .out⟩ (sure (· != some false)) (sure (· != some true)) has)
        ≫ c.region next (.scope (
            (match x with
              | some (x, block) => .brings { name := x, kind := .loop, node := n, block } (Each.item c type) fun t a _ s => do
                  Step.into c.N (c.N.field x) loc none (← Each.take c loc t a s)
              | none => .stay)
            ≫ .recalled (fun _ s => onward s)
            ≫ body) ≫ .leave next)
        ≫ .asked n round ⟨n, .out⟩ (pure true) (sure (· == some true)) has)
    ≫ .leave after

/-- `for x: type in e` at `n`, where `m` works `e` out. -/
def Cx.eachOf (c : Cx) (n : UInt32) (x : Option (NameId × UInt32)) (type : Option (UInt32 × Judge St View)) (e : UInt32) (m : Step)
    (goal : Judge St (Option View)) (count : Judge St (Option Bool)) (xs : List Loop.Assigned) (body : Step) : Step :=
  let loc := c.loc n
  c.each n x type
    -- What the source was made of goes before the first round (§4.3.1 point 1).
    (.declare c.N (Each.hidden n Each.source) "source" e loc (look (.type e)) (c.valueFor e goal m)
      ≫ .brings (Each.hidden n Each.source) (α := fun _ => Unit) (do return ⟨← Each.state c e (← Each.typed Each.source), ()⟩) (fun t _ _ s => do
          let some x := Each.valued s Each.source | return none
          if x.1 = t.ty then return some x else Step.into c.N "keys" loc none (← Each.keys c e t x))
      ≫ .hides n Each.index 0)
    count (Each.has c loc) (Each.onward c loc [Each.index] (Builtin.of2 (core .addInt) (.arg 0) (.int 1))) xs body

/-- The local `x` of the loop gets what the node `e` has given. -/
def Cx.fills (c : Cx) (x : NameId) (e : UInt32) : Step :=
  .on (fun s => (s.names.getD x []).head?) (fun k => (Except.ok.inj (k.at_ (.named x) _ rfl)).symm) fun
    | some y => .assign c.N y (c.N.field x) e (c.loc e)
    | none => .stay

/-- `for x: type in range(first, last, step)` at `n`, without an array. Each of the three has its node and
the step that works it out. -/
def Cx.eachIn (c : Cx) (n : UInt32) (x : Option (NameId × UInt32)) (type : Option (UInt32 × Judge St View)) (first : Option (UInt32 × Step))
    (last : UInt32 × Step) (step : Option (UInt32 × Step)) (count : Judge St (Option Bool)) (xs : List Loop.Assigned) (body : Step) : Step :=
  let loc := c.loc n
  let int : Judge St (Option View) := pure (some Each.intTy)
  let value : UInt32 × Step → Step := fun (e, m) => c.valueFor e int m
  let begins : Step :=
    .hides n Each.index 0 ≫ .hides n Each.source 0 ≫ (if step.isSome then .hides n Each.by_ 1 else .stay)
      ≫ c.statement n ((first.elim .stay value) ≫ value last ≫ (step.elim .stay value)
        ≫ (first.elim .stay fun e => c.fills Each.index e.1) ≫ c.fills Each.source last.1
        ≫ step.elim .stay fun e => Step.checked c e.1 ≫ c.fills Each.by_ e.1)
  match step with
  | none => c.each n x type begins count (Each.has c loc) (Each.onward c loc [Each.index] (Builtin.of2 (core .addInt) (.arg 0) (.int 1))) xs body
  | some _ =>
    let has (_ : DeclView) (s : St) : W (Option (Val (.builtin .bool))) :=
      (Each.places s [Each.index, Each.source, Each.by_]).mapM fun vs =>
        (Builtin.of3 Library.rangeHas (.arg 0) (.arg 1) (.arg 2) : Form [.builtin .int, .builtin .int, .builtin .int] (.builtin .bool)).run c.N loc vs
    c.each n x type begins count has (Each.onward c loc [Each.index, Each.by_, Each.source] Each.further) xs body
where
  /-- A step of 0 is an error of the program (§4.5.2). -/
  Step.checked (c : Cx) (e : UInt32) : Step :=
    { run := fun _ s => (s.emit (match (s.any e).bind (·.2.checked (.builtin .int)) with
        | some x => do
          let f : Form [.builtin .int] .void := .case (Builtin.of2 (core .eqInt) (.arg 0) (.int 0)) (fun _ => .bool) (.cons .unit (.raise "StepZero" .nil))
          let _ ← f.run c.N (c.loc e) (.cons x .nil)
        | none => pure () : W Unit)).2
      keeps := fun _ l => l.emit _ _ }

end Check
