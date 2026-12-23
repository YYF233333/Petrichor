import Front.Check.Place
import Front.Check.Loop
import Front.Check.Call

/-
`for x in source` (§3.7.3, §4.5.2).

The loop keeps what it goes through and where it is as locals that no name of a program means
(`Each.source`, `Each.place`), so the head of the loop takes them for what they are: the one stays, the
other changes. It asks whether there is an item before the first round and behind each one, so the ways
out of it are those of §3.7.3 point 3: past the loop, unless an item is sure, and from behind the body.

Where it is, is a number, or for an object with `_iter_init` and its kin the state that they share.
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
taken. `code` gives the answer, and what everything is called behind it. -/
def Step.asked (n : UInt32) (yes no : Way) (a b : Judge St Bool) (code : St → Flow.Called × Option (Val (.builtin .bool))) : Step where
  run v s :=
    let x := (a.run v s).1
    let y := (b.run v s).1
    let (called, answer) := code s
    let js := s.emit (do
      match x, y with
      | .ok true, .ok false => return ((← modifyGet (·.leave)).toList, [])
      | .ok false, .ok true => return ([], (← modifyGet (·.leave)).toList)
      | _, _ =>
        let e : Code := match answer with | some x => .atom x.x.atom | none => .gap (.syntax n) []
        match ← modifyGet (·.split e [("true", []), ("false", [])]) with
        | some [p, q] => return ([p], [q])
        | _ => return ([], []) : W (List Emit.Jump × List Emit.Jump))
    js.2.forks yes no x y (·.revalue called) (·.revalue called) js.1
  keeps h l := (l.emit _ _).forks yes no (fun _ e => a.known h l e) (fun _ e => b.known h l e) (·.revalue _ _) (·.revalue _ _) _ _

namespace Each

/-- What the loop goes through. No name of a program has these numbers. -/
def source : NameId := 0xFFFFFFFF
/-- Where it is. -/
def place : NameId := 0xFFFFFFFE
/-- The step of a range that has one. -/
def by_ : NameId := 0xFFFFFFFD
/-- The answer to the last question. Once it is read it is `true` again, so no round has another. -/
def answer : NameId := 0xFFFFFFFC

def intTy : View := .builtin .int

/-- The value of a local of the loop. -/
def valued (s : St) (x : NameId) : Option Any := (s.names.getD x []).head?.bind fun y => s.flow.vals.getD y none

/-- What everything is called once these locals of the loop have these values. -/
def called (s : St) (xs : List (NameId × Option Any)) : Flow.Called :=
  let same := Meet.calledOn s.flow
  { same with vals := xs.foldl (init := s.flow.vals) fun vals (x, a) => match (s.names.getD x []).head? with | some y => vals.put y a none | none => vals }

def typed (x : NameId) : Judge St View := do
  let y :: _ ← look (.named x) | .stop unset.reason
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

/-- The methods of an object that a loop can go through, and what it gives (§4.5.2). -/
structure Own where
  init : Callee
  next : Callee
  get  : Callee

def isObject : View → Bool
  | .cls .. | .iface .. | .param _ => true
  | _ => false

/-- The object at the node `e` is a `t`. -/
def own (c : Cx) (e : UInt32) (t : View) : Judge St Own := do
  let init ← method "_iter_init" (some .bareArray)
  let next ← method "_iter_next" (some .bareArray)
  let get ← method "_iter_get"
  if init.result.ty ≠ .builtin .bool || next.result.ty ≠ .builtin .bool || get.result.ty = .void then none_ .loop
  return { init, next, get }
where
  none_ {α : Type} (why : Out.NoItems) : Judge St α := .refuse (.notIterable t.ty why) (c.at_ e)
  /-- The method takes an array, or without `array` a `Variant`. -/
  method (name : String) (array : Option Builtin := none) : Judge St Callee := do
    let some m ← membersOf (← .fact (.name name)) t | none_ (.lacks name)
    -- One of the engine is no method that a class has written: only a script or another language has them.
    let some (.script d x args) := m | none_ (if m.isSome then .lacks name else .loop)
    if x.kind != .func || x.async || x.static then none_ .loop
    if !(← mayUse c.site d) then none_ .loop
    let k ← Call.ofFunction c e d x args false
    let wants : Ty := match array with | some b => .builtin b | none => .variant
    if k.least > 1 || (k.param 0).map TyN.ty != some wants then none_ .loop
    return k

/-- What the loop keeps of a source: of a dictionary its keys, as they are when it begins. -/
def state (c : Cx) (e : UInt32) (t : View) : Judge St View := do
  match t with
  | .dict k _ => return .array k
  | .builtin .bareDict => return .array .variant
  | t =>
    if t matches .param _ then Check.unwritten "flow" (c.at_ e)
    if isObject t then let _ ← own c e t; return t
    if (items t).isSome then return t else .refuse (.notIterable t.ty) (c.at_ e)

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

def Enter.run (c : Cx) (loc : CoreK.Loc) {S T : Ty} (x : Val S) : Enter S T → W (Val T)
  | .how h => h.run c.N loc x
  | .decode h =>
    let f : Form [.variant] T := .case (Builtin.of1 (Library.value_decode · T) (.arg 0)) (fun _ => .result) (.cons (.arg 1) (.raise "CastFailed" .nil))
    f.run c.N loc (.cons (h ▸ x) .nil)
  | .asks _ p => do
    let y ← Test.asCode c.N loc p S x
    let f : Form [.option T] T := .case (.arg 0) (fun _ => .option) (.raise "CastFailed" (.cons (.arg 1) .nil))
    f.run c.N loc (.cons y .nil)

/-! ### The items of a literal

Each of them goes for the type `T` that is written by itself (§3.7.3 point 1). One that can be assigned to
a `T` is made one where it stands. Every other keeps its own type and is tested in its round, not before:
the rounds until then can change what the test finds, as `b.free()` does. So the loop goes through an array
of a `T` or an `S` if there are both, which is a `Result` that no program sees. -/

/-- One type for all of these. -/
def oneOf : List View → View
  | [] => .void
  | [u] => u
  | u :: us => .result u (oneOf us)

/-- Where the type `u` is in one for several. -/
inductive In (u : Ty) : Ty → Type where
  | all : In u u
  | first {r : Ty} : In u (.result u r)
  | later {v r : Ty} (i : In u r) : In u (.result v r)

def in? (u : Ty) : (us : List View) → Option (In u (oneOf us).ty)
  | [] => none
  | [v] => if h : u = v.ty then some (h ▸ .all) else none
  | v :: w :: us => if h : u = v.ty then some (h ▸ .first) else (in? u (w :: us)).map .later

def In.run (N : Names) (loc : CoreK.Loc) {u : Ty} (x : Val u) : {r : Ty} → In u r → W (Val r)
  | _, .all => return x
  | _, .first => (makeOk N).run N (.cons x .nil) loc
  | _, .later i => do (makeErr N).run N (.cons (← i.run N loc x) .nil) loc

/-- How a value of one of several types becomes a `T`. -/
inductive Tested : Ty → Ty → Type where
  | one {S T : Ty} (e : Enter S T) : Tested S T
  | more {S R T : Ty} (e : Enter S T) (es : Tested R T) : Tested (.result S R) T

/-- The other way round from `oneOf`. Each of the types is a `T` or can be tested for it, which no `Result`
can. What is wrong with one of them, `ownItems` says at the item. -/
def tested (c : Cx) (at_ : UInt32) (T : View) : (S : View) → Judge St (Tested S.ty T.ty)
  | .result u r => do
    if h : (TyN.result u r).ty = T.ty then return .one (.how (h ▸ .same))
    return .more (← (enter c at_ u T).silent) (← tested c at_ T r)
  | S => .one <$> (enter c at_ S T).silent

def Tested.run (c : Cx) (loc : CoreK.Loc) : {S T : Ty} → Tested S T → Val S → W (Val T)
  | _, _, .one e, x => e.run c loc x
  | _, _, .more e es, x => x.cases c.N .result (loc := loc) <|
      .cons (fun (.cons y .nil) => block (e.run c loc y) loc) <|
      .cons (fun (.cons y .nil) => block (es.run c loc y) loc) .nil

/-- The items, each as the type that it has until its round. -/
inductive OwnItems : List Shape → Type where
  | nil : OwnItems []
  | cons {s : Shape} {ss : List Shape} (u : View) (b : Build s u.ty) (as : OwnItems ss) : OwnItems (s :: ss)

def OwnItems.types : {ss : List Shape} → OwnItems ss → List View
  | _, .nil => []
  | _, .cons u _ as => if as.types.any (·.ty == u.ty) then as.types else u :: as.types

inductive AllItems : List Shape → Ty → Type where
  | nil {r : Ty} : AllItems [] r
  | cons {s : Shape} {ss : List Shape} {u r : Ty} (b : Build s u) (i : In u r) (as : AllItems ss r) : AllItems (s :: ss) r

def OwnItems.all (us : List View) : {ss : List Shape} → OwnItems ss → Option (AllItems ss (oneOf us).ty)
  | _, .nil => some .nil
  | _, .cons u b as => do return .cons b (← in? u.ty us) (← as.all us)

inductive Literal : Shape → View → Type where
  | whole {s : Shape} {t : View} (b : Build s t.ty) : Literal s t
  | each {n : UInt32} {ss : List Shape} {t : View} (as : AllItems ss t.ty) : Literal (.array n ss) (.array t)

def ownItems (c : Cx) (t : View) : (ss : List Shape) → Judge St (OwnItems ss)
  | [] => pure .nil
  | s :: ss => do
    let one : Judge St ((u : View) × Build s u.ty) := do
      if ← Choice.fits c.Δ s t.ty then return ⟨t, ← fit c.where_ s t.ty⟩
      let u := (← together c.where_ s.at_ [s]).unnamed
      let _ ← enter c s.at_ u t
      return ⟨u, ← fit c.where_ s u.ty⟩
    let (⟨u, b⟩, as) ← .both one (ownItems c t ss)
    return .cons u b as

/-- What the literal becomes that a loop with items of this type goes through. -/
def literal (c : Cx) : (s : Shape) → Option View → Judge St ((t : View) × Literal s t)
  | .array n ss, some (.array t) => do
    if ← ss.allM (Choice.fits c.Δ · t.ty) then return ⟨.array t, .whole (← fit c.where_ (.array n ss) (.array t.ty))⟩
    let own ← ownItems c t ss
    let some as := own.all own.types | .stop (.internal (c.at_ n))
    return ⟨.array (oneOf own.types), .each as⟩
  | s, t => do let ⟨t, b⟩ ← decide c.where_ s t; return ⟨t, .whole b⟩

def AllItems.run (c : Cx) (loc : CoreK.Loc) : {ss : List Shape} → {r : Ty} → AllItems ss r → PartsAll ss → W (List (Val r))
  | _, _, .nil, .nil => return []
  | _, _, .cons (s := s) b i as, .cons p ps => do
    let x ← i.run c.N (c.loc s.at_) (← b.run c.N c.loc p)
    return x :: (← as.run c loc ps)

def Literal.run (c : Cx) (loc : CoreK.Loc) : {s : Shape} → {t : View} → Literal s t → Parts s → W (Val t.ty)
  | _, _, .whole b, p => b.run c.N c.loc p
  | _, _, .each as, .array ps => do ArrayFor.array.run c.N loc (← as.run c loc ps)

/-- How the item is taken from an `of`. -/
inductive From (of : View) : View → Type where
  | items (e : Items of.ty) : From of e.type
  | own (o : Own) : From of o.get.result

/-- The type of the variable, and how an item becomes that. `type` is what is written, at `at_`, and the
source stands at `e`. Where that is a `literal`, its items can have several types. -/
def item (c : Cx) (e : UInt32) (type : Option (UInt32 × Judge St View)) (literal : Bool) :
    Judge St ((t : View) × (of : View) × (s : View) × From of s × Tested s.ty t.ty) := do
  let of ← typed source
  let ⟨s, f⟩ : (s : View) × From of s ← if isObject of then (fun o => ⟨o.get.result, .own o⟩) <$> (own c e of).silent
    else match items of with
      | some i => pure ⟨i.type, .items i⟩
      | none => .stop (.syntax 0xFFFFFFFF)
  match type with
  | none => return ⟨s, of, s, f, .one (.how .same)⟩
  | some (at_, t) =>
    let t ← t
    return ⟨t, of, s, f, ← if literal then tested c at_ t s else .one <$> enter c at_ s t⟩

/-- An argument that nobody writes. -/
def given (n : UInt32) (a : Any) : List (Call.Given × Option Any) := [({ node := n, literal := none }, some a)]

/-- The item at the place where the loop is. -/
def take (c : Cx) (n : UInt32) (t : View) (a : (of : View) × (s : View) × From of s × Tested s.ty t.ty) (s : St) : W (Option Any) := do
  let loc := c.loc n
  let (some x, some i) := (valued s source, valued s place) | return none
  match a with
  | ⟨of, _, .items e, how⟩ =>
    let (some x, some i) := (x.2.checked of.ty, i.2.checked (.builtin .int)) | return none
    return some ⟨_, ← how.run c loc (← e.item.run c.N loc (.cons x (.cons i .nil)))⟩
  | ⟨_, _, .own o, how⟩ =>
    let some y ← Call.write c n o.get (some x) (given n i) | return none
    return some ⟨_, ← how.run c loc y⟩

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

/-! ## The questions -/

abbrev int : Ty := .builtin .int
abbrev bool : Ty := .builtin .bool

/-- `#0` is a place of the source `#1`, with the step `#2` if there is one. -/
def has (c : Cx) (loc : CoreK.Loc) (i source : Any) (by_ : Option Any) : W (Option (Val bool)) := do
  let some i := i.2.checked int | return none
  match by_ with
  | some s =>
    let (some e, some s) := (source.2.checked int, s.2.checked int) | return none
    some <$> (Builtin.of3 Library.rangeHas (.arg 0) (.arg 1) (.arg 2) : Form [int, int, int] bool).run c.N loc (.cons i (.cons e (.cons s .nil)))
  | none =>
    let some e := items source.1.unnamed | return none
    let some x := source.2.checked source.1.unnamed.ty | return none
    some <$> e.has.run c.N loc (.cons x (.cons i .nil))

open Builtin (of1 of2 of3 asArray) in
/-- The place behind `#0`, by the step `#1`. Behind the last one it is the end `#2`: the sum could be
more than an `int` holds, and is then on the other side of `#0`. -/
def further : Form [int, int, int] int :=
  .keep (of2 (core .addInt) (.arg 0) (.arg 1)) (.if_ (of3 Library.rangeHas (.arg 0) (.arg 3) (.arg 1)) (.arg 3) (.arg 2))

def onward (c : Cx) (loc : CoreK.Loc) (i source : Any) (by_ : Option Any) : W (Option Any) := do
  let some i := i.2.checked int | return none
  match by_ with
  | some s =>
    let (some e, some s) := (source.2.checked int, s.2.checked int) | return none
    return some ⟨_, ← further.run c.N loc (.cons i (.cons s (.cons e .nil)))⟩
  | none => return some ⟨_, ← (Builtin.of2 (core .addInt) (.arg 0) (.int 1) : Form [int] int).run c.N loc (.cons i .nil)⟩

open Builtin (of1 of2 asArray) in
/-- The only item of a box, which it has to have still. -/
def unboxed : Form [.builtin .bareArray] .variant :=
  .case (of2 (core .eqInt) (of1 (Library.array_size · .variant) (of1 asArray (.arg 0))) (.int 1)) (fun _ => .bool)
    (.raise "BoxChanged" (.cons (of2 (Library.array_at · .variant) (of1 asArray (.arg 0)) (.int 0)) .nil))

/-- `_iter_init` or `_iter_next`, which get the state in a new array and leave the new one there. The
array is looked at before the answer. -/
def step (c : Cx) (n : UInt32) (k : Callee) (x state : Any) : W (Option (Any × Val bool)) := do
  let loc := c.loc n
  let some s := state.2.checked .variant | return none
  let box ← ArrayFor.bare.run c.N loc [s]
  let some r ← Call.write c n k (some x) (given n ⟨_, box⟩) | return none
  let new ← unboxed.run c.N loc (.cons box .nil)
  let some new ← Step.into c.N "state" loc (some state) (some ⟨_, new⟩) | return none
  return (r.checked bool).map (new, ·)

/-- Asks for an item: the first one, or the next. -/
def ask (c : Cx) (n e : UInt32) (first : Bool) (v : DeclView) (s : St) : W Flow.Called := do
  let loc := c.loc n
  let (some x, some i) := (valued s source, valued s place) | return called s [(answer, none)]
  match (typed source).run v s with
  | (.ok of, _) =>
    if isObject of then
      let (.ok o, _) := (own c e of).run v s | return called s [(answer, none)]
      let some (i, r) ← step c n (if first then o.init else o.next) x i | return called s [(answer, none)]
      return called s [(place, some i), (answer, some ⟨_, r⟩)]
    let by_ := valued s by_
    let some i ← if first then pure (some i) else onward c loc i x by_ | return called s [(answer, none)]
    return called s [(place, some i), (answer, (← has c loc i x by_).map (Sigma.mk _))]
  | _ => return called s [(answer, none)]

/-- The answer, which is `true` again from here on. -/
def read (s : St) : Flow.Called × Option (Val bool) :=
  (called s [(answer, some ⟨_, .bool true⟩)], (valued s answer).bind (·.2.checked bool))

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

/-- `for x: type in ...` at `n`, once `begins` has made the locals of the loop. The source stands at `e`,
`count` is what is known of its items, and `body` runs one round, with `x` in the block `block`. `xs` are the
assignments in it. `literal`: the source is made by `Each.literal`. -/
def Cx.each (c : Cx) (n e : UInt32) (x : Option (NameId × UInt32)) (type : Option (UInt32 × Judge St View)) (begins : Step)
    (count : Judge St (Option Bool)) (xs : List Loop.Assigned) (body : Step) (literal : Bool := false) : Step :=
  let loc := c.loc n
  let after : Way := ⟨n, .after⟩
  let some_ : Way := ⟨n, .yes⟩
  let next : Way := ⟨n, .again⟩
  let round : Way := ⟨n, .no⟩
  let sure (f : Option Bool → Bool) : Judge St Bool := f <$> count.silent
  -- What a question needs goes before the round (§4.3.1 point 1).
  let asks (first : Bool) (yes no : Way) (a b : Judge St Bool) : Step :=
    c.statement n (.recalled (Each.ask c n e first)) ≫ .asked n yes no a b Each.read
  .scope <| c.region after <|
    begins ≫ .brings (Each.hidden n Each.answer) (α := fun _ => Unit) (pure ⟨.builtin .bool, ()⟩) (fun _ _ _ _ => return some ⟨_, .bool true⟩)
    ≫ .report (do let _ ← count)
    ≫ c.region some_ (asks true some_ after (sure (· != some false)) (sure (· != some true)))
    ≫ c.loops n round c.inside.depth ({ name := Each.place, whole := true, node := n } :: xs) (
        c.region next (.scope (
            (match x with
              | some (x, block) => .brings { name := x, kind := .loop, node := n, block } (Each.item c e type literal) fun t a _ s => do
                  Step.into c.N (c.N.field x) loc none (← Each.take c n t a s)
              | none => .stay)
            ≫ body) ≫ .leave next)
        ≫ asks false round ⟨n, .out⟩ (pure true) (pure true))
    ≫ .leave after

/-- `for x: type in e` at `n`, where `m` works `e` out. `literal`: it is one of an array. -/
def Cx.eachOf (c : Cx) (n : UInt32) (x : Option (NameId × UInt32)) (type : Option (UInt32 × Judge St View)) (e : UInt32) (m : Step)
    (literal : Bool) (count : Judge St (Option Bool)) (xs : List Loop.Assigned) (body : Step) : Step :=
  let loc := c.loc n
  let source : Step := match type, literal with
    | some (_, t), true => .want e ((fun t => some (.array t)) <$> t.silent) ≫ m
        ≫ .deliver e (α := Each.Literal) (Each.literal c) fun _ _ b p => b.run c loc p
    | _, _ => c.valueFor e (pure none) m
  c.each n e x type
    -- What the source was made of goes before the first round (§4.3.1 point 1).
    (.declare c.N (Each.hidden n Each.source) "source" e loc (look (.type e)) source
      ≫ .brings (Each.hidden n Each.source) (α := fun _ => Unit) (do return ⟨← Each.state c e (← Each.typed Each.source), ()⟩) (fun t _ _ s => do
          let some x := Each.valued s Each.source | return none
          if x.1 = t.ty then return some x else Step.into c.N "keys" loc none (← Each.keys c e t x))
      -- An object begins with a state that is `NIL`.
      ≫ .brings (Each.hidden n Each.place) (α := fun _ => Unit)
          (do return ⟨if Each.isObject (← Each.typed Each.source) then .variant else Each.intTy, ()⟩) (fun t _ _ _ => do
          if t matches .variant then Step.into c.N "state" loc none (some ⟨_, ← nullVariant c.N loc⟩) else return some ⟨_, .int 0⟩))
    count xs body literal

/-- The local `x` of the loop gets what the node `e` has given. -/
def Cx.fills (c : Cx) (x : NameId) (e : UInt32) : Step :=
  .on (·.names.getD x []) (fun k => (Except.ok.inj (k.at_ (.named x) _ rfl)).symm) fun
    | y :: _ => .assign c.N y (c.N.field x) e (c.loc e)
    | [] => .stay

/-- `for x: type in range(first, last, step)` at `n`, without an array. Each of the three has its node and
the step that works it out. -/
def Cx.eachIn (c : Cx) (n : UInt32) (x : Option (NameId × UInt32)) (type : Option (UInt32 × Judge St View)) (first : Option (UInt32 × Step))
    (last : UInt32 × Step) (step : Option (UInt32 × Step)) (count : Judge St (Option Bool)) (xs : List Loop.Assigned) (body : Step) : Step :=
  let int : Judge St (Option View) := pure (some Each.intTy)
  let value : UInt32 × Step → Step := fun (e, m) => c.valueFor e int m
  c.each n last.1 x type
    (.hides n Each.place 0 ≫ .hides n Each.source 0 ≫ (if step.isSome then .hides n Each.by_ 1 else .stay)
      ≫ c.statement n ((first.elim .stay value) ≫ value last ≫ (step.elim .stay value)
        ≫ (first.elim .stay fun e => c.fills Each.place e.1) ≫ c.fills Each.source last.1
        ≫ step.elim .stay fun e => notZero c e.1 ≫ c.fills Each.by_ e.1))
    count xs body
where
  /-- A step of 0 is an error of the program (§4.5.2). -/
  notZero (c : Cx) (e : UInt32) : Step :=
    { run := fun _ s => (s.emit (match (s.any e).bind (·.2.checked (.builtin .int)) with
        | some x => do
          let f : Form [.builtin .int] .void := .case (Builtin.of2 (core .eqInt) (.arg 0) (.int 0)) (fun _ => .bool) (.cons .unit (.raise "StepZero" .nil))
          let _ ← f.run c.N (c.loc e) (.cons x .nil)
        | none => pure () : W Unit)).2
      keeps := fun _ l => l.emit _ _ }

end Check
