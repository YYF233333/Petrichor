import Front.Check.Local
import Front.Check.Written
import Front.Check.Conv
import Front.Check.Read
import Front.Check.Common
import Front.Check.Constant

/-
Values with two exits (§3.1.3, §3.7.1): `is`, `as`, `== None`, `and`, `or`, `not`, and what these
show.

A condition is a step that ends the block with a way to each of two points, so nobody gets a
result that he could forget to use. `Front.Check.Walk.test` says for each form where its parts
lead. Where the value of such a form is wanted, both ways meet (`Cx.truth`).

`Cx.see` looks up the facts that a test has established about a local or a field.

That `x != None` holds of a `Variant` shows nothing: no rule asks for it.
-/

namespace Check.Test
open Types CoreK Out
open Front (DeclView)

/-! ## What has been shown -/

/-- Where the value of the name or member `n` stands, if only this body can change it. `on` is what
is before the dot. -/
def pathOf (n : UInt32) (on : Option UInt32) : Judge St (Option Path) := do
  match ← look (.thing n), on with
  | .local x, _ => return some { local_ := x }
  | .decl d _, some m =>
    let some e ← decl? d | return none
    let some x := e.name | return none
    if e.kind != .field then return none
    return (← look (.path m)).map fun p => { p with fields := p.fields ++ [x] }
  | _, _ => return none

/-- Whether the local whose name `n` is has a value, and what a test has shown of `n`. -/
def shownAt (c : Cx) (n : UInt32) (on : Option UInt32) : Judge St (Option (View × Trace)) := do
  let some p ← pathOf n on | return none
  if p.fields.isEmpty && (← look (.empty p.local_)) then
    let xs ← look .locals
    .refuse (.unassigned (xs.getD p.local_ default).name) ⟨c.site.piece, .name n⟩
  return (← look (.shown p)).map fun x => (x.view, {})

/-- `n` is part of what `on` gives, which is part of a constant. What an object has is no part of it. -/
def inConst (on : Option UInt32) : Judge St Bool := do
  let some m := on | return false
  if !(← look (.trace m)).const then return false
  return !((← look (.type m)) matches .cls .. | .iface ..)

/-- Behind a read of the name, the member or the element `n`: what tests have shown of it, where it stands,
and whether it is part of a constant. -/
def _root_.Check.Cx.see (c : Cx) (n : UInt32) (on : Option UInt32 := none) : Step :=
  Step.seq (.maybe n (shownAt c n on))
    (Step.seq (.path n (pathOf n on)) (.trace n do
      match ← pathOf n on with
      | none =>
        let t ← look (.trace n)
        return { t with const := t.const || (← inConst on) }
      | some p =>
        let t ← if p.fields.isEmpty then look (.held p.local_) else pure {}
        return { t with const := (← look .locals)[p.local_]?.any (·.kind == .const) }))

/-! ## Whether a value can be a `t` -/

/-- Whether the source type already proves the test. -/
inductive Probe where
  | sure
  | possible

/-- How an `u` is tested for being a `t`. None if it can never be one, which is an error. The type is
written at `at_`. -/
def probe (c : Cx) (at_ : UInt32) (u t : Ty) : Judge St (Option Probe) := do
  if (← isAbove c.Δ u t).isSome then return some .sure
  let never : Judge St (Option Probe) := do .report ⟨.notTestable u t, .code (c.at_ at_), []⟩; return none
  -- A bare container or function is handed over as the engine has it.
  let from_ (bare : Option Builtin) : Judge St (Option Probe) :=
    if u = .variant || bare.any (fun b => u == .builtin b) then return some .possible
    else never
  match t with
  | .builtin _ => from_ none
  | .enum_ e@(.engine ..) [] => if ← widen.plain e then from_ none else never
  -- The engine has to have the container at all. Whether its label proves the type, only the running
  -- program tells (§3.1.3 point 3).
  | .array _ | .dict .. =>
    let p ← from_ (some (if t matches .array _ then .bareArray else .bareDict))
    if p.isSome then .demand (Front.mayHave c.Δ .native t) (Front.mayHave_no · ·) (.notTestable u t) (c.at_ at_)
    return p
  | .func false .. => from_ (some .bareCallable)
  | .signal _ ps =>
    let p ← from_ (some .bareSignal)
    .each <| ps.map fun q => .demand (Front.mayHave c.Δ .native q) (Front.mayHave_no · ·) (.notTestable u t) (c.at_ at_)
    return p
  | t =>
    if !Meet.object c.Δ t then return ← never
    if u = .variant then return ← from_ none
    if !Meet.object c.Δ u then return ← never
    .demand (Front.mayMeet c.Δ u t) (Front.mayMeet_no · ·) (.notTestable u t) (c.at_ at_)
    return some .possible

/-- What a type after `is` and `as` cannot be (§3.1.3). -/
def target (c : Cx) (at_ : UInt32) (t : Ty) : Judge St Unit :=
  let bad : Judge St Unit := .refuse (.badTarget t) (c.at_ at_)
  match t with
  | .void | .option _ => bad
  | .param _ => if Meet.object c.Δ t then pure () else bad
  | _ => pure ()

/-! ## The steps -/

/-- What a test makes of the flow where it holds. `p` is where the value stands that it tested, and
`what` what it has shown of that. -/
def _root_.Check.Flow.learn (f : Flow) (p : Path) (what : Known (Option Shown)) : Flow :=
  match what with
  | .ok none => f
  | x => f.show_ p x

theorem _root_.Check.Flow.Le.learn {f g : Flow} (l : Flow.Le f g) (p : Path) {a b : Known (Option Shown)}
    (k : ∀ x, a = .ok x → b = .ok x) : Flow.Le (f.learn p a) (g.learn p b) := by
  rcases a with r | _ | x
  · rcases b with r' | _ | y
    · exact l.show_ p (by simp)
    · exact l.unsure p r
    · exact l.show_ p (by simp)
  · rw [k _ rfl]; exact l
  · rw [k _ rfl]; exact l.show_ p (fun _ h => h)

/-- What the source writes where a value is tested. -/
inductive Writes where
  /-- No name with fields, so a test shows nothing of it. -/
  | value
  /-- A name that is no local. If there is none, it may be a slip for any of them. -/
  | other
  /-- The only path of which the test can show something. -/
  | path (p : Path)

/-- As `learn`, of what is written there. So where the value has an error, other paths stay as they
are. -/
def _root_.Check.Flow.learnOf (f : Flow) (q : Writes) (p : Known (Option Path)) (what : Known (Option Shown)) : Flow :=
  match q, p with
  | .value, _ | .other, .ok _ | .path _, .ok none => f
  | .other, .error r => f.doubt r
  | .path q, .error r => f.show_ q (.error r)
  | .path q, .ok (some p) => if p = q then f.learn p what else f.show_ q (.error (.syntax 0xFFFFFFFF))

theorem _root_.Check.Flow.Le.learnOf {f g : Flow} (l : Flow.Le f g) (q : Writes) {p r : Known (Option Path)} {a b : Known (Option Shown)}
    (h : ∀ x, p = .ok x → r = .ok x) (k : ∀ x, a = .ok x → b = .ok x) : Flow.Le (f.learnOf q p a) (g.learnOf q r b) := by
  -- Whatever is known of the path `q`, more is not lost than that.
  have other {q : Path} {x : Reason} : Flow.Le (f.show_ q (.error x)) (g.learnOf (.path q) r b) := by
    intro key i m
    rw [Flow.show_at] at m
    have rest : key ≠ .shown q → (g.learnOf (.path q) r b).at_ key = g.at_ key := by
      intro n
      unfold Flow.learnOf
      rcases r with _ | _ | r
      · dsimp only; rw [Flow.show_at]; cases key <;> simp_all
      · rfl
      · dsimp only
        split
        · rename_i e
          subst e
          rcases b with _ | _ | y
          · simp only [Flow.learn, Flow.show_at]; cases key <;> simp_all
          · rfl
          · simp only [Flow.learn, Flow.show_at]; cases key <;> simp_all
        · rw [Flow.show_at]; cases key <;> simp_all
    cases key with
    | shown p =>
      dsimp only at m
      split at m
      · cases m
      · rename_i n
        rw [rest (by simpa using n)]; exact l _ i m
    | _ => rw [rest (by simp)]; exact l _ i m
  rcases q with _ | _ | q
  · exact l
  · rcases p with x | p
    · refine l.doubt x fun key n m => ?_
      unfold Flow.learnOf
      rcases r with _ | _
      · rw [Flow.doubt_at]; cases key <;> simp_all
      · rfl
    · rw [h _ rfl]; exact l
  · rcases p with x | _ | p
    · exact other
    · rw [h _ rfl]; exact l
    · rw [h _ rfl]
      unfold Flow.learnOf
      dsimp only
      split
      · exact l.learn _ k
      · exact l.show_ q (a := .error _) (b := .error _) (by simp)

/-- What a test is, once the types are known. -/
structure Asked where
  /-- What it shows where it holds, if that is news. -/
  shown  : Option Shown
  /-- It has an error, which is reported, and where it held nobody would know what is shown. -/
  lost   : Option Reason := none
  /-- It can hold, and it can fail. -/
  canYes : Bool := true
  canNo  : Bool := true

def Asked.what (a : Asked) : Known (Option Shown) := match a.lost with | some r => .error r | none => .ok a.shown

open Syntax in
/-- The name and the fields behind it, if it is nothing else. -/
def names : Expr → Option (Types.NameId × List Types.NameId)
  | .paren _ e => names e
  | .name _ x => some (x, [])
  | .postfix _ (.name _ x) ls => (ls.mapM fun | Link.member _ (some y) => some y.name | _ => none).map (x, ·)
  | _ => none

def _root_.Check.St.writes (s : St) (e : Syntax.Expr) : Writes :=
  match names e with
  | none => .value
  | some (x, fields) => match (s.names.getD x []).head? with
    | some y => .path { local_ := y, fields }
    | none => .other

theorem writes_same {s t : St} (l : St.Le s t) (e : Syntax.Expr) : s.writes e = t.writes e := by
  unfold St.writes
  cases names e with
  | none => rfl
  | some x => simp only [Except.ok.inj (l.at_ (.named x.1) _ rfl)]

/-- What a test of `e` establishes on each path. -/
def asks (e : Syntax.Expr) (yes no : Way) (j : Judge St Asked) : Step where
  run v s :=
    let q := s.writes e
    let e := e.id
    let p := (s.slot e).path
    let (x, ds) := j.run v s
    (s.forks yes no (x.map (·.canYes)) (x.map (·.canNo)) (·.learnOf q p (x.bind Asked.what)) id).say ds
  keeps {v w s t} h l := by
    have m {β : Type} (f : Asked → β) (b : β) (e : (j.run v s).1.map f = .ok b) : (j.run w t).1.map f = .ok b := by
      cases k : (j.run v s).1 with
      | error r => simp [k, Except.map] at e
      | ok a => rw [j.known h l k]; rw [k] at e; exact e
    have w (b : Option Shown) (e : (j.run v s).1.bind Asked.what = .ok b) : (j.run w t).1.bind Asked.what = .ok b := by
      cases k : (j.run v s).1 with
      | error r => simp [k, Except.bind] at e
      | ok a => rw [j.known h l k]; rw [k] at e; exact e
    refine St.Le.say (St.Le.forks l yes no (m _) (m _) (fun k => ?_) id) (j.quiet h l)
    rw [writes_same l e]
    exact k.learnOf _ (l.slot _).path w

/-- The condition has a single path to `w`. -/
def _root_.Check.Step.resume (w : Way) : Step where
  run _ s :=
    let es := s.to w
    let s := s.without w
    match es with
    | [] => s
    | e :: _ => s.withFlow e
  keeps {_ _ s t} _ l := by
    have k := l.ways w
    have l := l.without w
    dsimp only
    cases a : s.to w <;> cases b : t.to w <;> rw [a, b] at k
    · exact l
    · exact k.elim
    · exact k.elim
    · exact l.onFlow k.1

/-! ### What each test is -/

/-- What stands under the layers of `Option`, and how many there are. -/
def _root_.Types.TyN.under : View → Nat × View
  | .option t => let (n, u) := under t; (n + 1, u)
  | t => (0, t)

/-- What is shown of the value of `e` if so many more layers are off and it is a `t`. Nothing if it
stands nowhere. -/
def news (e : UInt32) (layers : Nat) (t : View) : Judge St (Option Shown) := do
  let some p ← look (.path e) | return none
  match ← look (.shown p) with
  | some old => return some { old with view := t, layers := old.layers + layers }
  | none => return some { view := t, layers, base := ← look (.type e) }

/-- `e is t`, where the type is written at `at_`. -/
def isAsked (c : Cx) (e at_ : UInt32) (t : Judge St View) : Judge St Asked := do
  let (k, u) := (← look (.type e)).under
  let t ← t
  target c at_ t.ty
  let some p ← probe c at_ u.ty t.ty
    | return { shown := none, lost := some (.here (c.at_ at_)), canYes := false }
  let sure := p matches .sure
  let shown ← if sure && k = 0 then pure none else news e k (if sure then u else t)
  return { shown, canNo := !(sure && k = 0) }

/-- `e != None`; `op` is what stands at `at_` between them. -/
def someAsked (c : Cx) (e at_ : UInt32) (op : SyntaxKinds.BinaryOp) : Judge St Asked := do
  let t ← look (.type e)
  match t with
  | .option a =>
    -- Of a constant it is known (§3.7.1 point 5).
    let w := (← look (.worth e)).now?
    return { shown := ← news e 1 a, canYes := !(w matches some .none), canNo := w.all (· matches .none) }
  | .variant =>
    let w := (← look (.worth e)).now?
    return { shown := none, canYes := !(w matches some .none), canNo := w.all (· matches .none) }
  | _ => do
    -- The type alone decides that, so nothing about `e` is unknown behind it.
    .report ⟨.noOperator op t.ty .void, .code ⟨c.site.piece, .operator at_ 0⟩, []⟩
    return { shown := none }

/-- `e as t` at `n`, where the type is written at `at_`. -/
def _root_.Check.Cx.cast (c : Cx) (n e at_ : UInt32) (t : Judge St View) : Step :=
  Step.maybe n do
    let (k, u) := (← look (.type e)).under
    let t ← t
    target c at_ t.ty
    let some p ← probe c at_ u.ty t.ty | .stop (.here (c.at_ at_))
    return some (if k = 0 && p matches .sure then t else .option t, {})

/-! ## Constants

Most conditions are no constant, and their first name says so. Only the others are computed
(`Front.Check.Constant`). -/

section
open Syntax

mutual

/-- The first part that keeps the expression from being a constant (§3.6.3 point 1). -/
def loose : Expr → Judge St (Option UInt32)
  | .literal .. => return none
  | .name l _ | .type l _ => do
    match ← look (.thing l.id) with
    | .local x => return if (← look .locals)[x]?.any (·.kind == .const) then none else some l.id
    | .decl d _ => return if (← decl? d).any (·.kind matches .const | .case) then none else some l.id
    | .autoload .. | .singleton _ | .part .. | .key _ => return some l.id
    | _ => return none
  | .paren _ e | .unary _ _ e => loose e
  | .binary _ e es => do match ← loose e with | none => looseOps es | r => return r
  | .ternary _ bs e => do match ← loose e with | none => looseArms bs | r => return r
  | .array _ es => looseIn es
  | .dict _ es => looseEntries es
  | .postfix _ e ls => do match ← loose e with | none => looseLinks ls | r => return r
  | .super l | .self l | .getNode l _ | .lambda l .. | .await l _ | .cast l .. | .typeTest l .. | .hole l _ => return some l.id

def looseIn : List Expr → Judge St (Option UInt32)
  | [] => return none
  | e :: es => do match ← loose e with | none => looseIn es | r => return r

def looseOps : List (SyntaxKinds.BinaryOp × Expr) → Judge St (Option UInt32)
  | [] => return none
  | (_, e) :: es => do match ← loose e with | none => looseOps es | r => return r

def looseArms : List (Expr × Expr) → Judge St (Option UInt32)
  | [] => return none
  | (a, b) :: es => do
    match ← loose a with
    | none => match ← loose b with | none => looseArms es | r => return r
    | r => return r

def looseEntries : List DictEntry → Judge St (Option UInt32)
  | [] => return none
  | .entry _ a b :: es => do
    match ← loose a with
    | none => match ← loose b with | none => looseEntries es | r => return r
    | r => return r
  | .named _ _ e :: es => do match ← loose e with | none => looseEntries es | r => return r
  | .missing l :: _ => return some l.id

def looseLinks : List Link → Judge St (Option UInt32)
  | [] => return none
  | .member .. :: ls | .typeArgs .. :: ls => looseLinks ls
  | .call _ as :: ls => do match ← looseArgs as with | none => looseLinks ls | r => return r
  | .subscript l e :: ls => do
    if !((← look (.thing l.id)) matches .value) then return ← looseLinks ls
    match ← loose e with | none => looseLinks ls | r => return r
  | .try_ l :: _ => return some l.id

def looseArgs : List Arg → Judge St (Option UInt32)
  | [] => return none
  | .value e :: as | .named _ _ e :: as => do match ← loose e with | none => looseArgs as | r => return r

end

/-- What `e` is worth, which has been worked out. Only who needs it asks, for a constant that has to
be computed is an error here. With `goal`, as a value of that type. -/
def worthOf (c : Cx) (e : Expr) (goal : Option View := none) : Judge St Worth := do
  match ← loose e with
  | some m => return .not m
  | none => Constant.worth c e goal

end

/-! ## Conditions -/

/-- Where the two results of a condition lead. -/
abbrev Exits := Way × Way

def exits (n : UInt32) : Exits := (⟨n, .yes⟩, ⟨n, .no⟩)

/-- `m` works out `e`, a `bool`, which decides where the flow goes. -/
def _root_.Check.Cx.decides (c : Cx) (e : Syntax.Expr) (m : Step) (to : Exits) : Step :=
  (c.valueFor e.id (pure (some (.builtin .bool))) m).seq ((Step.worth e.id (worthOf c e)).seq (.split e.id to.1 to.2))

/-- The value of the condition `e`, which `m` tests. -/
def _root_.Check.Cx.asValue (c : Cx) (e : Syntax.Expr) (m : Exits → Step) : Step :=
  let to := exits e.id
  c.truth e.id to.1 to.2 (m to)

/-- `e is t`, where `m` works out `e`. -/
def _root_.Check.Cx.testType (c : Cx) (e : Syntax.Expr) (t : Syntax.TypeExpr) (m : Step) (to : Exits) : Step :=
  let at_ := (Front.Written.ofType t).at_
  -- The type stays at its node: whoever goes through the tree again cannot ask what a name in it means here.
  (c.valueFor e.id (pure none) m).seq <| (Step.typed at_ (do let _ ← look (.type e.id); c.written t)).seq <|
    asks e to.1 to.2 (isAsked c e.id at_ (look (.type at_)))

/-- `c` for `t`, which can be a type or a value. -/
def _root_.Check.Cx.orType (c : Cx) (t : Syntax.Expr) : Cx :=
  { c with unlessType := some do if ← c.isTypeArg t then .stop (.syntax t.id) }

/-- `is_instance_of(e, t)`, where `m` works out `e`. With a type it is `e is t`. Else the
engine compares, for a `Script` or a number that stands for a kind, and that shows nothing (§3.1.3).
Then `call`, which has `t` from `Cx.orType`, leaves its result at the node `k`. -/
def _root_.Check.Cx.testInstance (c : Cx) (e : Syntax.Expr) (k : UInt32) (t : Syntax.Expr) (m call : Step) (to : Exits) : Step :=
  (c.valueFor e.id (do return if ← c.isTypeArg t then none else some .variant) m).seq <| call.seq <|
    asks e to.1 to.2 do
      match ← c.typeArg t with
      | some u => isAsked c e.id t.id (pure u)
      | none =>
        let _ ← look (.type k)
        return { shown := none }

/-- `e != None` at `n`, where `m` works out `e`. -/
def _root_.Check.Cx.testSome (c : Cx) (n : UInt32) (op : SyntaxKinds.BinaryOp) (e : Syntax.Expr) (m : Step) (to : Exits) : Step :=
  (c.valueFor e.id (pure none) m).seq ((Step.worth e.id (worthOf c e)).seq (asks e to.1 to.2 (someAsked c e.id n op)))

end Check.Test
