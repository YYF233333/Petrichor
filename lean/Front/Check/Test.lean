import Front.Check.Local
import Front.Check.Written
import Front.Check.Conv
import Front.Check.Read
import Front.Check.Common

/-
Values with two exits (§3.1.3, §3.7.1): `is`, `as`, `== None`, `and`, `or`, `not`, and what these
show.

A condition is a step that ends the block with a way to each of two points, so nobody gets a
result that he could forget to use. `Front.Check.Walk.test` says for each form where its parts
lead. Where the value of such a form is wanted, both ways meet (`Cx.truth`).

What a test shows of a local, or of a field of a struct in one, stands in the flow, with what the
code calls it there. `Cx.see` looks it up behind each read.

That `x != None` holds of a `Variant` shows nothing: no rule asks for it.
-/

namespace Check.Test
open Types CoreK Out
open Front (DeclView)
open CoreE (EVar)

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
    return (← look (.trace m)).path.map fun p => { p with fields := p.fields ++ [x] }
  | _, _ => return none

/-- Whether the local whose name `n` is has a value, and what a test has shown of `n`. -/
def shownAt (c : Cx) (n : UInt32) (on : Option UInt32) : Judge St (Option ((_ : View) × Trace × Path)) := do
  let some p ← pathOf n on | return none
  if p.fields.isEmpty && (← look (.empty p.local_)) then
    let xs ← look .locals
    .refuse (.unassigned (xs.getD p.local_ default).name) ⟨c.site.piece, .name n⟩
  return (← look (.shown p)).map fun x => ⟨x.view, {}, p⟩

/-- Behind a read of the name or member `n`: what tests have shown of it, and where it stands. -/
def _root_.Check.Cx.see (c : Cx) (n : UInt32) (on : Option UInt32 := none) : Step :=
  Step.seq
    { run := fun v s =>
        let f := s.flow
        Step.found n s ((shownAt c n on).run v s) fun t p => pure (((f.seen p).bind (·.val)).bind fun a => a.2.checked t.ty)
      keeps := fun m l => Step.found_le l n _ _ (fun _ e => (shownAt c n on).known m l e) ((shownAt c n on).quiet m l) }
    (.trace n do
      match ← pathOf n on with
      | none => look (.trace n)
      | some p =>
        let t ← if p.fields.isEmpty then look (.held p.local_) else pure {}
        return { t with path := some p })

/-! ## Whether a value can be a `t` -/

/-- How a value of `u`, which is no `Option`, is tested for being a `t`. -/
inductive Probe : Ty → Ty → Type where
  /-- It always is one, and nobody asks (§3.1.3). -/
  | sure {u t : Ty} (h : Above u t) : Probe u t
  | asks {u s t : Ty} (h : How u s) (r : Names → Row [s] (.option t)) : Probe u t
  /-- An object, by its class and script. It is only looked at, so no reference is counted. -/
  | object {u t : Ty} (h : Above u Builtin.object) : Probe u t

/-- The place says nothing of what stands there but its kind and its class (§3.1.3 point 3). -/
def labels : Ty → Judge St Bool
  | .variant | .builtin _ | .cls _ [] | .option (.cls _ []) => return true
  | .enum_ e@(.engine ..) [] => widen.plain e
  | _ => return false

/-- How an `u` is tested for being a `t`. None if it can never be one, which is an error. The type is
written at `at_`. -/
def probe (c : Cx) (at_ : UInt32) (u t : Ty) : Judge St (Option (Probe u t)) := do
  if let some ⟨h⟩ ← isAbove c.Δ u t then return some (.sure h)
  let never : Judge St (Option (Probe u t)) := do .report ⟨.notTestable u t, .code (c.at_ at_), []⟩; return none
  -- A bare container or function is handed over as the engine has it.
  let from_ (bare : Option Builtin) : Judge St (Option (Probe u t)) :=
    if h : u = .variant then return some (h ▸ .asks .same (Library.variant_as · t))
    else if bare.any fun b => u == .builtin b then return some (.asks (.row (Library.variant_of · u)) (Library.variant_as · t))
    else never
  match t with
  | .builtin _ => from_ none
  | .enum_ e@(.engine ..) [] => if ← widen.plain e then from_ none else never
  | .array a => if ← labels a then from_ (some .bareArray) else never
  | .dict k w =>
    if !((← labels k) && (← labels w)) then return ← never
    let p ← from_ (some .bareDict)
    .demand (Front.mayHave c.Δ .key k) (Front.mayHave_no · ·) (.notTestable u t) (c.at_ at_)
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
    match t, u with
    -- What stands in a scene, its file tells.
    | .packedScene _, _ => return some <| .asks (.row (Library.variant_of · u)) (Library.variant_as · _)
    | _, .cls (.engine _) _ | _, .packedScene _ =>
      match ← isAbove c.Δ u Builtin.object with
      | some ⟨h⟩ => return some (.object h)
      | none => .stop (.syntax at_)
    -- The binding that the reference has (§3.1.3 point 2).
    | _, _ => return some (.asks .same (Library.object_recast · u _))

/-- What a type after `is` and `as` cannot be (§3.1.3). -/
def target (c : Cx) (at_ : UInt32) (t : Ty) : Judge St Unit :=
  let bad : Judge St Unit := .refuse (.badTarget t) (c.at_ at_)
  match t with
  | .void | .option _ => bad
  | .param _ => if Meet.object c.Δ t then pure () else bad
  | _ => pure ()

/-! ## The code -/

/-- What a test leaves in the code: the jumps where it holds, those where it does not, and the
value as which it has shown what was tested. -/
structure Parted where
  yes : List Emit.Jump := []
  no  : List Emit.Jump := []
  val : Option Any := none

section
variable (N : Names) (loc : CoreK.Loc)

/-- Goes on where `v` is a `Some`, with what is in it. The jump is where it is not. There is
nothing if the code has ended before. -/
def opened {a : Ty} (v : Val (.option a)) : W (Option (Val a × Emit.Jump)) := do
  -- The part is used for as long as the arm goes on, so a loan does not do.
  let v : Val (.option a) ← if v.x.loan.isNone then pure v else .ofVar' _ <$> modifyGet (·.keep v.x loc false false)
  let i ← N.id a
  let x ← modifyGet (·.fresh "p" i)
  let own := N.owns a && (← get).movable v.x
  let e ← if own then do modify (·.spend v.x); pure (.atom v.x.atom) else v.subject N loc
  let some [no, yes] ← modifyGet (·.split e [("None", []), ("Some", [x])]) | return none
  modify fun w => (w.resume yes.label).getD w
  return some (.ofVar' a { atom := .var x, type := i, own }, no)

/-- Goes on where no layer of `v` is `None`, with what is inside all of them. -/
def openedAll : (s : Ty) → Val s → W (List Emit.Jump × Option Any)
  | .option a, v => do
    let some (x, no) ← opened N loc v | return ([], none)
    let (js, r) ← openedAll a x
    return (no :: js, r)
  | _, v => return ([], some ⟨_, v⟩)

/-- The way on from here, if there is one. -/
def onward (no : List Emit.Jump) (val : Option Any) : W Parted := return { yes := (← modifyGet (·.leave)).toList, no, val }

/-- `v`, which is no `Option`, as a `t`, or `None`. -/
def ask {u t : Ty} (v : Val u) : Probe u t → W (Val (.option t))
  | .sure h => do (makeSome N).run N (.cons (← (How.up h).run N loc v) .nil) loc
  | .asks h r => do (r N).run N (.cons (← h.run N loc v) .nil) loc
  | .object _ => do
    let o ← (Builtin.asObject u (Γ := [u]) (.arg 0)).run N loc (.cons v .nil)
    (Library.object_as N t).run N (.cons o .nil) loc

/-- `v is t`. -/
def isCode (v : Any) {u t : Ty} (p : Probe u t) : W Parted := do
  let (js, x) ← openedAll N loc v.1 v.2
  let some x := x.bind fun x => x.2.checked u | return { no := js }
  match p with
  | .sure _ => onward js (some ⟨u, x⟩)
  | p =>
    let some (z, no) ← opened N loc (← ask N loc x p) | return { no := js }
    onward (js ++ [no]) (some ⟨t, z⟩)

/-- `v as t`: `Some`, or `None` where a layer of `v` is that or it is no `t`. -/
def asCode {u t : Ty} (p : Probe u t) : (s : Ty) → Val s → W (Val (.option t))
  | .option a, v => v.cases N .option (loc := loc) <|
      .cons (fun .nil => block ((makeNone N).run N .nil loc) loc) <|
      .cons (fun (.cons x .nil) => block (asCode p a x) loc) .nil
  | _, v => do
    let some x := v.checked u | return nothing _
    ask N loc x p

/-- `v != None`, where the type of `v` allows it. The code can go on behind either way. -/
def someCode (v : Any) : W Parted := do
  match v with
  | ⟨.option a, x⟩ =>
    let i ← N.id a
    let y ← modifyGet (·.fresh "p" i)
    let some [no, yes] ← modifyGet (·.split (← x.subject N loc) [("None", []), ("Some", [y])]) | return {}
    return { yes := [yes], no := [no], val := some ⟨a, .ofVar a y i⟩ }
  | ⟨.variant, x⟩ =>
    let b ← (Library.variant_isNil N).run N (.cons x .nil) loc
    let some [no, yes] ← modifyGet (·.split (.atom b.x.atom) [("true", []), ("false", [])]) | return {}
    return { yes := [yes], no := [no] }
  | _ => return {}

end

/-! ## The steps -/

/-- What a test makes of the flow where it holds. `p` is where the value stands that it tested, and
`what` what it has shown of that; nothing if it is what everybody knew. -/
def _root_.Check.Flow.learn (f : Flow) (p : Known (Option Path)) (what : Known (Option Shown)) (val : Option Any) : Flow :=
  match p, what with
  | .error r, _ => f.doubt r
  | .ok none, _ | .ok (some _), .ok none => f
  | .ok (some p), .error r => f.show_ p (.error r) none
  | .ok (some p), .ok (some x) =>
    -- The local has it now, so no step can take it for its own.
    let mine := val.map fun a => (⟨a.1, .ofVar' a.1 { a.2.x with own := false }⟩ : Any)
    let f := f.show_ p (.ok (some x)) mine
    match val, mine with
    | some a, some m => if a.2.x.own then f.holding (f.kept.push { root := p.local_, val := m }) else f
    | _, _ => f

theorem _root_.Check.Flow.learn_at (f : Flow) (p : Path) (x : Shown) (val : Option Any) :
    ∃ v, ∀ k, (f.learn (.ok (some p)) (.ok (some x)) val).at_ k = (f.show_ p (.ok (some x)) v).at_ k := by
  refine ⟨val.map fun a => ⟨a.1, .ofVar' a.1 { a.2.x with own := false }⟩, fun k => ?_⟩
  unfold Flow.learn
  dsimp only
  split
  · split
    · cases k <;> rfl
    · rfl
  · rfl

theorem _root_.Check.Flow.Le.learn {f g : Flow} (l : Flow.Le f g) {p q : Known (Option Path)} {a b : Known (Option Shown)}
    (h : ∀ x, p = .ok x → q = .ok x) (k : ∀ x, a = .ok x → b = .ok x) (u v : Option Any) : Flow.Le (f.learn p a u) (g.learn q b v) := by
  have plain (r : Reason) : Flow.Le (f.doubt r) (g.learn q b v) := by
    refine l.doubt r fun key n m => ?_
    rcases q with r' | _ | q
    · simp only [Flow.learn, Flow.doubt_at]
    · rfl
    · rcases b with r' | _ | x
      · simp only [Flow.learn, Flow.show_at]
      · rfl
      · obtain ⟨w, e⟩ := Flow.learn_at g q x v
        rw [e, Flow.show_at]
        cases key <;> simp_all
  rcases p with r | _ | p
  · exact plain r
  · rw [h _ rfl]; exact l
  · rw [h _ rfl]
    rcases a with r | _ | x
    · rcases b with r' | _ | y
      · exact l.show_ p (by simp) _ _
      · exact l.unsure p r _
      · obtain ⟨w, e⟩ := Flow.learn_at g p y v
        intro k i m
        rw [e]
        exact l.show_ p (a := .error r) (b := .ok (some y)) (by simp) none w k i m
    · rw [k _ rfl]; exact l
    · rw [k _ rfl]
      obtain ⟨w, e⟩ := Flow.learn_at f p x u
      obtain ⟨w', e'⟩ := Flow.learn_at g p x v
      intro k i m
      rw [e] at m
      rw [e']
      exact l.show_ p (fun _ h => h) w w' k i m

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
def _root_.Check.Flow.learnOf (f : Flow) (q : Writes) (p : Known (Option Path)) (what : Known (Option Shown)) (val : Option Any) : Flow :=
  match q, p with
  | .value, _ | .other, .ok _ | .path _, .ok none => f
  | .other, .error r => f.doubt r
  | .path q, .error r => f.show_ q (.error r) none
  | .path q, .ok (some p) => if p = q then f.learn (.ok (some p)) what val else f.show_ q (.error (.syntax 0xFFFFFFFF)) none

theorem _root_.Check.Flow.Le.learnOf {f g : Flow} (l : Flow.Le f g) (q : Writes) {p r : Known (Option Path)} {a b : Known (Option Shown)}
    (h : ∀ x, p = .ok x → r = .ok x) (k : ∀ x, a = .ok x → b = .ok x) (u v : Option Any) : Flow.Le (f.learnOf q p a u) (g.learnOf q r b v) := by
  -- Whatever is known of the path `q`, more is not lost than that.
  have other {q : Path} {x : Reason} : Flow.Le (f.show_ q (.error x) none) (g.learnOf (.path q) r b v) := by
    intro key i m
    rw [Flow.show_at] at m
    have rest : key ≠ .shown q → (g.learnOf (.path q) r b v).at_ key = g.at_ key := by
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
          · obtain ⟨w, e⟩ := Flow.learn_at g r y v
            rw [e, Flow.show_at]; cases key <;> simp_all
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
      · exact l.learn (fun _ e => e) k u v
      · exact l.show_ q (a := .error _) (b := .error _) (by simp) _ _

/-- What a test is, once the types are known. -/
structure Asked where
  /-- What it shows where it holds, if that is news. -/
  shown  : Option Shown
  /-- It has an error, which is reported, and where it held nobody would know what is shown. -/
  lost   : Option Reason := none
  /-- It can hold, and it can fail. -/
  canYes : Bool := true
  canNo  : Bool := true
  /-- The node whose value the code looks at, if it is another. -/
  of     : Option UInt32 := none
  code   : Names → CoreK.Loc → Any → W Parted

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

/-- The value of `e` is tested at `n`: where the test holds the flow goes to `yes`, and else to `no`. -/
def _root_.Check.Cx.asks (c : Cx) (n : UInt32) (e : Syntax.Expr) (yes no : Way) (j : Judge St Asked) : Step where
  run v s :=
    let q := s.writes e
    let e := e.id
    let p := (s.slot e).trace.map (·.path)
    let (x, ds) := j.run v s
    let js := s.emit (match x, s.any ((x.toOption.bind (·.of)).getD e) with
      | .ok a, some y => match a.canYes, a.canNo with
        | true, true | false, false => a.code c.N (c.loc n) y
        | true, false => onward [] none
        | false, true => do return { no := (← modifyGet (·.leave)).toList }
      | _, _ => do
        let some [a, b] ← modifyGet (·.split (.gap (.syntax n) []) [("true", []), ("false", [])]) | return {}
        return { yes := [a], no := [b] })
    (js.2.forks yes no (x.map (·.canYes)) (x.map (·.canNo)) (·.learnOf q p (x.bind Asked.what) js.1.val) id (js.1.yes, js.1.no)).say ds
  keeps {v w s t} h l := by
    have m {β : Type} (f : Asked → β) (b : β) (e : (j.run v s).1.map f = .ok b) : (j.run w t).1.map f = .ok b := by
      cases k : (j.run v s).1 with
      | error r => simp [k, Except.map] at e
      | ok a => rw [j.known h l k]; rw [k] at e; exact e
    have w (b : Option Shown) (e : (j.run v s).1.bind Asked.what = .ok b) : (j.run w t).1.bind Asked.what = .ok b := by
      cases k : (j.run v s).1 with
      | error r => simp [k, Except.bind] at e
      | ok a => rw [j.known h l k]; rw [k] at e; exact e
    refine St.Le.say (St.Le.forks (l.emit _ _) yes no (m _) (m _) (fun k => ?_) id _ _) (j.quiet h l)
    rw [writes_same l e]
    refine k.learnOf _ (fun x i => ?_) w _ _
    cases k : (s.slot e.id).trace with
    | error r => rw [k] at i; cases i
    | ok a => rw [(l.slot _).trace a k]; rw [k] at i; exact i

/-- The one way to `w` is that on which the code has ended last, and goes on. -/
def _root_.Check.Cx.resume (_ : Cx) (w : Way) : Step where
  run _ s :=
    let es := s.to w
    let s := s.without w
    match es with
    | [] => s
    | e :: _ =>
      let s := s.emit fun code => ((), match e.jumps with | [j] => (code.resume j.label).getD code | _ => code)
      s.2.withFlow e.flow
  keeps {v v' s t} _ l := by
    have k := l.ways w
    have l := l.without w
    dsimp only
    cases a : s.to w <;> cases b : t.to w <;> rw [a, b] at k
    · exact l
    · exact k.elim
    · exact k.elim
    · exact (l.emit _ _).onFlow k.1

/-! ### What each test is -/

/-- What stands under the layers of `Option`, and how many there are. -/
def _root_.Types.TyN.under : View → Nat × View
  | .option t => let (n, u) := under t; (n + 1, u)
  | t => (0, t)

/-- What is shown of the value of `e` if so many more layers are off and it is a `t`. Nothing if it
stands nowhere. -/
def news (e : UInt32) (layers : Nat) (t : View) : Judge St (Option Shown) := do
  let some p := (← look (.trace e)).path | return none
  match ← look (.shown p) with
  | some old => return some { old with view := t, layers := old.layers + layers }
  | none => return some { view := t, layers, base := ← look (.type e) }

/-- `e is t`, where the type is written at `at_`. -/
def isAsked (c : Cx) (e at_ : UInt32) (t : Judge St View) : Judge St Asked := do
  let (k, u) := (← look (.type e)).under
  let t ← t
  target c at_ t.ty
  let some p ← probe c at_ u.ty t.ty
    | return { shown := none, lost := some (.here (c.at_ at_)), canYes := false, code := fun _ _ _ => return {} }
  let sure := p matches .sure _
  let shown ← if sure && k = 0 then pure none else news e k (if sure then u else t)
  return { shown, canNo := !(sure && k = 0), code := fun N loc v => isCode N loc v p }

/-- `e != None`; `op` is what stands at `at_` between them. -/
def someAsked (c : Cx) (e at_ : UInt32) (op : SyntaxKinds.BinaryOp) : Judge St Asked := do
  let t ← look (.type e)
  match t with
  | .option a =>
    -- Of a constant it is known (§3.7.1 point 5).
    let w := (← look (.worth e)).now?
    return { shown := ← news e 1 a, canYes := !(w matches some .none), canNo := w.all (· matches .none), code := someCode }
  | .variant =>
    let w := (← look (.worth e)).now?
    return { shown := none, canYes := !(w matches some .none), canNo := w.all (· matches .none), code := someCode }
  | _ => do
    -- The type alone decides that, so nothing about `e` is unknown behind it.
    .report ⟨.noOperator op t.ty .void, .code ⟨c.site.piece, .operator at_ 0⟩, []⟩
    return { shown := none, code := fun _ _ _ => do
      let some [yes, no] ← modifyGet (·.split (.gap (.syntax at_) []) [("true", []), ("false", [])]) | return {}
      return { yes := [yes], no := [no] } }

/-- `e as t` at `n`, where the type is written at `at_`. -/
def _root_.Check.Cx.cast (c : Cx) (n e at_ : UInt32) (t : Judge St View) : Step :=
  Step.maybe n [e] (α := fun _ => (u : Ty) × (t : Ty) × Probe u t)
    (do
      let (k, u) := (← look (.type e)).under
      let t ← t
      target c at_ t.ty
      let some p ← probe c at_ u.ty t.ty | .stop (.here (c.at_ at_))
      return some ⟨if k = 0 && p matches .sure _ then t else .option t, {}, u.ty, t.ty, p⟩)
    fun r ⟨u, _, p⟩ xs _ => do
      let some ⟨s, v⟩ := xs.head?.join | return none
      match p, v.checked u with
      | .sure h, some x => return (← (How.up h).run c.N (c.loc n) x).checked r.ty
      | _, _ => return (← asCode c.N (c.loc n) p s v).checked r.ty

/-! ## Constants

Which value a condition has, only the part `constants` can say in general. Until then this tells
the expressions that are no constant for sure, and those that need no computing. -/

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
  | .subscript _ e :: ls => do match ← loose e with | none => looseLinks ls | r => return r
  | .try_ l :: _ => return some l.id

def looseArgs : List Arg → Judge St (Option UInt32)
  | [] => return none
  | .value e :: as | .named _ _ e :: as => do match ← loose e with | none => looseArgs as | r => return r

end

/-- What `e` is worth, which has been worked out. Only who needs it asks, for a constant that has to
be computed is an error here. -/
def worthOf (c : Cx) (e : Expr) : Judge St Worth := do
  match ← loose e with
  | some m => return .not m
  | none => known e
where
  known : Expr → Judge St Worth
    | .paren _ e => known e
    | .literal _ (.bool b) => return .is (.bool b)
    | .literal _ .none | .literal _ .null => return .is .none
    -- What it is, nobody asks: it is no `bool`.
    | .literal .. => return .is .later
    | .name l _ => do
      match ← look (.thing l.id) with
      | .local x => look (.constant x)
      | _ => Check.unwritten "constants" (c.at_ l.id)
    | e => Check.unwritten "constants" (c.at_ e.id)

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

/-- `e is t` at `n`, where `m` works out `e`. -/
def _root_.Check.Cx.testType (c : Cx) (n : UInt32) (e : Syntax.Expr) (t : Syntax.TypeExpr) (m : Step) (to : Exits) : Step :=
  (c.valueFor e.id (pure none) m).seq (c.asks n e to.1 to.2 (isAsked c e.id (Front.Written.ofType t).at_ (c.written t)))

/-- `c` for `t`, which can be a type or a value. -/
def _root_.Check.Cx.orType (c : Cx) (t : Syntax.Expr) : Cx :=
  { c with unlessType := some do if ← c.isTypeArg t then .stop (.syntax t.id) }

/-- `is_instance_of(e, t)` at `n`, where `m` works out `e`. With a type it is `e is t`. Else the
engine compares, for a `Script` or a number that stands for a kind, and that shows nothing (§3.1.3).
Then `call`, which has `t` from `Cx.orType`, leaves its result at the node `k`. -/
def _root_.Check.Cx.testInstance (c : Cx) (n : UInt32) (e : Syntax.Expr) (k : UInt32) (t : Syntax.Expr) (m call : Step) (to : Exits) : Step :=
  (c.valueFor e.id (do return if ← c.isTypeArg t then none else some .variant) m).seq <| call.seq <|
    c.asks n e to.1 to.2 do
      match ← c.typeArg t with
      | some u => isAsked c e.id t.id (pure u)
      | none =>
        let _ ← look (.type k)
        return { shown := none, of := some k, code := onBool }
where
  onBool (_ : Names) (_ : CoreK.Loc) (v : Any) : W Parted := do
    let some b := v.2.checked (.builtin .bool) | return {}
    let some [yes, no] ← modifyGet (·.split (.atom b.x.atom) [("true", []), ("false", [])]) | return {}
    return { yes := [yes], no := [no] }

/-- `e != None` at `n`, where `m` works out `e`. -/
def _root_.Check.Cx.testSome (c : Cx) (n : UInt32) (op : SyntaxKinds.BinaryOp) (e : Syntax.Expr) (m : Step) (to : Exits) : Step :=
  (c.valueFor e.id (pure none) m).seq ((Step.worth e.id (worthOf c e)).seq (c.asks n e to.1 to.2 (someAsked c e.id n op)))

end Check.Test
