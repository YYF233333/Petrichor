import Front.Check.Test

/-
Statements (§3.7): what is reached, assigned and known behind each, and their code.

Every place where ways meet is a `Cx.region`, and a statement that ends the flow leaves to where
it goes on: the end of an `if`, a loop, the function. So nothing here compares two ways, or asks
which of them are taken.

`c.inside` tells a statement its function, its block and its loop. `Front.Check.Walk` gives the
steps of the parts.
-/

namespace Check
open Types CoreK Out
open Front (DeclView)
open Test (Exits exits)

local infixr:60 " ≫ " => Step.seq

/-! ## Steps that report, or settle -/

/-- Only what `j` reports. -/
def Step.report (j : Judge St Unit) : Step where
  run v s := s.say (j.run v s).2
  keeps h l := l.say (j.quiet h l)

/-- A value that still waits for a type gets its own, where nobody wants one (§3.2.3). -/
def Cx.settle (c : Cx) (n : UInt32) : Step where
  run v s := match (s.slot n).got with | .waits _ => (c.value n).run v s | _ => s
  keeps {v w s t} h l := by
    have lt := (l.slot n).got
    have k := (c.value n).keeps h l
    cases e : (s.slot n).got with
    | no r =>
      cases f : (t.slot n).got with
      | waits b => exact (Step.only_deliver n _ _ e).trans' k
      | _ => exact l
    | val a => rw [e] at lt; cases f : (t.slot n).got <;> rw [f] at lt <;> first | exact l | exact lt.elim
    | waits a => rw [e] at lt; cases f : (t.slot n).got <;> rw [f] at lt <;> first | exact k | exact lt.elim

/-- The statement at `n` belongs to a part that is not written yet. What it would do to the flow is not
known, and no other error follows from that. -/
def Cx.unwrittenHere (c : Cx) (part : String) (n : UInt32) : Step :=
  c.unwritten part n ≫ { run := fun _ s => s.mapFlow (·.lost (.here (c.at_ n))), keeps := fun _ l => l.mapFlow fun _ => .lost _ _ _ }

/-- `m` works the node `n` out as a statement. -/
def Cx.runs (c : Cx) (n : UInt32) (m : Step) : Step := .alone (c.loc n) (m ≫ c.settle n)

/-- What the locals and the values beside them are called has changed. -/
def renamed (a b : Flow) : Bool :=
  a.kept.size != b.kept.size || (List.range a.kept.size).any (fun k => !Meet.Cell.same (a.kept[k]?.map (·.val)) (b.kept[k]?.map (·.val)))
    || (List.range a.vals.size).any fun x => !Meet.Cell.same (a.vals.getD x none) (b.vals.getD x none)

/-- `m` as the statement at `n`, which can assign to locals. Its temporaries go at its end, so behind
what the locals were before (§4.3.1). -/
def Cx.statement (c : Cx) (n : UInt32) (m : Step) : Step where
  run v s :=
    let before := s.flow
    let start := s.emit (·.starts)
    let s := m.run v start.2
    let flow := s.flow
    let bare := { s with code := {} }
    let names := s.emit (ends v bare before flow start.1)
    names.2.withFlow (flow.revalue names.1)
  keeps h l :=
    have k := m.keeps h (l.emit (·.starts) (·.starts))
    (k.emit _ _).onFlow (k.now.revalue _ _)
where
  ends (v : DeclView) (s : St) (before flow : Flow) (outer : Emit.Writer.Outer) : W Flow.Called := do
    if !renamed before flow then
      modify (·.done outer (c.loc n))
      return Meet.calledOn flow
    let way ← modifyGet (·.leave)
    let block ← modifyGet fun w => (w.hand, w.back outer)
    return (← Meet.code c.N (c.loc n) c.Δ false v s before (way.toList.map (flow, ·)) flow block).1

/-! ## Declarations -/

/-- The declaration at the node `n` has a name of its own in its block (§2.3.2). To be asked before
the name means the new one. -/
def Cx.fresh (c : Cx) (n : UInt32) (x : NameId) : Step := .report do
  let y :: _ ← look (.named x) | return
  let some old := (← look .locals)[y]? | return
  if old.block = c.inside.block then .refuse (.duplicate x) ⟨c.site.piece, .name n⟩ [.code ⟨c.site.piece, .name old.node⟩]

def Cx.local_ (c : Cx) (n : UInt32) (x : NameId) (kind : LocalKind) : LocalDecl := { name := x, kind, node := n, block := c.inside.block }

/-- `var x = e` at `n`, where `m` works `e` out. The type is that which is written, or that of `e`. -/
def Cx.declares (c : Cx) (n : UInt32) (x : NameId) (kind : LocalKind) (type : Option (Judge St View)) (e : UInt32) (m : Step) : Step :=
  let goal : Judge St (Option View) := match type with | some t => some <$> t | none => pure none
  let own : Judge St View := match type with
    | some _ => do match ← look (.goal e) with | some t => return t | none => .stop (.syntax n)
    | none => look (.type e)
  c.fresh n x ≫ .declare c.N (c.local_ n x kind) (c.N.field x) e (c.loc n) own (c.valueFor e goal m)

/-- `const x = e` at `n`, where `m` works `e` out and `w` says what it is worth as a value of the type that is
written (§3.6.3). -/
def Cx.declaresConst (c : Cx) (n : UInt32) (x : NameId) (type : Option (Judge St View)) (e : UInt32) (m : Step)
    (w : Option View → Judge St Worth) : Step :=
  c.declares n x .const type e (m ≫ .worth e do w (← look (.goal e))) ≫ .report (do let _ ← constant c.site.piece e)

/-- The same without a written type, where `e` can name a type. Then `x` is another name for it
(§2.3.7). `m` finds what `e` stands for. -/
def Cx.declaresAlias (c : Cx) (n : UInt32) (x : NameId) (e : UInt32) (m : Step) (w : Judge St Worth) : Step :=
  let isType : Judge St (Option Front.Named) := do match ← look (.thing e) with | .type t => return some t | _ => return none
  c.fresh n x ≫ .declare c.N (c.local_ n x .const) (c.N.field x) e (c.loc n)
      (do match ← look (.thing e) with | .type _ => .stop (.syntax n) | _ => look (.type e))
      (m ≫ c.value e ≫ .worth e (do if (← isType).isSome then return .is .later else w)) isType
    ≫ .report do if (← isType).isNone then let _ ← constant c.site.piece e

/-- What the name or link `n` stands for, and its value if it is no type. `on` and `own` as in
`Read.step`. -/
def Cx.readOrType (c : Cx) (n : UInt32) (on : Option UInt32) (own : Bool) : Step :=
  Step.maybe n on.toList (α := Read.Load)
    (do
      match ← look (.thing n) with
      | .type _ => return none
      | t =>
        let some f ← Read.valueOf c n t on own | nomatch ← Read.noValue c n t
        return some ⟨f.type, f.trace, f.load⟩)
    fun _ l xs vals => l.run c n (match on with | some _ => xs.head?.join | none => c.self) vals

/-- Whether a variable of this type has a value without one that is written (§2.2.3). -/
def hasDefault (Δ : Env) : View → Judge St Bool
  | .variant | .builtin _ | .option _ | .array _ | .dict .. => return true
  | .enum_ (.engine ..) _ => return true
  | .enum_ (.script d) _ => do
    if (← decl? d).any (·.payload) then return false
    for k in ← .fact (.members d) do
      if (← decl? k).any (·.kind == .case) then
        match ← .item (.const k) with
        | .value (.int 0) => return true
        | .value _ => pure ()
        | _ => .stop (.item (.const k))
    return false
  | .struct_ d _ => do
    for k in ← .fact (.members d) do
      if (← decl? k).any fun e => e.kind == .field && !e.init then return false
    return true
  | .param p => return (Δ.bound? p).any (·.caps.contains .default)
  | _ => return false

/-- A local of this type, which has a default or not. -/
def openLocal (d : LocalDecl) (x : Known (View × Bool)) : Local :=
  { decl := d, type := x.map (·.1), constant := .error (.syntax d.node), alias := .ok none }

def openNow (x : Known (View × Bool)) : Now := { empty := x.map (!·.2), held := .ok {} }

/-- A local without a value that is written: with the default of its type, or none yet. -/
def Step.declareOpen (c : Cx) (d : LocalDecl) (loc : CoreK.Loc) (j : Judge St (View × Bool)) : Step where
  run v s :=
    let (x, ds) := j.run v s
    let name := c.N.field d.name
    let val := s.emit (match x with
      | .ok (t, true) => do
        let y ← (Library.value_default c.N t.ty).run c.N .nil loc
        return some ⟨t.ty, ← (← block (pure y) loc).var c.N name⟩
      -- What nobody holds needs no place before it is there.
      | .ok (t, false) => if c.N.owns t.ty then some <$> do return ⟨t.ty, ← noValue c.N name t.ty⟩ else pure none
      | .error _ => pure none : W (Option Any))
    (val.2.declare (openLocal d x) (openNow x) val.1).say ds
  keeps {v w s t} h l := by
    have m {β : Type} (f : View × Bool → β) (b : β) (e : (j.run v s).1.map f = .ok b) : (j.run w t).1.map f = .ok b := by
      cases k : (j.run v s).1 with
      | error r => simp [k, Except.map] at e
      | ok a => rw [j.known h l k]; rw [k] at e; exact e
    exact St.Le.say (St.Le.declare (l.emit _ _) (a := openLocal d (j.run v s).1) (b := openLocal d (j.run w t).1) (m := openNow (j.run v s).1)
      (n := openNow (j.run w t).1) ⟨rfl, m _, fun _ e => e, fun _ e => e⟩ (m _) (fun _ e => e) _ _) (j.quiet h l)

/-- `var x: t` at `n`. -/
def Cx.declaresOpen (c : Cx) (n : UInt32) (x : NameId) (type : Option (Judge St View)) : Step :=
  c.fresh n x ≫ .declareOpen c (c.local_ n x .var) (c.loc n) (match type with
    | some t => do let t ← t; return (t, ← hasDefault c.Δ t)
    | none => .refuse (.needsType x) ⟨c.site.piece, .name n⟩)

/-! ## Ways out -/

/-- The block ends with `last` and the flow leaves to `w`, where no code goes on. -/
def St.ends (s : St) (w : Way) (last : Code) : St :=
  let r := s.emit fun c => ((), c.stop (.code last))
  (r.2.way w (.ok true) id []).mapFlow (·.only (.ok false))

theorem St.Le.ends {s t : St} (l : St.Le s t) (w : Way) (a b : Code) : St.Le (s.ends w a) (t.ends w b) :=
  ((l.emit _ _).way w (fun _ h => h) (f := id) (g := id) id [] []).mapFlow (·.only fun _ h => h)

/-- `return e` at `n`, where `m` works `e` out. -/
def Cx.returns (c : Cx) (n e : UInt32) (m : Step) : Step :=
  match c.inside.gives with
  | none =>
    .out e (c.loc n) (m ≫ .want n (do return if ← look .live then some .void else none)) (fun _ _ s => s.ends ⟨c.inside.fn, .out⟩ (.ret []))
      fun _ _ _ _ _ _ _ l => l.ends _ _ _
  | some t =>
    .out e (c.loc n) (c.valueFor e (do match ← t with | .void => return none | t => return some t) m
        -- A call that gives nothing has no value, which is another error.
        ≫ .report do
          if (← t) matches .void then
            let _ ← look (.type e)
            .refuse .returnsValue (c.at_ n))
      (fun b _ s => s.ends ⟨c.inside.fn, .out⟩ (match b with | some ⟨_, b⟩ => .ret [b.code] | none => .gap (.syntax n) []))
      fun _ _ _ _ _ _ _ l => l.ends _ _ _

/-- `return` at `n`. -/
def Cx.returnsNone (c : Cx) (n : UInt32) : Step :=
  (match c.inside.gives with
    | none => .stay
    | some t => .report do
      match ← t with
      | .void => return
      | t => .refuse (.returnsNothing t.ty) (c.at_ n))
    ≫ { run := fun _ s => s.ends ⟨c.inside.fn, .out⟩ (.ret []), keeps := fun _ l => l.ends _ _ _ }

/-- What is wrong where the end of the function can be reached. The error stands at `at_`. -/
def Cx.ends (c : Cx) (at_ : Place) : Step := .report do
  let some t := c.inside.gives | return
  if ← look .live then
    match ← t with
    | .void => return
    | t => .refuse (.noReturn t.ty) at_

/-! ## Branches -/

/-- `if` at `n`: each condition with its node, and what runs where it holds. All of them meet in one
place, so a chain of `elif` is as deep as one `if`. -/
def Cx.branches (c : Cx) (n : UInt32) (bs : List (UInt32 × (Exits → Step) × Step)) (last : Step) : Step :=
  let after : Way := ⟨n, .after⟩
  c.region after (.each (bs.map fun (k, test, body) =>
      let to := exits k
      c.region to.2 (c.region to.1 (test to) ≫ body ≫ .leave after))
    ≫ last ≫ .leave after)

/-- `m`, of which nothing is known behind it. -/
def Step.aside (m : Step) : Step where
  run v s := let f := s.flow; (m.run v s).withFlow f
  keeps h l := (m.keeps h l).flow l

/-- `assert(k, e)` at `n`. A build for release leaves it out, so nothing behind it knows that `k`
holds. `m` works `e` out, where `k` does not hold. -/
def Cx.asserts (c : Cx) (n k : UInt32) (test : Exits → Step) (message : Option (UInt32 × Step)) : Step :=
  let after : Way := ⟨n, .after⟩
  let to := exits k
  let string : View := .builtin .string
  let fail (m : Option (Val string.ty)) : W Unit := do
    let text ← match m with | some x => pure x | none => return ← fails (.lit _ (.str "") (← c.N.id string.ty))
    fails text
  .aside <| c.region after (c.region to.2 (c.region to.1 (test to) ≫ .leave after) ≫
    (match message with
      | some (e, m) => c.valueFor e (pure (some string)) m ≫ stops fun s => (s.any e).bind fun a => a.2.checked string.ty |>.map fail
      | none => stops fun _ => some (fail none)))
where
  fails (x : Val (.builtin .string)) : W Unit := do
    let b ← raise .void "AssertFailed" (some x) c.N (c.loc n)
    modify (·.stop (.code b.code))
  /-- The code ends with the error. -/
  stops (code : St → Option (W Unit)) : Step :=
    { run := fun _ s => (s.emit ((code s).getD (modify (·.stop (.code (.gap (.syntax n) [])))))).2.mapFlow (·.only (.ok false))
      keeps := fun _ l => (l.emit _ _).mapFlow (·.only fun _ h => h) }

/-- `breakpoint` at `n`. -/
def Cx.breaks (c : Cx) (n : UInt32) : Step where
  run _ s := (s.emit do
    let row : Row [] .void := request c.N `rt.break [] [] { yields := true, site := true }
    let _ ← row.run c.N .nil (c.loc n)).2
  keeps _ l := l.emit _ _

end Check
