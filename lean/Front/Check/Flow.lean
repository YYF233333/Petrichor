import Front.Check.Test

/-
Statements (§3.7): what is reached, assigned and known behind each.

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

/-- When an expression stands alone, only a literal still needs a type. -/
def Cx.settle (c : Cx) (n : UInt32) : Step := .typed n do
  match ← look (.got n) with
  | .no r => .stop r
  | .val t => return t
  | .waits x => return (← decide c.where_ x (← look (.goal n))).1

/-- The statement at `n` belongs to a part that is not written yet. What it would do to the flow is not
known, and no other error follows from that. -/
def Cx.unwrittenHere (c : Cx) (part : String) (n : UInt32) : Step :=
  c.unwritten part n ≫ { run := fun _ s => s.mapFlow (·.lost (.here (c.at_ n))), keeps := fun _ l => l.mapFlow fun _ => .lost _ _ _ }

/-- `m` works the node `n` out as a statement. -/
def Cx.runs (c : Cx) (n : UInt32) (m : Step) : Step := m ≫ c.settle n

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
  c.fresh n x ≫ .declare (c.local_ n x kind) e own (c.valueFor e goal m)

/-- `const x = e` at `n`, where `m` works `e` out and `w` says what it is worth as a value of the type that is
written (§3.6.3). -/
def Cx.declaresConst (c : Cx) (n : UInt32) (x : NameId) (type : Option (Judge St View)) (e : UInt32) (m : Step)
    (w : Option View → Judge St Worth) : Step :=
  c.declares n x .const type e (m ≫ .worth e do w (← look (.goal e))) ≫ .report (do let _ ← constant c.site.piece e)

/-- The same without a written type, where `e` can name a type. Then `x` is another name for it
(§2.3.7). `m` finds what `e` stands for. -/
def Cx.declaresAlias (c : Cx) (n : UInt32) (x : NameId) (e : UInt32) (m : Step) (w : Judge St Worth) : Step :=
  let isType : Judge St (Option Front.Named) := do match ← look (.thing e) with | .type t => return some t | _ => return none
  c.fresh n x ≫ .declare (c.local_ n x .const) e
      (do match ← look (.thing e) with | .type _ => .stop (.syntax n) | _ => look (.type e))
      (m ≫ c.value e ≫ .worth e (do if (← isType).isSome then return .is .later else w)) isType
    ≫ .report do if (← isType).isNone then let _ ← constant c.site.piece e

/-- Read a value if this name does not denote a type. -/
def Cx.readOrType (c : Cx) (n : UInt32) (on : Option UInt32) : Step :=
  Step.maybe n do
    match ← look (.thing n) with
    | .type _ => return none
    | t =>
      let some f ← Read.valueOf c n t on | nomatch ← Read.noValue c n t
      return some (f.type, f.trace)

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
def Step.declareOpen (d : LocalDecl) (j : Judge St (View × Bool)) : Step where
  run v s :=
    let (x, ds) := j.run v s
    (s.declare (openLocal d x) (openNow x)).say ds
  keeps {v w s t} h l := by
    have m {β : Type} (f : View × Bool → β) (b : β) (e : (j.run v s).1.map f = .ok b) : (j.run w t).1.map f = .ok b := by
      cases k : (j.run v s).1 with
      | error r => simp [k, Except.map] at e
      | ok a => rw [j.known h l k]; rw [k] at e; exact e
    exact St.Le.say (St.Le.declare l (a := openLocal d (j.run v s).1) (b := openLocal d (j.run w t).1) (m := openNow (j.run v s).1)
      (n := openNow (j.run w t).1) ⟨rfl, m _, fun _ e => e, fun _ e => e⟩ (m _) (fun _ e => e)) (j.quiet h l)

/-- `var x: t` at `n`. -/
def Cx.declaresOpen (c : Cx) (n : UInt32) (x : NameId) (type : Option (Judge St View)) : Step :=
  c.fresh n x ≫ .declareOpen (c.local_ n x .var) (match type with
    | some t => do let t ← t; return (t, ← hasDefault c.Δ t)
    | none => .refuse (.needsType x) ⟨c.site.piece, .name n⟩)

/-! ## Ways out -/

/-- A lambda whose result is inferred records which `return`s can be reached.
An explicit result constrains the expression at the return site. -/
def Cx.returns (c : Cx) (n e : UInt32) (m : Step) : Step :=
  let check := match c.inside.gives with
    | none => m ≫ .want n (do return if ← look .live then some .void else none)
    | some t =>
      c.valueFor e (do match ← t with | .void => return none | t => return some t) m
        ≫ .report do
          if (← t) matches .void then
            let _ ← look (.type e)
            .refuse .returnsValue (c.at_ n)
  check ≫ .leave ⟨c.inside.fn, .out⟩

/-- `return` at `n`. -/
def Cx.returnsNone (c : Cx) (n : UInt32) : Step :=
  (match c.inside.gives with
    | none => .stay
    | some t => .report do
      match ← t with
      | .void => return
      | t => .refuse (.returnsNothing t.ty) (c.at_ n))
    ≫ .leave ⟨c.inside.fn, .out⟩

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
      c.region to.2 (c.region to.1 (test to ≫ .outcome k to.1 to.2) ≫ body ≫ .leave after))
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
  .aside <| c.region after (c.region to.2 (c.region to.1 (test to) ≫ .leave after) ≫
    (match message with
      | some (e, m) => c.valueFor e (pure (some string)) m
      | none => .stay))

end Check
