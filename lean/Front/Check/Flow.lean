module

public import Front.Check.Test
public import Front.Check.Decl.Omitted

public section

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

/-- Where an expression stands alone, or links stand on it, only a literal still needs a type. -/
def Cx.settle (c : Cx) (n : UInt32) : Step := .record n do
  match ← look (.got n) with
  | .waits s => .made <$> decide c.where_ s (← look (.goal n))
  | known => return known

/-- The statement at `n` belongs to a part that is not written yet. What it would do to the flow is not
known, and no other error follows from that. -/
def Cx.unwrittenHere (c : Cx) (part : String) (n : UInt32) : Step :=
  c.unwritten part n ≫ { run := fun _ s => s.mapFlow (·.lost (.here (c.at_ n))) }

/-- `m` works the node `n` out as a statement. -/
def Cx.runs (c : Cx) (n : UInt32) (m : Step) : Step := m ≫ c.settle n ≫ .report do
  let t ← look (.type n)
  if t matches .task _ | .result .. then .refuse (.dropped t.ty) (c.at_ n)

/-! ## Declarations -/

/-- The declaration at the node `n` has a name of its own in its block (§2.3.2). To be asked before
the name means the new one. -/
def Cx.fresh (c : Cx) (n : UInt32) (x : NameId) : Step := .report do
  let y :: _ ← look (.named x) | return
  let some old := (← look .locals)[y]? | return
  if old.block = c.inside.block then .refuse (.duplicate x) ⟨c.site.piece, .name n⟩ [.code ⟨c.site.piece, .name old.node⟩]

def Cx.local_ (c : Cx) (n : UInt32) (x : NameId) (kind : LocalKind) : LocalDecl := { name := x, kind, node := n, block := c.inside.block }

/-- `var x = e` at `n`, where `m` works `e` out. The type is that which is written, or that of `e`. `more` runs once `e` has
its value, before the name means the new local. -/
def Cx.declares (c : Cx) (n : UInt32) (x : NameId) (kind : LocalKind) (type : Option (Judge St View)) (e : UInt32) (m : Step)
    (more : Step := .stay) : Step :=
  let goal : Judge St (Option View) := match type with | some t => some <$> t | none => pure none
  let own : Judge St View := match type with
    | some _ => do match ← look (.goal e) with | some t => return t | none => .stop (.syntax n)
    | none => look (.type e)
  c.fresh n x ≫ .declare (c.local_ n x kind) e own (c.valueFor e goal m ≫ more)

/-- `const x = e` at `n`, where `m` works `e` out and `w` says what its value is worth (§3.6.3). -/
def Cx.declaresConst (c : Cx) (n : UInt32) (x : NameId) (type : Option (Judge St View)) (e : UInt32) (m : Step)
    (w : Judge St Worth) : Step :=
  c.declares n x .const type e m (.worth e w) ≫ .report (do let _ ← constant c.site.piece e)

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
  (Step.finds n do
    match ← look (.thing n) with
    | .type _ => return none
    | t =>
      let some f ← Read.valueOf c n t on | nomatch ← Read.noValue c n t
      return some f) ≫ Read.keyed c n on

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
  { decl := d, type := x.map (·.1), constant := .error (.syntax d.node), alias := .ok none, late := x.map (!·.2) }

def openNow (x : Known (View × Bool)) : Now := { empty := x.map (!·.2), held := .ok {} }

/-- A local without a value that is written: with the default of its type, or none yet. -/
def Step.declareOpen (d : LocalDecl) (j : Judge St (View × Bool)) : Step where
  run v s :=
    let (x, ds) := j.run v s
    (s.declare (openLocal d x) (openNow x)).say ds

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
      -- If a lambda has no type because `e` has none by itself, the reason is said here, where it was only looked at before.
      let alone : Judge St Bool := .look fun s => .ok ((s.slot c.inside.fn).goal matches .error _ && (s.slot e).got matches .no _)
      Step.want e (do if ← alone then return none else match ← t with | .void => return none | t => return some t) ≫ m ≫
        Step.on (fun s => (s.slot e).goal) fun
          | .ok none => c.settle e ≫ .report do
            unless (← look (.type e)) matches .void do .refuse .returnsValue (c.at_ n)
            if !c.inside.lambda then
              let some d ← decl? c.site.decl | .stop (.syntax n)
              if d.kind == .func && !d.typed && (← given_3_2_2 c.site.decl d .result).isNone then
                .refuse .noValue (c.at_ e)
          | _ => c.value e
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

/-- The two ways that a loop or a match can go. The check that decided them reports separately. -/
def Step.asked (yes no : Way) (a b : Judge St Bool) : Step where
  run v s := s.forks yes no (a.run v s).1 (b.run v s).1 id id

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
