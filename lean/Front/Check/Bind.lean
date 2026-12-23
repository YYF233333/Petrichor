import Front.Check.Choice
import Front.Check.Tasks
import Front.Check.Inner

/-
`f.bind(b, ...)`, whose function calls `f` with its own arguments and then these (§3.3 point 4).

How many arguments of its own it can have follows from what `f` takes and from where each bound value would
stand then. A number for which one of them does not fit is none. If the place wants a function that takes
just so many, that is the number.

The function is an entry of its own, which is lent `f` and the values that were bound, and converts them
where they land.
-/

namespace Check.Bind
open Types CoreK Out

/-- How values of these types become parameters of those. -/
inductive Lands : List Ty → List Ty → Type where
  | nil : Lands [] []
  | cons {s t : Ty} {ss ts : List Ty} (h : How s t) (hs : Lands ss ts) : Lands (s :: ss) (t :: ts)

def Lands.run (N : Names) (loc : Loc) : {ss ts : List Ty} → Lands ss ts → Vals ss → W (Vals ts)
  | _, _, .nil, .nil => return .nil
  | _, _, .cons h hs, .cons v vs => do return .cons (← h.run N loc v) (← hs.run N loc vs)

/-- One number of arguments: the types of the parameters that they go to, and those behind them, to which the
bound values go. -/
structure Case (kept : List Ty) where
  own   : List Ty
  bound : List Ty
  lands : Lands kept bound

/-- The function that is left, of the type `t`. -/
structure Left (ss : List Shape) (t : View) where
  F     : Ty
  /-- What `f` takes and gives. -/
  sig   : Rows.Sig
  kept  : List Ty
  how   : Choice.Builds ss (F :: kept)
  /-- From the smallest number on, each one more than the last. -/
  cases : List (Case kept)

/-! ## Which numbers there are -/

section
variable (c : Cx) (n : UInt32)

/-- The bound values `ss`, which the entry keeps as the types `ts`, for parameters of the types `ps`. -/
def lands : (ss : List Shape) → (ts ps : List Ty) → Judge St (Option (Lands ts ps))
  | [], [], [] => return some .nil
  | s :: ss, t :: ts, p :: ps => do
    let h : Option (How t p) ← match s with
      | .val m u from_ => convert { origin := from_, at_ := c.at_ m, Δ := c.Δ, is := u.ty, wants := p } t p
      | _ => pure (if h : t = p then some (h ▸ .same) else none)
    let hs ← lands ss ts ps
    return h.bind fun h => hs.map (.cons h)
  | _, _, _ => return none

/-- `f.bind(...)`, where `ss` are `f` and the bound values, for a place that wants the function type `goal`. -/
def left (goal : Option View) (ss : List Shape) : Judge St ((t : View) × Left ss t) := do
  let .val m (.func async req opt rest r) from_ :: bs := ss | .stop (.syntax n)
  if async then Check.unwritten "tasks" (c.at_ n)
  Check.valuedAll c.where_ bs
  let fixed := req ++ opt
  let param (i : Nat) : Option View := fixed[i]?.or rest
  let takes (k : Nat) : Bool := req.length ≤ k && (rest.isSome || k ≤ fixed.length)
  -- From the last number on, everything that is bound goes to the tail.
  let all := (List.range (fixed.length + 1)).filter fun k => takes (k + bs.length) && (rest.isSome || k + bs.length ≤ fixed.length)
  let only := match goal with
    | some (.func _ req [] none _) => if takes (req.length + bs.length) then some req.length else none
    | _ => none
  let numbers := only.elim all ([·])
  let bound (k : Nat) : List Ty := (List.range bs.length).filterMap fun i => (param (k + i)).map TyN.ty
  let mut good := []
  for k in numbers do
    if ← Choice.fitsAll c.Δ bs (bound k) then good := good ++ [k]
  let least :: _ := good
    | -- If one of them fits nowhere, that is the mistake.
      for (b, i) in bs.zipIdx do
        let ps := numbers.filterMap fun k => (param (k + i)).map TyN.ty
        let wrong ← ps.allM fun p => (!·) <$> Choice.fits c.Δ b p
        if let (true, p :: _) := (wrong, ps) then let _ ← fit c.where_ b p
      .refuse .bindLengths (c.at_ n)
  let most := least + good.length - 1
  if good != List.range' least good.length then .refuse .bindLengths (c.at_ n)
  -- What is still to be made has one type for all of them.
  let kept ← bs.zipIdx.mapM fun (b, i) => match b with
    | .val _ t _ => pure t.ty
    | _ => match (good.filterMap fun k => (param (k + i)).map TyN.ty).eraseDups with
      | [p] => pure p
      | _ => .refuse .bindLengths (c.at_ n)
  let own (k : Nat) : List View := (List.range k).filterMap param
  let tail := if only.isNone && most = fixed.length then rest else none
  if tail.isSome then .report ⟨.internal "functions: not written yet", .code (c.at_ n), []⟩
  let F := (ss.head?.elim .void fun | .val _ t _ => t.ty | _ => .void : Ty)
  let some how ← Choice.buildAll c.where_ ss (F :: kept) | .stop (.syntax n)
  let mut cases := []
  for k in good do
    let some ls ← lands c bs kept (bound k) | .stop (.syntax n)
    cases := cases ++ [{ own := (own k).map TyN.ty, bound := bound k, lands := ls }]
  let sig : Rows.Sig := { req := req.map TyN.ty, opt := opt.map TyN.ty, rest := rest.map TyN.ty, result := r.ty }
  return ⟨.mkFunc async (own least) ((own most).drop least) tail r, { F, sig, kept, how, cases }⟩

end

/-! ## Its code -/

/-- Variables of the entry, for values that it is lent or gets. `own`: nobody but the entry has them. -/
def variables (N : Names) (hint : String) (own : Bool) : (ts : List Ty) → W (List CoreE.EVar × Vals ts)
  | [] => return ([], .nil)
  | t :: ts => do
    let i ← N.id t
    let x ← modifyGet (if own then (·.fresh hint i) else (·.freshLent hint i))
    let (xs, vs) ← variables N hint own ts
    return (x :: xs, .cons (.ofVar' t { atom := .var x, type := i, inner := own }) vs)

/-- The entry calls `f`, and ends with what that gives. -/
def Case.run {kept : List Ty} (k : Case kept) (N : Names) (loc : Loc) (F : Ty) (sig : Rows.Sig) (f : Val F) (bs : Vals kept) (as : Vals k.own) : W Unit := do
  let called := do
    let ps ← k.lands.run N loc bs
    (Builtin.callValue F sig.req sig.opt sig.rest (k.own ++ k.bound) sig.result N).run N (.cons f (as.append ps)) loc
  let last ← if sig.result = .void then (fun _ => .ret []) <$> called else (fun b => .ret [b.code]) <$> block called loc
  modify (·.stop (.code last))

def Left.run (c : Cx) (n : UInt32) {ss : List Shape} {t : View} (l : Left ss t) (ps : PartsAll ss) : W (Val t.ty) := do
  let N := c.N
  let loc := c.loc n
  let vs ← l.how.run N c.loc ps
  let row := N.row c.entry
  let i := ((← get).tables.entries.filter (·.name.startsWith (row ++ ".as._"))).size
  let (key, name) : Lean.Name × String := (.num (`as ++ c.entry) i, s!"{row}.as._{i}")
  let outer ← Inner.begin_
  let (xs, .cons f bs) ← variables N "kept" false (l.F :: l.kept)
  let own ← match l.cases with
    | [k] => do
      let (ys, as) ← variables N "a" true k.own
      k.run N loc l.F l.sig f bs as
      pure ys
    | k :: ks => do
      let least := k.own.length
      let all := (ks.getLast?.getD k).own
      let p ← Packed.of N (all.take least) (all.drop least) none
      let y ← modifyGet (·.fresh "args" p.sum)
      let arms ← l.cases.mapM fun k => do
        let (ys, as) ← variables N "a" true k.own
        let around ← modifyGet (·.start)
        k.run N loc l.F l.sig f bs as
        let b ← modifyGet fun w => (w.hand, w)
        modify (·.back around)
        return (s!"A{k.own.length}", ys, ← modifyGet (·.whole b))
      modify (·.stop (.code (.case (.atom (.var y)) arms)))
      pure [y]
    | [] => pure []
  Inner.finish N key name outer xs own l.sig.result false
  (Rows.closure key name (l.F :: l.kept) t.ty N).run N vs loc "f"

end Check.Bind

namespace Check
open Types

/-- `f.bind(...)` at `n`, where `f` is the node `on`. -/
def Cx.binds (c : Cx) (n on : UInt32) (args : List UInt32) : Step :=
  Step.parts n (on :: args) (α := Bind.Left) (fun ss => do
    if c.entry matches .anonymous then Check.unwritten "functions" (c.at_ n)
    Bind.left c n (← look (.goal n)) ss) fun _ _ l ps => l.run c n ps

end Check
