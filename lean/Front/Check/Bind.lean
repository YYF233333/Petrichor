module

public import Front.Check.Choice

public section

/-
`f.bind(b, ...)`, whose function calls `f` with its own arguments and then these (§3.3 point 4).

How many arguments of its own it can have follows from what `f` takes and from where each bound value would
stand then. A number for which one of them does not fit is none. A target with a finite range of argument
counts limits the positions at which the bound values can land.

-/

namespace Check.Bind
open Types CoreK Out

section
variable (c : Cx) (n : UInt32)

/-- The bound values `ss`, which the entry keeps as the types `ts`, for parameters of the types `ps`. -/
def lands : List Shape → List Ty → List Ty → Judge St (Option (List Choice.ItemConversion))
  | [], [], [] => return some []
  | s :: ss, t :: ts, p :: ps => do
    let h : Option (How t p) ← match s with
      | .val m u from_ => convert { origin := from_, at_ := c.at_ m, Δ := c.Δ, is := u.ty, wants := p } t p
      | _ => pure (if h : t = p then some (h ▸ .same) else none)
    let some h := h | return none
    return (← lands ss ts ps).map (⟨h.unary⟩ :: ·)
  | _, _, _ => return none

/-- `f.bind(...)`, where `ss` are `f` and the bound values, for a place that wants the function type `goal`. -/
def left (goal : Option View) (ss : List Shape) : Judge St BoundCall := do
  let .val _ f _ :: bs := ss | .stop (.syntax n)
  let .func async req opt rest r := f | .stop (.syntax n)
  Check.valuedAll c.where_ bs
  let fixed := req ++ opt
  let param (i : Nat) : Option View := fixed[i]?.or rest
  let takes (k : Nat) : Bool := req.length ≤ k && (rest.isSome || k ≤ fixed.length)
  -- From the last number on, everything that is bound goes to the tail.
  let possible (k : Nat) := takes (k + bs.length)
  let goalRest := match goal with | some (.func _ _ _ (some _) _) => true | _ => false
  let limit := match goal with
    | some (.func _ reqG optG (some _) _) => max fixed.length (reqG.length + optG.length)
    | _ => fixed.length
  let wanted : List Nat := match goal with
    | some (.func _ reqG optG none _) => (List.range' reqG.length (optG.length + 1)).filter possible
    | some (.func _ reqG _ (some _) _) => (List.range' reqG.length (limit + 1 - reqG.length)).filter possible
    | _ => []
  let numbers := if wanted.isEmpty then (List.range (fixed.length + 1)).filter possible else wanted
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
      | p :: q :: _ => if wanted.isEmpty then .refuse .bindLengths (c.at_ n) else .refuse (.mismatch p q) (c.at_ b.at_)
      | [] => .refuse .bindLengths (c.at_ n)
  let own (k : Nat) : List View := (List.range k).filterMap param
  let tail := if (wanted.isEmpty || goalRest) && most = limit then rest else none
  let some build ← Choice.buildAll c.where_ bs kept | .stop (.syntax n)
  let moves ← good.mapM fun k => do
    let some how ← lands c bs kept (bound k) | .stop (.syntax n)
    return how
  let (reqOwn, optOwn) := (own least, (own most).drop least)
  let sig : FuncSig := { async, req := reqOwn.map TyN.ty, opt := optOwn.map TyN.ty, rest := tail.map TyN.ty, ret := r.ty }
  let type := View.mkFunc async reqOwn optOwn tail r
  return { fn := f.ty, sig, type, shapes := bs, kept, build, lands := moves }

def step (args : List UInt32) : Step :=
  let check := do
    let goal ← Judge.look fun s : St => if (s.slot n).prefixOnly then .ok none else (s.slot n).goal
    left c n goal (← args.mapM Step.shape)
  Step.put check fun x s =>
    match x with
    | .ok b =>
      let trace : Known Trace := (s.slot (args.headD n)).trace.map fun t => { bound := t.bound }
      s.put n { s.slot n with nested := some (.bind b), got := .val b.type, trace }
    | .error r => s.put n { s.slot n with nested := none, got := .no r }

end

end Check.Bind
