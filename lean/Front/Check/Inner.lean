import Front.Check.Rows

/-
Entries that are written while another one is: lambdas (§3.3 point 5), and what `f.bind(...)` makes
(§3.3 point 4).

Each is an entry of its own in the unit (`Tables.entries`). In front of its parameters stands what it is
lent, and the request that makes the function value keeps copies of that
(tests/core-e/pending/closure.e and bind.e).
-/

namespace Check.Inner
open Types CoreK Out
open CoreE (EVar)

/-- A writer for the entry, with its context. What comes back is that of the code around, without its
tables. -/
def begin_ : W Emit.Writer := do
  let outer ← modifyGet fun w => match w with
    | { tables, builtins, numbers, frames, .. } =>
      ({ w with tables := {}, builtins := #[], numbers := {}, frames }, { tables, builtins, numbers })
  let c ← modifyGet fun w => let (c, tables) := w.tables.named "Ctx"; (c, { w with tables })
  let ctx ← modifyGet (·.fresh "ctx" c)
  modify ({ · with ctx })
  return outer

/-- A variable of the entry for a value of the type `t`. -/
def variable_ (N : Names) (hint : String) (t : Ty) : W (EVar × Any) := do
  let i ← N.id t
  let x ← modifyGet (·.fresh hint i)
  return (x, ⟨t, .ofVar t x i⟩)

/-- The entry is finished, and the code around goes on. `key` and `name` are those of the entry, which gives
an `r`. It is lent `kept` and gets `own`. `counts`: a call of it counts, and raises an error where there
are too many (§4.1.3 point 1). -/
def finish (N : Names) (key : Lean.Name) (name : String) (outer : Emit.Writer) (kept own : List EVar) (r : Ty) (counts : Bool) : W Unit := do
  let output ← if r = .void then pure [] else (fun i => [i]) <$> N.id r
  let typeOf (x : EVar) : W TyId := return (← get).types.getD x.toNat 0
  let lent ← kept.mapM fun x => do
    let i ← typeOf x
    if !(← get).tables.owns i then return (x, i)
    let i ← modifyGet fun w => let (b, tables) := w.tables.type (.borrow i) {}; (b, { w with tables })
    return (x, i)
  let ctx := (← get).ctx
  let params := (ctx, ← typeOf ctx) :: lent ++ (← own.mapM fun x => return (x, ← typeOf x))
  modify fun w => match w with
    | { tables, builtins, numbers, frames, last, holes, leads, vars, labels, .. } =>
      let body := Emit.finish leads (Emit.wrap holes holes.size frames ((last.map Emit.Last.whole).getD (.ret [])))
      let entry : DraftEntry := { name, params, outputs := output, body, vars := vars.mapIdx fun i n => s!"{n}_{i}", labels }
      let (_, contracts) := tables.contracts.get ⟨key, #[]⟩ fun _ =>
        { name, typeParams := #[], inputs := (params.map (·.2)).toArray, outputs := output.toArray, delta := some counts, thread := none
          version := none, exits := #[⟨.ok⟩, ⟨.fault⟩, ⟨.stop⟩], effects := #[] }
      let tables := { tables with contracts, entries := tables.entries.push entry }
      { outer with tables := if counts then tables.raised "CallDepth" else tables, builtins, numbers }

end Check.Inner
