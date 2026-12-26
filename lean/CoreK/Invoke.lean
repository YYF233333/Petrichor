import CoreK.Check
import CoreK.Text

/- Synchronous calls through a function value (§8.2.1 point 3).

The semantics represents a function by a handle. It knows what a call
takes, lends and returns but has no table of the entries behind handles.
Use that signature as a row for the two machines' common answer semantics.
Only the executor chooses the actual entry and passes its captured prefix.

The artifact has a call edge and no such row. Before delivery, read each
call back from its variable's type and compare the expanded program with
the one that passed admission, including preconditions and all exits. -/

namespace CoreK.Invoke

def name := "func.call"

def storage (f : TyId) (family : String) (content : TyId) : Storage :=
  { name := family, targs := #[f], locators := #[f], content, access := .read, shared := true }

/-- The binding check comes first. A function that enters an adapter which
counts no layer sees zero for this check (§4.1.3 point 2). -/
def row (p : Program) (f : TyId) : Except String Request := do
  let some (.func args 0 none result) := p.types[f.toNat]? | throw "the call needs a fixed-arity function"
  let inputs := #[p.findTy .ctx, f] ++ args
  let outputs := if p.types[result.toNat]? == some (.tuple #[]) then #[] else #[result]
  let read (family : String) (k : Kind) : Except String PLeaf := do
    unless p.storageNamed family #[f] == some (storage f family (p.findTy k)) do throw s!"the function needs {family}"
    return .read family #[f] [.arg 1]
  let live : Pre := { check := "", args := [← read "rt.callable" .bool], fault := "BindingTerminated" }
  let depth : Pre := { check := "depthOk", args := [← read "rt.call_depth" .int], fault := "CallDepth" }
  return { name, targs := #[f], params := inputs, take := (p.ownPos args).map (· + 2), borrows := #[1], yields := true
           pres := [live, depth], replies := #[{ tag := "ok", payload := outputs },
             { tag := "fault", kind := .fault, payload := #[p.findTy .fault] }] }

/-- Recover the rows used in the semantics from a delivered program. -/
def expand (p : Program) : Except String Program := do
  let mut requests := p.requests
  let mut entries := #[]
  for e in p.entries do
    if !e.blocks.any (·.edge matches .call (.var _) ..) then
      entries := entries.push e
      continue
    unless (p.contractOf e.name).any (·.ctxs == [.sync]) do throw s!"{e.name}: a call through a function outside sync"
    let ds := defSites e
    let mut blocks := #[]
    for b in e.blocks do
      let .call (.var fn) args loc arms := b.edge | do
        blocks := blocks.push b
        continue
      let ctx :: more := args.toList | throw s!"{e.name}: a call without its context"
      let t := varTyAt e (siteOf ds fn)
      let f := match p.types[t.toNat]? with | some (.borrow f) => f | _ => t
      if !requests.any (fun r => r.name == name && r.targs == #[f]) then
        requests := requests.push (← row p f)
      let op : OpRef := { name, args := #[f], ref := noRef }
      blocks := blocks.push { b with edge := .ask op (ctx :: .var fn :: more).toArray loc arms }
    entries := entries.push { e with blocks }
  return { p with requests, entries }.link

/-- Erase the internal call rows only after checking and linking the full
program. A file in a group has its own numbering of types and requests. -/
def deliver (p : Program) : Except String Program := do
  unless p.requests.any (·.name == name) do return p
  let entries ← p.entries.mapM fun e => do
    let blocks ← e.blocks.mapM fun b => do
      let .ask op args loc arms := b.edge | return b
      if op.name != name then return b
      let ctx :: .var fn :: more := args.toList | throw s!"{e.name}: no function variable at a call"
      return { b with edge := .call (.var fn) (ctx :: more).toArray loc arms }
    return { e with blocks }
  let out := { p with entries, requests := p.requests.filter (·.name != name) }.link
  let back ← expand out
  unless back.requests.all p.requests.contains && { back with requests := p.requests }.link == p do
    throw "a function call differs from the checked program"
  return out

end CoreK.Invoke
