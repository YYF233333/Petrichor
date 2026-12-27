module

public import CoreK.Check
public import CoreK.Text

public section

/- For the proofs a function is a handle. Its signature describes the call
and its possible answers. The VM supplies the entry and captured inputs.
Delivery recovers that signature from the variable of each call edge and
compares the expansion with the admitted program (§8.2.1 point 3). -/

namespace CoreK.Invoke

def name := "func.call"
def runName := "func.call.run"

def isName (s : String) : Bool := s == name || s == runName

def storage (f : TyId) (family : String) (content : TyId) : Storage :=
  { name := family, targs := #[f], locators := #[f], content, access := .read, shared := true }

def row (p : Program) (f : TyId) (stops : Bool := false) : Except String Request := do
  let some (.func args 0 none result) := p.types[f.toNat]? | throw "the call needs a fixed-arity function"
  let inputs := #[p.findTy .ctx, f] ++ args
  let outputs := if p.types[result.toNat]? == some (.tuple #[]) then #[] else #[result]
  let read (family : String) (k : Kind) : Except String PLeaf := do
    unless p.storageNamed family #[f] == some (storage f family (p.findTy k)) do throw s!"the function needs {family}"
    return .read family #[f] [.arg 1]
  let live : Pre := { check := "", args := [← read "rt.callable" .bool], fault := "BindingTerminated" }
  let depth : Pre := { check := "depthOk", args := [← read "rt.call_depth" .int], fault := "CallDepth" }
  let mut replies : Array Reply := #[{ tag := "ok", payload := outputs },
    { tag := "fault", kind := .fault, payload := #[p.findTy .fault] }]
  if stops then
    let reason := p.findTy .reason
    if reason == noRef then throw "the call needs Reason"
    replies := replies.push { tag := "stop", kind := .stop, payload := #[reason] }
  return { name := if stops then runName else name, targs := #[f], params := inputs,
           take := (p.ownPos args).map (· + 2), borrows := #[1], yields := true,
           pres := [live, depth], replies }

/-- Blocks that `b` may step to when executing in `run(t)`: every edge target,
except the `sync` arm of a `case` on a `Ctx` variable. -/
def runSuccs (p : Program) (e : Entry) (ds : Array Site) (b : Block) : List Nat :=
  match b.edge with
  | .case (.var x) arms =>
    if p.kindOf (varTyAt e (siteOf ds x)) == .ctx then
      arms.toList.filterMap fun a => if a.tag == ExecCtx.sync.tag then none else some a.target.block.toNat
    else arms.toList.map (·.target.block.toNat)
  | edge => edge.targets.toList.map (·.block.toNat)

/-- Over-approximation of blocks reachable from block 0 in `run(t)`. -/
def runReach (p : Program) (e : Entry) (ds : Array Site) : Array Bool :=
  let n := e.blocks.size
  go n n ((Array.replicate n false).setIfInBounds 0 true)
where
  go (n : Nat) : Nat → Array Bool → Array Bool
    | 0, seen => seen
    | fuel + 1, seen =>
      let next := (List.range n).foldl (init := seen) fun acc i =>
        if acc[i]?.getD false then
          (runSuccs p e ds (e.blocks[i]?.getD default)).foldl (fun a j => a.setIfInBounds j true) acc
        else acc
      if next == seen then seen else go n fuel next

/-- Executable closure certificate: `reach` covers block 0 and is closed under `runSuccs`. -/
def runClosed (p : Program) (e : Entry) (ds : Array Site) (reach : Array Bool) : Bool :=
  reach.size == e.blocks.size &&
  (e.blocks.size == 0 || reach[0]?.getD false) &&
  (List.range e.blocks.size).all fun i =>
    !(reach[i]?.getD false) ||
    (runSuccs p e ds (e.blocks[i]?.getD default)).all fun j => j < reach.size && reach[j]?.getD false

def expand (p : Program) : Except String Program := do
  if p.requests.any (isName ·.name) then throw "a function call is not a host request"
  unless p.entries.any (·.blocks.any (·.edge matches .call (.var _) ..)) do return p
  let mut requests := p.requests
  let mut entries := #[]
  for e in p.entries do
    if !e.blocks.any (·.edge matches .call (.var _) ..) then
      entries := entries.push e
      continue
    let pureSync := (p.contractOf e.name).any (·.ctxs == [.sync])
    let ds := defSites e
    let reach := if pureSync then #[] else runReach p e ds
    let closed := pureSync || runClosed p e ds reach
    let mut blocks := #[]
    for hb : bi in [0:e.blocks.size] do
      let b := e.blocks[bi]
      let .call (.var fn) args loc arms := b.edge | do
        blocks := blocks.push b
        continue
      let stops := arms.any (·.tag == "stop")
      if !stops && !pureSync then
        unless closed && !(reach[bi]?.getD false) do
          throw s!"{e.name}: a call through a function outside sync"
      let ctx :: more := args.toList | throw s!"{e.name}: a call without its context"
      let t := varTyAt e (siteOf ds fn)
      let f := match p.types[t.toNat]? with | some (.borrow f) => f | _ => t
      let reqName := if stops then runName else name
      if !requests.any (fun r => r.name == reqName && r.targs == #[f]) then
        requests := requests.push (← row p f stops)
      let op : OpRef := { name := reqName, args := #[f], ref := noRef }
      blocks := blocks.push { b with edge := .ask op (ctx :: .var fn :: more).toArray loc arms }
    entries := entries.push { e with blocks }
  return { p with requests, entries }.link

def checkDelivered (p : Program) : CheckM Unit := do
  match expand p with
  | .ok expanded => check expanded
  | .error text => fail {} .subset "call-value" fun _ => text

def deliver (p : Program) : Except String Program := do
  unless p.requests.any (isName ·.name) do return p
  let entries ← p.entries.mapM fun e => do
    let blocks ← e.blocks.mapM fun b => do
      let .ask op args loc arms := b.edge | return b
      if !isName op.name then return b
      let ctx :: .var fn :: more := args.toList | throw s!"{e.name}: no function variable at a call"
      return { b with edge := .call (.var fn) (ctx :: more).toArray loc arms }
    return { e with blocks }
  let out := { p with entries, requests := p.requests.filter (!isName ·.name) }.link
  let back ← expand out
  unless back.requests.all p.requests.contains && { back with requests := p.requests }.link == p do
    throw "a function call differs from the checked program"
  return out

end CoreK.Invoke
