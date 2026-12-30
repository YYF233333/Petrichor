/-
Executable semantics of the Core-K subset.

A frame carries its holdings explicitly: `held` lists what it has to release
(`Value.tokens`). Releasing or handing over a holding the frame does not have, leaving
holdings behind at an `end`, reading a variable that has no value, and running
an op outside its precondition are stuck states, not silent steps.

The host is an adversary bound by Σ. At an `ask` it picks any declared reply
with payload values of the declared types, and at a `park` it resumes with a
value of the ticket's type or stops the task; a resume on a store where the
call key's precondition is false (the thread is too deep) enters the park's
`deep` arm instead of `resume` (§8.2.3 point 5). It may also not answer yet
(`Input.none`), which leaves the frame waiting. When it answers it may first replace
every storage slot by any value of the slot's content type, which stands for
callbacks and other code running while control is away.
-/
module

public import Std.Data.HashMap
public import CoreK.Check

public section

namespace CoreK
open Std


mutual

/-- Read the selected payload at its new types. Only references seen at
an engine type lose their binding (§8.2.1). -/
def Program.viewVal (p : Program) (t : TyId) (v : Value) : Value :=
  match p.kindOf (p.deref t) with
  | .cls .object => v.unbind
  | .sum arms => match v with
    | .arm tag w => .arm tag (p.viewAll ((arms.lookup tag).getD []) w)
    | _ => v
  | _ => v

def Program.viewAll (p : Program) : List TyId → Value → Value
  | t :: ts, .pair v w => .pair (p.viewVal t v) (p.viewAll ts w)
  | _, w => w

end

/-- Object `o`, whose script is of class `n`, is one of type `t`.

- `n` is a class of the program, and `t` is it or stands above it.
- `o` is `RefCounted` only where references of `n` carry a holding (`Program.classHolds`).
- `n` leaves no slot open. `checkWhole` sees to that for each class that has objects
  (`filled_of_objects`), and no other class gets a binding, as only the entry of its row
  of `attachKey` starts one.

With `n` empty the program is not told the class. Nothing can be dispatched on such an
object, so it is one of those types only that no slot is seen through. -/
def Program.isOf (p : Program) (o : UInt64) (n : String) (t : TyId) : Bool :=
  if n.isEmpty then (p.nameOf t).all fun c => p.slots.all fun (_, r) => !(p.above c).contains r
  else p.isClass n && (p.nameOf t).any (p.above n).contains && (!isCounted o || p.classHolds n) && p.filled n

/-- An object that somebody has to release stands only where the type `t`
carries a holding, and one with a binding where its class is `t` or below it.
For other leaves the kind decides whether there is a holding (`Program.ownLeaf`). -/
def Program.objectOk (p : Program) (v : Value) (t : TyId) : Bool :=
  match v with
  | .obj o => !isCounted o || p.owns t
  | .bound o _ n => (!isCounted o || p.owns t) && p.isOf o n t
  | _ => true

mutual

/-- `v` is a value of type `t`. -/
def Program.hasTy (p : Program) : Value → TyId → Bool
  | .full w, t => match p.kindOf (p.deref t) with
    | .opt a => p.hasTy w a
    | _ => false
  | .node tag w, t => match p.kindOf (p.deref t) with
    | .prod ts => tag.isNone && p.boxed (p.deref t) && p.hasTyAll w ts
    | .sum arms => p.boxed (p.deref t) && ((tag.bind (arms.lookup ·)).any (p.hasTyAll w))
    | _ => false
  | .arm tag w, t => match p.kindOf (p.deref t) with
    | .sum arms => match arms.lookup tag with
      | some ts => !p.boxed (p.deref t) && p.hasTyAll w ts
      | none => false
    | _ => false
  | .pair v w, t => match p.kindOf (p.deref t) with
    | .prod (u :: us) => !p.boxed (p.deref t) && (p.hasTy v u && p.hasTyAll w us)
    | _ => false
  | .seg w, t => match p.kindOf (p.deref t) with
    | .seg a => p.hasTyEach w a
    | _ => false
  | .empty, t => match p.kindOf (p.deref t) with
    | .opt _ => true
    | _ => false
  | .ticket _, t => match p.kindOf (p.deref t) with
    | .ticket _ => true
    | _ => false
  | v, t => v.ofKind (p.kindOf (p.deref t)) && p.objectOk v (p.deref t)

/-- `v` is the product of values of the types `ts`. -/
def Program.hasTyAll (p : Program) : Value → List TyId → Bool
  | .unit, [] => true
  | .pair v w, t :: ts => p.hasTy v t && p.hasTyAll w ts
  | _, _ => false

/-- `v` is a product of values of type `t`, any number of them. -/
def Program.hasTyEach (p : Program) : Value → TyId → Bool
  | .unit, _ => true
  | .pair v w, t => p.hasTy v t && p.hasTyEach w t
  | _, _ => false

end

def Program.hasTys (p : Program) : List Value → List TyId → Bool
  | [], [] => true
  | v :: vs, t :: ts => p.hasTy v t && p.hasTys vs ts
  | _, _ => false

/-- Slot contents keyed by storage family and locator values. -/
abbrev Store := HashMap (UInt32 × List Value) Value

def Program.storeOk (p : Program) (s : Store) : Prop :=
  ∀ (k : UInt32 × List Value) (v : Value), s[k]? = some v →
    p.hasTy v ((p.storages[k.1.toNat]?.map (·.content)).getD noRef) = true

/-! ## Facts on the store -/

/-- The content of slot `s[ts](vs)`; `none` where the slot is `Empty` or no
family has that key. -/
def Program.readSlot (p : Program) (store : Store) (s : String) (ts : Array TyId) (vs : List Value) : Option Value :=
  (p.storageId? s ts).bind fun i => store[(UInt32.ofNat i, vs)]?

/-- Primitive `pred` gives `true` on `vs`; with `pred` empty, `vs` is `[true]`. -/
def predHolds (pred : String) (vs : List Value) : Bool :=
  if pred.isEmpty then vs == [.bool true]
  else match Fn.byName pred with
    | some q => q.run vs == some (.bool true)
    | none => false

/-- Precondition `pr` holds of operands `vs` on `store`. A read of an `Empty`
slot makes it false. -/
def Pre.holds (p : Program) (store : Store) (vs : List Value) (pr : Pre) : Bool :=
  let arg : PArg → Option Value
    | .arg i => vs[i]?
    | .lit l => l.value
  let leaf : PLeaf → Option Value
    | .val a => arg a
    | .read s ts ls => (ls.mapM arg).bind (p.readSlot store s ts)
  match pr.args.mapM leaf with
  | some ws => predHolds pr.check ws
  | none => false

/-! ## Frames and states -/

abbrev Env := Array (Option Value)

def Env.get (env : Env) (x : VarId) : Option Value := (env[x.toNat]?).join

def Env.bind (env : Env) : List VarId → List Value → Env
  | x :: xs, v :: vs => Env.bind (env.setIfInBounds x.toNat (some v)) xs vs
  | _, _ => env

def evalAtom (env : Env) : Atom → Option Value
  | .var x => env.get x
  | .lit l => l.value

def evalAtoms (env : Env) : List Atom → Option (List Value)
  | [] => some []
  | a :: as => do
    let v ← evalAtom env a
    let vs ← evalAtoms env as
    return v :: vs

/-- What the values at positions `pos` have to release. -/
def pickTokens (vs : List Value) (pos : Array UInt32) : List Value :=
  pos.toList.flatMap fun k => (vs[k.toNat]?.map Value.tokens).getD []

/-- Removes one holding for each of the list; `none` if one is missing. -/
def eraseAll (held : List Value) : List Value → Option (List Value)
  | [] => some held
  | o :: os => if held.contains o then eraseAll (held.erase o) os else none

/-- A running entry. What its values have to release (`Value.tokens`) somebody
holds: the frame itself (`held`), somebody else for as long as the frame runs
(`lent`), or a slot, until its next change (`loans`). -/
structure Frame where
  entry : Nat
  block : Nat
  pc : Nat
  env : Env
  held : List Value
  /-- Of the inputs typed `&A`, and the run's own task. What the frame has as an
  `Unowned` counts as well: it may outlive its object, and whoever takes one looks
  whether the object is there. -/
  lent : List Value := []
  /-- What the frame read of slots since its last `swap`, call, request or `park`,
  each of which may change a slot. -/
  loans : List Value := []
  deriving Inhabited

inductive Stuck where
  /-- A variable without a value was read. -/
  | undefined
  /-- A holding the frame does not have was released, stored or handed over. -/
  | unheld
  /-- Holdings were left at an `end`. -/
  | leak
  /-- A value was lent on, or named a slot, that nobody holds any more. -/
  | dead
  | noArm
  | noBlock
  | noEntry
  | badOp
  | badValue
  /-- The host answered outside its contract. -/
  | badInput
  /-- A form that has no semantics yet. -/
  | pending
  deriving Repr, BEq, DecidableEq, Inhabited

inductive Status where
  | run
  /-- `given` goes with the results; `handed` goes to the finisher. -/
  | done (k : ExitKind) (vals : List Value) («given» : List Value) (handed : List Value)
  | stuck (why : Stuck)
  deriving Inhabited

structure State where
  stack : List Frame
  store : Store
  status : Status
  deriving Inhabited

inductive Input where
  | none
  | reply (idx : Nat) (vals : List Value) (store : Store)
  | resume (v : Value) (store : Store)
  | stop (r : Value) (store : Store)
  deriving Inhabited

/-! ## One step -/

section
variable (p : Program)

def Program.entry (eid : Nat) : Entry := p.entries[eid]?.getD default

def Frame.blk (fr : Frame) : Block := ((p.entry fr.entry).blocks[fr.block]?).getD default

def State.stuck (st : State) (why : Stuck) : State := { st with status := .stuck why }

/-- Somebody holds what `v` has to release: the frame, or who lends it the value.
What it read of slots counts where `slots` says so. -/
def Frame.reaches (fr : Frame) (slots : Bool) (v : Value) : Bool :=
  v.tokens.all fun t => fr.held.contains t || fr.lent.contains t || (slots && fr.loans.contains t)

/-- The operands `as`, whose values are `vs`, may be read at positions `pos` by
somebody who gets them lent. The program's image keeps the literals. -/
def Frame.lends (fr : Frame) (slots : Bool) (as : Array Atom) (vs : List Value) (pos : List Nat) : Bool :=
  pos.all fun j => match as[j]?, vs[j]? with
    | some (.var _), some v => fr.reaches slots v
    | _, _ => true

/-- What the values `vs` of types `ts` bring that somebody else holds for as long
as the frame runs: borrows, the task of a `Ctx`, and what an `Unowned` refers to. -/
def Program.lentTokens (p : Program) (ts : List TyId) (vs : List Value) : List Value :=
  (ts.zip vs).flatMap fun (t, v) => match p.kindOf t, v with
    | .ctx, .ctx .run i => [.handle i]
    | .ref _, v | .unowned _, v => v.tokens
    | _, _ => []

/-- Enters `t` with parallel binding of its parameters. -/
def goto (fr : Frame) (t : Target) : Except Stuck Frame :=
  match (p.entry fr.entry).blocks[t.block.toNat]?, evalAtoms fr.env t.args.toList with
  | none, _ => .error .noBlock
  | _, none => .error .undefined
  | some tb, some vs =>
    .ok { fr with block := t.block.toNat, pc := 0, env := Env.bind fr.env (tb.params.toList.map (·.1)) vs }

/-- Takes one arm: binds its payload names, adds acquired holdings, enters its target. -/
def takeArm (fr : Frame) (arm : Arm) (payload : List Value) (acquired : List Value) : Except Stuck Frame :=
  goto p { fr with env := Env.bind fr.env arm.binds.toList payload, held := fr.held ++ acquired } arm.target

/-- A fresh frame for entry `eid` called with `vs`, holding `taken`. -/
def enter (eid : Nat) (vs : List Value) (taken : List Value) : Frame :=
  let e := p.entry eid
  let first := e.blocks[0]?.getD default
  { entry := eid, block := 0, pc := 0
    env := Env.bind (Array.replicate e.vars.size none) (first.params.toList.map (·.1)) vs
    held := taken
    lent := p.lentTokens ((p.contractOf e.name).getD default).inputs.toList vs }

/-- The value of fact argument `a` in a frame: a read gives the slot's content. -/
def CArg.value (p : Program) (store : Store) (env : Env) : CArg → Option Value
  | .var x => env.get x
  | .lit l => l.value
  | .read s ts ls => (evalAtoms env ls.toList).bind (p.readSlot store s ts)

/-- Fact `f` holds in a frame. A read of an `Empty` slot makes it false. -/
def Fact.test (p : Program) (store : Store) (env : Env) (f : Fact) : Bool :=
  match f.args.toList.mapM (CArg.value p store env) with
  | some vs => predHolds f.pred vs
  | none => false

/-- The values that name the slots fact `f` reads are there. -/
def Fact.reaches (fr : Frame) (f : Fact) : Bool :=
  f.args.toList.all fun
    | .read _ _ ls => ls.toList.all fun
      | .var x => (fr.env.get x).all (fr.reaches true)
      | .lit _ => true
    | _ => true

/-- The variables fact `f` reads. -/
def Fact.vars (f : Fact) : List VarId :=
  f.args.toList.flatMap fun
    | .var x => [x]
    | .read _ _ ls => ls.toList.filterMap fun
      | .var x => some x
      | .lit _ => none
    | _ => []

/-- The value that `make` builds of `vs` (`Program.making`). -/
def Program.made (p : Program) (t : TyId) (tag : Option String) (vs : List Value) : Value :=
  match tag, p.kindOf t with
  | some tag, _ => if p.boxed t then .node (some tag) (.product vs) else .arm tag (.product vs)
  | none, .prod _ => if p.boxed t then .node none (.product vs) else .product vs
  | none, .seg _ => .seg (.product vs)
  | none, _ => .product vs

/-- The number of `v`, of an enum without payloads. -/
def Program.enumNumber (p : Program) (t : TyId) (v : Value) : Option Int64 :=
  match v, p.types[t.toNat]? with
  | .int n, _ => some n
  | .arm tag _, some (.named n _) => p.typeDecls.findSome? fun
    | .enum m _ cases => if m == n then (cases.find? (·.1 == tag)).map (·.2) else none
    | _ => none
  | _, _ => none

/-- What the listed primitive `q` gives on `vs`: what its name means on operands
of these kinds, or else what the host computes. -/
def Program.rowVal (p : Program) (q : PrimDecl) (vs : List Value) : Option Value :=
  let res := p.kindOf q.result
  let host := hostVal res q vs
  if q.name == "enum.int" && res == .int then
    match vs, q.params.toList with
    | [v], [t] => some (((p.enumNumber t v).map Value.int).getD host)
    | _, _ => some host
  else match (Fn.byName q.name).filter fun f => f.args == q.params.toList.map p.kindOf && f.res == res with
    | some f => f.run vs
    | none => some host

def execStmt (st : State) (fr : Frame) (rest : List Frame) (s : Stmt) : State :=
  let next (fr' : Frame) (store : Store) : State :=
    { st with stack := { fr' with pc := fr'.pc + 1 } :: rest, store }
  match s with
  | .pure x ty op args =>
    match evalAtoms fr.env args.toList with
    | none => st.stuck .undefined
    | some vs =>
      let next' (r : Option Value) : State := match r with
        | some v => next { fr with env := Env.bind fr.env [x] [v] } st.store
        | none => st.stuck .badOp
      let unowned (r : Value) : State :=
        next { fr with env := Env.bind fr.env [x] [r], lent := fr.lent ++ r.tokens } st.store
      if let some q := p.rowAt op.ref then
        if !q.pres.all (·.holds p st.store vs) then st.stuck .badOp else
        if !fr.lends true args vs (List.range args.size) then st.stuck .dead else
        next' (p.rowVal q vs)
      else if let some t := op.args[0]? then
        match vs with
        | [v] => next' ((p.fieldAt t op.name).bind fun (k, _) => v.items[k]?)
        | _ => st.stuck .badOp
      else if let some (tag, tys) := p.making ty op.name vs.length then
        if vs.length != tys.length then st.stuck .badOp else
        -- What the parts have to release goes over to the value.
        let v := p.made ty tag vs
        match eraseAll fr.held (vs.flatMap Value.tokens) with
        | some held => next { fr with env := Env.bind fr.env [x] [v], held := held ++ v.tokens } st.store
        | none => st.stuck .unheld
      else if let (.unowned _, "view", [v]) := (p.kindOf ty, op.name, vs) then unowned (p.viewVal ty v)
      else next' <|
        match p.kindOf ty, op.name, vs with
        | .opt _, "Full", [v] => some (.full v)
        | .opt _, "Empty", [] => some .empty
        | .type, "type", [] => (p.described ty).map fun t => .type (showTy p.types t)
        | .type, "type", _ => none
        | .opt _, "Full", _ => none
        | .opt _, "Empty", _ => none
        | _, "view", [v] => some (p.viewVal ty v)
        | _, "view", _ => none
        | _, "borrow", [v] => some v
        | _, "borrow", _ => none
        | _, _, _ => (Prim.all[op.ref.toNat]?).bind fun q => if q.holds vs then q.eval vs else none
  | .load x _ op args =>
    match p.storages[op.ref.toNat]?, evalAtoms fr.env args.toList with
    | none, _ => st.stuck .badOp
    | _, none => st.stuck .undefined
    | some sto, some vs =>
      if !sto.pres.all (·.holds p st.store vs) then st.stuck .badOp else
      if !fr.lends true args vs (List.range args.size) then st.stuck .dead else
      let v := match st.store[(op.ref, vs)]? with
        | some w => Value.full w
        | none => .empty
      next { fr with env := Env.bind fr.env [x] [v], loans := fr.loans ++ v.tokens } st.store
  | .swap x _ op args new =>
    match p.storages[op.ref.toNat]?, evalAtoms fr.env args.toList with
    | none, _ => st.stuck .badOp
    | _, none => st.stuck .undefined
    | some sto, some vs =>
      if !sto.writePres.all (·.holds p st.store vs) then st.stuck .badOp else
      if !fr.lends true args vs (List.range args.size) then st.stuck .dead else
      let key := (op.ref, vs)
      let old := match st.store[key]? with
        | some w => Value.full w
        | none => .empty
      match new with
      | none =>
        let held := if p.owns sto.content then fr.held ++ old.tokens else fr.held
        next { fr with env := Env.bind fr.env [x] [old], held, loans := [] } (st.store.erase key)
      | some a =>
        match evalAtom fr.env a with
        | none => st.stuck .undefined
        | some v =>
          match (if p.owns sto.content then eraseAll fr.held v.tokens else some fr.held) with
          | some h =>
            let h := if p.owns sto.content then h ++ old.tokens else h
            next { fr with env := Env.bind fr.env [x] [old], held := h, loans := [] } (st.store.insert key v)
          | none => st.stuck .unheld
  | .check x _ f =>
    if !(f.vars.all fun y => (fr.env.get y).isSome) then st.stuck .undefined else
    if !f.reaches fr then st.stuck .dead else
    next { fr with env := Env.bind fr.env [x] [.bool (f.test p st.store fr.env)] } st.store

/-- Hands an exit of the top frame to its caller, or finishes the run. Only a
run's own entry hands holdings to the finisher. -/
def deliver (st : State) (rest : List Frame) (k : ExitKind) (vs : List Value) («given» handed : List Value) :
    State :=
  match rest with
  | [] => { st with stack := [], status := .done k vs given handed }
  | cf :: rest' =>
    if !handed.isEmpty then st.stuck .leak else
    match (cf.blk p).edge with
    | .call _ _ _ arms =>
      match findArm arms k.tag with
      | some arm =>
        match takeArm p cf arm vs given with
        | .ok f => { st with stack := f :: rest' }
        | .error e => st.stuck e
      | none => st.stuck .noArm
    | _ => st.stuck .badOp

/-- The objects the variables of a `hand` list hold, in its order. -/
def handOf (fr : Frame) (hand : Array VarId) : Option (List Value) :=
  (evalAtoms fr.env (hand.toList.map Atom.var)).map (·.flatMap Value.tokens)

/-- `end fault(a)` or `end stop(a)`: nothing goes with the value; the frame
holds exactly what `hand` hands over. -/
def finish (st : State) (fr : Frame) (rest : List Frame) (k : ExitKind) (a : Atom) (hand : Array VarId) : State :=
  match evalAtom fr.env a, handOf fr hand with
  | none, _ | _, none => st.stuck .undefined
  | some v, some handed =>
    match eraseAll fr.held handed with
    | some [] => deliver p st rest k [v] [] handed
    | some _ => st.stuck .leak
    | none => st.stuck .unheld

/-- The case tag and payload of a scrutinee. -/
def caseTag : Value → Option (String × List Value)
  | .bool b => some (if b then "true" else "false", [])
  | .empty => some ("Empty", [])
  | .full w => some ("Full", [w])
  | .arm tag w => some (tag, w.items)
  | .node tag w => some (tag.getD "fields", w.items)
  | .pair v w => some ("fields", v :: w.items)
  | .unit => some ("fields", [])
  | .ctx .sync i => some (ExecCtx.sync.tag, [.int (Int64.ofNat i)])
  | .ctx .run t => some (ExecCtx.run.tag, [.handle t])
  | _ => none

/-- The name of the entry that a call by slot `c` with `vs` enters: the class of the
receiver's binding says it. -/
def Program.selects (p : Program) (c : Contract) (vs : List Value) : Option String :=
  match (vs[1]? : Option Value) with
  | some (.bound _ _ n) => p.dispatchTo n c.name
  | _ => none

/-- A call by contract `c` with the values `vs` of `args`, into entry `to`. The slot's
contract says what the call takes and lends; the frame is the entry's own. -/
def execCall (st : State) (fr : Frame) (rest : List Frame) (args : Array Atom) (c : Contract) (vs : List Value)
    (to : Option Nat) : State :=
  if !(p.callPresOf c).all (·.holds p st.store vs) then st.stuck .badOp else
  match to with
  | none => st.stuck .noEntry
  | some eid =>
    let taken := pickTokens vs (p.ownPos c.inputs)
    match eraseAll fr.held taken with
    | none => st.stuck .unheld
    | some held =>
      -- The callee may change a slot, so what is read of one is not lent to it.
      let fr := { fr with held }
      if !fr.lends false args vs ((List.range args.size).filter fun j => p.isBorrow (c.inputs[j]?.getD noRef))
      then st.stuck .dead
      else { st with stack := enter p eid vs taken :: { fr with loans := [] } :: rest }

def resumeType (fr : Frame) : Atom → Option TyId
  | .var q =>
    let e := p.entry fr.entry
    match p.kindOf (varTyAt e (siteOf (defSites e) q)) with
    | .ticket a => some a
    | _ => none
  | _ => none

def caseHeld (fr : Frame) (a : Atom) (v : Value) : Option (List Value) :=
  match a with
  | .var x =>
    if (p.opened ((ctxOf p fr.entry).varTy x)).2 then eraseAll fr.held v.shell else some fr.held
  | _ => some fr.held

def execEdge (st : State) (fr : Frame) (rest : List Frame) (inp : Input) : State :=
  let move (r : Except Stuck Frame) (store : Store) : State :=
    match r with
    | .ok f => { st with stack := f :: rest, store }
    | .error e => st.stuck e
  match (fr.blk p).edge with
  | .jump t => move (goto p fr t) st.store
  | .case a arms =>
    match evalAtom fr.env a with
    | none => st.stuck .undefined
    | some v =>
      match caseTag v with
      | none => st.stuck .badValue
      | some (tag, payload) =>
        match findArm arms tag with
        | none => st.stuck .noArm
        | some arm =>
          match caseHeld p fr a v with
          | none => st.stuck .unheld
          | some held => move (takeArm p { fr with held } arm payload []) st.store
  | .call (.var _) _ _ _ => st.stuck .pending
  | .call (.slot o) args _ _ =>
    match p.contracts[o.ref.toNat]?, evalAtoms fr.env args.toList with
    | none, _ => st.stuck .noEntry
    | _, none => st.stuck .undefined
    | some c, some vs => execCall p st fr rest args c vs ((p.selects c vs).bind p.entryId)
  | .call (.op o) args _ _ =>
    match p.entries[o.ref.toNat]? with
    | none => st.stuck .noEntry
    | some ce =>
      match p.contractOf ce.name, evalAtoms fr.env args.toList with
      | none, _ => st.stuck .noEntry
      | _, none => st.stuck .undefined
      | some c, some vs => execCall p st fr rest args c vs (some o.ref.toNat)
  | .ask o args _ arms =>
    match p.requests[o.ref.toNat]?, evalAtoms fr.env args.toList with
    | none, _ => st.stuck .badOp
    | _, none => st.stuck .undefined
    | some r, some vs =>
      if !r.pres.all (·.holds p st.store vs) then st.stuck .badOp else
      match eraseAll fr.held (pickTokens vs r.take) with
      | none => st.stuck .unheld
      | some held =>
        -- `yields` says that other code may run before the request has read what it
        -- borrows, so that a slot may have changed by then (§8.2.2).
        if !({ fr with held } : Frame).lends (!r.yields) args vs (r.borrows.toList.map (·.toNat)) then st.stuck .dead else
        match inp with
        | .reply idx ans store =>
          match r.replies[idx]? with
          | none => st.stuck .badInput
          | some y =>
            match findArm arms y.tag with
            | none => st.stuck .noArm
            | some arm =>
              let lent := fr.lent ++ p.lentTokens y.payload.toList ans
              move (takeArm p { fr with held, lent, loans := [] } arm ans (pickTokens ans (p.ownPos y.payload))) store
        | .none => st
        | _ => st.stuck .badInput
  | .park a z t1 r t2 t3 =>
    let fr := { fr with loans := [] }
    match inp with
    | .resume v store =>
      if p.callPres.all (·.holds p store []) then
        match resumeType p fr a with
        | some t => move (takeArm p fr { tag := "resume", binds := #[z], target := t1 } [v] (pickTokens [v] (p.ownPos #[t]))) store
        | none => st.stuck .badInput
      else match t3 with
        | some t => move (takeArm p fr { tag := "deep", binds := #[], target := t } [] []) store
        | none => st.stuck .noArm
    | .stop w store => move (takeArm p fr { tag := "stop", binds := #[r], target := t2 } [w] []) store
    | .none => st
    | _ => st.stuck .badInput
  | .endOk vals hand =>
    let c := (p.contractOf (p.entry fr.entry).name).getD default
    match c.exits.find? (·.kind == .ok), evalAtoms fr.env vals.toList, handOf fr hand with
    | none, _, _ => st.stuck .badOp
    | _, none, _ | _, _, none => st.stuck .undefined
    | some _, some vs, some handed =>
      let given := pickTokens vs (p.ownPos c.outputs)
      match eraseAll fr.held (given ++ handed) with
      | some [] => deliver p st rest .ok vs given handed
      | some _ => st.stuck .leak
      | none => st.stuck .unheld
  | .endFault a hand => finish p st fr rest .fault a hand
  | .endStop a hand => finish p st fr rest .stop a hand

/-- One step of the top frame. `inp` is read only at `ask` and `park`; there
`Input.none` means no answer yet and the state stays as it is. -/
def step (st : State) (inp : Input) : State :=
  match st.status, st.stack with
  | .run, fr :: rest =>
    let blk := fr.blk p
    if h : fr.pc < blk.stmts.size then execStmt p st fr rest blk.stmts[fr.pc]
    else execEdge p st fr rest inp
  | .run, [] => st.stuck .badOp
  | _, _ => st

/-- Initial state: entry `eid` called from outside with `vs`, holding the
holdings its contract takes. -/
def start (eid : Nat) (vs : List Value) (store : Store) : State :=
  let c := (p.contractOf (p.entry eid).name).getD default
  { stack := [enter p eid vs (pickTokens vs (p.ownPos c.inputs))], store, status := .run }

/-- The host sees the whole state before each step. -/
abbrev Host := State → Input

/-- Runs at most `fuel` steps. -/
def run (host : Host) : Nat → State → State
  | 0, st => st
  | fuel + 1, st =>
    match st.status with
    | .run => run host fuel (step p st (host st))
    | _ => st

/-! ## What the host may answer -/

/-- What the top frame waits for. -/
inductive Await where
  | nothing
  | reply (r : Request)
  /-- A resume value of type `ty`. -/
  | park (ty : TyId)

def awaits (st : State) : Await :=
  match st.status, st.stack with
  | .run, fr :: _ =>
    let blk := fr.blk p
    if fr.pc < blk.stmts.size then .nothing else
    match blk.edge with
    | .ask o _ _ _ =>
      match p.requests[o.ref.toNat]? with
      | some r => .reply r
      | none => .nothing
    | .park a .. => ((resumeType p fr a).map Await.park).getD .nothing
    | _ => .nothing
  | _, _ => .nothing

def answerOk (st : State) (inp : Input) : Prop :=
  match awaits p st, inp with
  | _, .none => True
  | .nothing, _ => True
  | .reply r, .reply idx vs s =>
    (∃ y, r.replies[idx]? = some y ∧ p.hasTys vs y.payload.toList = true) ∧ p.storeOk s
  | .park ty, .resume v s => p.hasTy v ty = true ∧ p.storeOk s
  | .park _, .stop w s => (∃ n, w = .reason n) ∧ p.storeOk s
  | _, _ => False

/-- The host answers every request within Σ. -/
def Host.ok (host : Host) : Prop := ∀ st, answerOk p st (host st)

end

end CoreK
