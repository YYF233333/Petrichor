/-
Executable semantics of the Core-E subset: a machine with an explicit
continuation, evaluating strictly left to right (spec §8.2.1).

Holdings. A value carries the tag of the holding that came with it, if any.
The frame keeps its holdings in establishment order, each with the scope level
it was established at (the number of enclosing `scope` frames) and its static
type. A holding is established by a reply position Σ marks `give`, by the old
value a `swap` takes out of a slot that owns its content, and by an input
position the contract `take`s. It is handed over by a request's `take`
position, by storing into an owning slot, and by a `give` position of the `ok`
exit. `case` re-records the scrutinee's holding on its payload, or drops it on
an arm without payload; `Full` re-records its operand's holding on the result;
a `join` parameter re-records its argument's. Re-recording gives the holding a
new tag, so the old value no longer carries it.

Loans. What an op lends to a request or an entry, and what names a slot, somebody
has to hold: the frame, who lent it for as long as the frame runs, the slot it was
read from until that may have changed, or the program's image, as in Core-K's
semantics (`CoreK.Frame`).

Cleanup (§8.2.1, §4.3.1). Leaving a scope normally keeps the holdings of its
result values, moving them to the enclosing level, and releases the rest of
the scope's holdings in reverse establishment order. A jump keeps the
holdings of its arguments and releases every holding above the level of the
target `join`. `return` keeps the holdings the `ok` exit gives and releases
everything else, innermost first; an error or a stop releases everything.
Releasing is a host request (Σ names one per class), so each release waits
for the host like any other request. A release that finds `Empty` asks
nothing.

A reassignable local (§4.3.1 point 2) is a chain of names: `reserve(A)`
holds the position of a local without initialiser with a holding on `Empty`,
and `replace(x, e)` puts the new value's holding at the position and level of
`x`'s, then releases `x`'s at once.

A primitive with a precondition (Σ④) whose check fails on its operands
raises the program error its row names, by the request Σ⑤ marks as raising
it, with the site of the `op`. A slot read gives the content; an `Empty`
slot raises the error Σ③ names for the family in the same way. `view T`
gives the same value; where `T` carries a holding, the operand's moves to
the result, as with `Full`.

`direct f` enters entry `f`, and `dispatch k` the entry that implements slot `k`
for the class of the receiver's binding (`Run`): the callee's frame takes the
holdings of its owning inputs from the caller's, runs, and on an `ok` exit its
results, with holdings on their owning positions, return to the caller; an error
or a stop exits the caller in turn, as such replies of a request do. The caller
goes by one contract alone, the entry's own or the slot's (`EProgram.callOf`):
Σ sees to it that each entry that implements a slot keeps to the slot's.

A wake from `await` checks the call key's precondition on the store it
finds, as the resumed code counts a layer again; where it is false, the
`await` raises that error at its site instead of resuming.

A final entry (a task body or an independent `sync(i)`, marked `final` in its
contract) releases nothing when it exits: `return`, an error or a stop hands
what the frame still holds, in establishment order, to the finisher (§5.3.2),
which first collects child tasks and then releases in reverse order. The run
ends there with the handed holdings in its status.

The host answers through `CoreK.Input`, as in the Core-K semantics: a reply to
a request, a resume value or a stop for `await`, or no answer yet, which
leaves the state as it is.
-/
module

public import CoreK.Semantics
public import CoreE.Syntax

public section

namespace CoreE
open CoreK Std

/-- A value with the tag of the holding that came with it. -/
structure EV where
  v : Value
  tag : Option Nat := none
  /-- A literal, which the program's image keeps. -/
  image : Bool := false
  deriving DecidableEq, Repr, Inhabited

structure HoldE where
  level : Nat
  tag : Nat
  val : Value
  /-- Says how to release it, and which parts of the value carry a holding. -/
  ty : TyId
  deriving DecidableEq, Repr, Inhabited

structure WaitSite where
  loc : Loc
  held : Option TyId
  deriving Inhabited

def EProgram.waitSite (p : EProgram) (x : Expr) (loc : Loc) : WaitSite :=
  ⟨loc, do
    let .op (.ask i) .. := x | none
    let row ← p.sigma.requests[i.toNat]?
    let y ← row.replies.find? (·.kind == .normal)
    let #[t] := y.payload | none
    let .ticket a := p.sigma.kindOf t | none
    guard (p.sigma.owns a)
    return a⟩

inductive Frame where
  | values (done : List EV) (rest : List Expr)
  | let_ (xs : List EVar) (body : Expr)
  | seq (b : Expr)
  | scope
  | op (o : Op) (done : List EV) (rest : List Expr)
  | await (site : WaitSite)
  | case (arms : List (String × List EVar × Expr))
  | join (defs : List (Label × List JParam × Expr))
  /-- `replace(x, _)`: the new value goes to the position of `x`'s holding. -/
  | replace (x : EVar)
  | jump (h : Label) (done : List EV) (rest : List Expr)
  | ret (done : List EV) (rest : List Expr)
  | fail
  deriving Inhabited

/-- What follows a cleanup. -/
inductive Next where
  | ret (vs : List EV)
  | jump (h : Label) (vs : List EV)
  | exit (k : ExitKind) (vs : List Value) («given» handed : List Value)
  deriving Inhabited

/-- Where a run goes on once the stop self-check finds no stop planned. -/
inductive PlanNext where
  /-- Values handed to the top frame. -/
  | ret (vs : List EV)
  /-- Waits on the ticket. -/
  | park (t : EV) (site : WaitSite)
  /-- Returns from the entry with these values. -/
  | done (vs : List EV)
  deriving Inhabited

inductive Ctl where
  | eval (e : Expr)
  /-- Values handed to the top frame. -/
  | ret (vs : List EV)
  /-- An operation whose inputs are all evaluated. -/
  | exec (o : Op) (args : List EV)
  | park (t : EV) (site : WaitSite)
  /-- Holdings to release, by tag, in this order. -/
  | clean (todo : List Nat) (next : Next)
  /-- The stop self-check of task `t` (§8.2.3 point 5): reads slot `(s, [t])`
  of `rt.task_plan`, stops with the reason found there, or goes on to `next`. -/
  | plan (s : UInt32) (t : Nat) (next : PlanNext)
  deriving Inhabited

structure State where
  ctl : Ctl
  env : Array (Option EV)
  kont : List Frame
  held : List HoldE
  /-- The next fresh holding tag. -/
  tags : Nat
  store : Store
  status : Status
  /-- The run's context, the value of the entry's first `Ctx` input. -/
  ctx : Option Value := none
  /-- What is lent to the frame for as long as it runs, and what it has as an
  `Unowned` (`CoreK.Frame.lent`). -/
  lent : List Value := []
  /-- What it read of slots since its last `swap`, call, request or wait. -/
  loans : List Value := []
  deriving Inhabited

/-! ## Observable events, shared with Core-K -/

inductive Event where
  | load (s : UInt32) (key : List Value) (got : Value)
  | swap (s : UInt32) (key : List Value) (new : Option Value) (old : Value)
  | ask (r : UInt32) (args : List Value)
  | park (t : Value)
  deriving DecidableEq, Repr, Inhabited

/-- A host that sees only the events so far, the pending request included. -/
abbrev THost := List Event → Input

/-- Runs `fuel` steps, extending the trace with each step's event. The host
answers with the pending event in view; a step that waits for an answer and
gets none adds nothing to the trace. -/
def traced {σ : Type} (step : σ → Input → σ) (ev : σ → Option Event) (waits : σ → Bool)
    (running : σ → Bool) (host : THost) : Nat → σ × List Event → σ × List Event
  | 0, x => x
  | fuel + 1, (st, tr) =>
    if running st then
      let tr' := tr ++ (ev st).toList
      let inp := host tr'
      let tr'' := match waits st, inp with
        | true, .none => tr
        | _, _ => tr'
      traced step ev waits running host fuel (step st inp, tr'')
    else (st, tr)

/-! ## Static helpers shared with the checker -/

/-- The request Σ⑤ marks as releasing a holding of type `t`. For a class it is
the one of the nearest class of `t`'s chain that has one, whatever its type
arguments (a `Task[()]` is released by `task.release(Task)`), and for any other
type the one for that type. -/
def EProgram.releaseOf (p : EProgram) (t : TyId) : Option UInt32 :=
  let s := p.sigma
  let t := relClass s t
  let row : Option Nat := match s.className t with
    | some n =>
      (s.chain n).findSome? fun m =>
        s.requests.findIdx? fun r => r.releases && (r.params[0]?.bind s.className) == some m
    | none => s.requests.findIdx? fun r => r.releases && r.params[0]? == some t
  row.map UInt32.ofNat

/-- The request Σ⑤ marks as raising the program error `k`. -/
def EProgram.failOf (p : EProgram) (k : String) : Option UInt32 :=
  (p.sigma.requests.findIdx? (·.fails == some k)).map UInt32.ofNat

/-- The contract that the call `o` relies on: that of the entry it names, or of its slot. -/
def EProgram.callOf (p : EProgram) : Op → Option Contract
  | .direct f => (p.entries[f.toNat]?).bind fun e => p.sigma.contractOf e.name
  | .via k => (p.sigma.contracts[k.toNat]?).filter (·.slot)
  | _ => none

theorem EProgram.callOf_ask (p : EProgram) (r : UInt32) : p.callOf (.ask r) = none := by rfl

/-- The entry that the call `o` on `vs` enters. -/
def EProgram.entered (p : EProgram) (vs : List Value) : Op → Option Nat
  | .direct f => some f.toNat
  | .via k => ((p.callOf (.via k)).bind (p.sigma.selects · vs)).bind fun n => p.entries.findIdx? (·.name == n)
  | _ => none

/-- `Empty+content` of a storage family, as an id of the type table. -/
def slotTy (p : Program) (s : UInt32) : TyId :=
  match p.storages[s.toNat]? with
  | some st => p.findTy (.opt st.content)
  | none => noRef

/-- What a `load` of a storage family gives: `Empty+` of the content, which is only
lent where its type carries a holding. -/
def loadTy (p : Program) (s : UInt32) : TyId :=
  match p.storages[s.toNat]? with
  | some st => p.findTy (.opt (p.lentTy st.content))
  | none => noRef

def depth : List Frame → Nat
  | [] => 0
  | .scope :: k => depth k + 1
  | _ :: k => depth k

def EEnv.bind (env : Array (Option EV)) : List EVar → List EV → Array (Option EV)
  | x :: xs, v :: vs => EEnv.bind (env.setIfInBounds x.toNat (some v)) xs vs
  | _, _ => env

/-- Removes the holding with tag `t`; `none` if the frame does not have it. -/
def takeTag (held : List HoldE) (t : Nat) : Option (List HoldE) :=
  if held.any (·.tag == t) then some (held.filter (·.tag != t)) else none

/-- Removes the holdings of the values at positions `pos`, in order. -/
def takeAt (held : List HoldE) (vs : List EV) (pos : List UInt32) : Option (List HoldE) :=
  pos.foldlM (init := held) fun h k =>
    match (vs[k.toNat]?).bind (·.tag) with
    | some t => takeTag h t
    | none => none

/-- Releases due when leaving down to level `d`: holdings above `d` whose tag
is not among `keep` go, in reverse order; the kept ones move to level `d`. -/
def leaveTo (held : List HoldE) (d : Nat) (keep : List Nat) : List HoldE × List Nat :=
  let held' := held.map fun h => if d < h.level && keep.contains h.tag then { h with level := d } else h
  (held', ((held'.filter (d < ·.level)).map (·.tag)).reverse)

def tagsOf (vs : List EV) : List Nat := vs.filterMap (·.tag)

/-- Splits the continuation at the `join` frame that defines `h`. -/
def findJoin (h : Label) : List Frame → Option (List (Label × List JParam × Expr) × List Frame)
  | [] => none
  | .join defs :: k => if defs.any (·.1 == h) then some (defs, k) else findJoin h k
  | _ :: k => findJoin h k

/-! ## One step -/

section
variable (p : EProgram) (e : EEntry)

def State.stuck (st : State) (why : Stuck) : State := { st with status := .stuck why }

/-- Somebody holds what `v` has to release. What was read of slots counts where
`slots` says so. -/
def State.reaches (st : State) (slots : Bool) (v : EV) : Bool :=
  v.image || v.v.tokens.all fun t =>
    (st.held.flatMap (·.val.tokens)).contains t || st.lent.contains t || (slots && st.loans.contains t)

/-- The operands `vs` may be read at positions `pos` by somebody who gets them lent. -/
def State.lends (st : State) (slots : Bool) (vs : List EV) (pos : List Nat) : Bool :=
  pos.all fun j => (vs[j]?).all (st.reaches slots)

def contract : Contract := (p.sigma.contractOf e.name).getD default

def evalAtomE (env : Array (Option EV)) : Atom → Option EV
  | .var x => (env[x.toNat]?).join
  | .lit l => l.value.map ({ v := ·, image := true })

/-- Establishes a holding on `v` at the current level. -/
def acquire (st : State) (v : Value) (ty : TyId) : State × EV :=
  ({ st with held := st.held ++ [{ level := depth st.kont, tag := st.tags, val := v, ty }], tags := st.tags + 1 },
   { v, tag := some st.tags })

def resumeValue (st : State) (held : Option TyId) (v : Value) : State × EV :=
  match held with
  | some ty => acquire st v ty
  | none => (st, { v })

/-- Results of a reply: positions in `gives`, those whose type carries a
holding, come with a new one, established in position order. -/
def acquireAll (st : State) (y : Reply) (gives : Array UInt32) (vals : List Value) : State × List EV :=
  let give := gives.toList.map (·.toNat)
  let evs := vals.zipIdx.map fun (v, j) => ({ v, tag := (give.idxOf? j).map (st.tags + ·) } : EV)
  let new := give.zipIdx.map fun (j, i) =>
    ({ level := depth st.kont, tag := st.tags + i, val := vals.getD j default, ty := y.payload.getD j noRef } : HoldE)
  ({ st with held := st.held ++ new, tags := st.tags + give.length }, evs)

/-- Exits by `k` with `vals`, giving `given`; `rest` is what else is held.
An entry entered by `call` releases it, last established first; a final entry
hands it to the finisher in establishment order. -/
def exitWith (st : State) (rest : List HoldE) (k : ExitKind) (vals : List Value) («given» : List Value) : State :=
  if (contract p e).final then
    { st with ctl := .clean [] (.exit k vals given (rest.flatMap (·.val.tokens))), held := [] }
  else { st with ctl := .clean (rest.map (·.tag)).reverse (.exit k vals given []) }

def exitAll (st : State) (k : ExitKind) (v : Value) : State := exitWith p e st st.held k [v] []

def doReturn (st : State) (vs : List EV) : State :=
  match (contract p e).exits.find? (·.kind == .ok) with
  | none => st.stuck .badOp
  | some _ =>
    let give := p.sigma.ownPos (contract p e).outputs
    match takeAt st.held vs give.toList with
    | none => st.stuck .unheld
    | some rest =>
      let vals := vs.map (·.v)
      exitWith p e st rest .ok vals (pickTokens vals give)

/-- The slot the stop self-check reads (§8.2.3 point 5): where Σ has
`rt.task_plan` and the run's context is `run(t)`, the family and `t`. An
entry without a `Ctx` input has no task whose plan it could read. -/
def planOf (st : State) : Option (UInt32 × Nat) :=
  match p.sigma.storageId? "rt.task_plan" #[], st.ctx with
  | some s, some (.ctx .run t) => some (UInt32.ofNat s, t)
  | _, _ => none

def planKey (s : UInt32) (t : Nat) : UInt32 × List Value := (s, [.handle t])

/-- Goes on with `next`, no stop being planned. -/
def goOn (st : State) : PlanNext → State
  | .ret vs => { st with ctl := .ret vs }
  | .park t l => { st with ctl := .park t l }
  | .done vs => doReturn p e st vs

/-- Goes on with `next`, after the stop self-check where the run is `run(t)`:
after a `call`, an `ask` or a wait returns, before a `park` and before a normal
return (§8.2.3 point 5). -/
def checked (st : State) (next : PlanNext) : State :=
  match planOf p st with
  | some (s, t) => { st with ctl := .plan s t next }
  | none => goOn p e st next

def doJump (st : State) (h : Label) (vs : List EV) : State :=
  match findJoin h st.kont with
  | none => st.stuck .noBlock
  | some (defs, k) =>
    let (held, todo) := leaveTo st.held (depth k) (tagsOf vs)
    { st with ctl := .clean todo (.jump h vs), kont := .join defs :: k, held }

/-- Moves the holding with tag `t` onto `w` under tag `t'`, of type `ty` of its
old type: `case` moves a scrutinee's onto its payload, `Full` an operand's
onto the result. -/
def rerecord (held : List HoldE) (t t' : Nat) (w : Value) (ty : TyId → TyId) : List HoldE :=
  held.map fun h => if h.tag == t then { h with tag := t', val := w, ty := ty h.ty } else h

/-- The tag of `v`'s holding, if the frame has it. -/
def heldTag (held : List HoldE) (v : EV) : Option Nat := v.tag.filter fun t => held.any (·.tag == t)

/-- The parts `vs` of the value of holding `h`, of types `tys`: those whose type
carries a holding get one, with the tags from `n` on, at `h`'s level. -/
def partsOf (p : EProgram) (h : HoldE) : Nat → List Value → List TyId → List EV × List HoldE
  | n, v :: vs, t :: ts =>
    if p.sigma.owns t then
      let (es, hs) := partsOf p h (n + 1) vs ts
      ({ v, tag := some n } :: es, { h with tag := n, val := v, ty := t } :: hs)
    else
      let (es, hs) := partsOf p h n vs ts
      ({ v } :: es, hs)
  | _, vs, _ => (vs.map ({ v := · }), [])

/-- Holding `h` goes over to the parts `vs` of its value, at its place and in
their order. -/
def splitHolding (p : EProgram) (st : State) (h : HoldE) (vs : List Value) (tys : List TyId) : State × List EV :=
  let (evs, hs) := partsOf p h st.tags vs tys
  ({ st with held := st.held.flatMap fun h' => if h'.tag == h.tag then hs else [h'], tags := st.tags + hs.length }, evs)

/-- `make` of `v`, of type `ty`, from `args`: its holding takes the place of the
last one of theirs, which all go. Where `ty` carries a holding and none of them
does, it comes with one on nothing. -/
def makeE (p : EProgram) (st : State) (ty : TyId) (v : Value) (args : List EV) : State :=
  let ts := args.filterMap (heldTag st.held)
  match ts.getLast? with
  | some t =>
    { st with ctl := .ret [{ v, tag := some st.tags }], tags := st.tags + 1
              held := rerecord (st.held.filter fun h => h.tag == t || !ts.contains h.tag) t st.tags v fun _ => ty }
  | none =>
    if p.sigma.owns ty then
      let (st, ev) := acquire st v ty
      { st with ctl := .ret [ev] }
    else { st with ctl := .ret [{ v }] }

/-- `join` parameters take their arguments `vs`: the parameter at position `i`
takes over the holding its argument carries under the new tag `st.tags + i`,
as `case` and `Full` re-record, so a value the argument was read from no
longer carries it. -/
def takeOver (st : State) (vs : List EV) : State × List EV :=
  ({ st with held := st.held.map (fun h => match vs.findIdx? (·.tag == some h.tag) with
                 | some i => { h with tag := st.tags + i }
                 | none => h),
             tags := st.tags + vs.length },
   vs.zipIdx.map fun (v, i) => if (heldTag st.held v).isSome then { v with tag := some (st.tags + i) } else v)

/-- Values handed to the top frame. -/
def retTo (st : State) (vs : List EV) : State :=
  let one (f : EV → State) : State :=
    match vs with
    | [v] => f v
    | _ => st.stuck .badOp
  match st.kont with
  | [] => checked p e st (.done vs)
  | .values done rest :: k => one fun v =>
    match rest with
    | x :: xs => { st with ctl := .eval x, kont := .values (done ++ [v]) xs :: k }
    | [] => { st with ctl := .ret (done ++ [v]), kont := k }
  | .let_ xs body :: k =>
    if xs.length == vs.length then { st with ctl := .eval body, env := EEnv.bind st.env xs vs, kont := k }
    else st.stuck .badOp
  | .seq b :: k => { st with ctl := .eval b, kont := k }
  | .scope :: k =>
    let (held, todo) := leaveTo st.held (depth k) (tagsOf vs)
    { st with ctl := .clean todo (.ret vs), kont := k, held }
  | .op o done rest :: k => one fun v =>
    match rest with
    | x :: xs => { st with ctl := .eval x, kont := .op o (done ++ [v]) xs :: k }
    | [] => { st with ctl := .exec o (done ++ [v]), kont := k }
  | .await l :: k => one fun v => checked p e { st with kont := k } (.park v l)
  | .case arms :: k => one fun v =>
    match caseTag v.v with
    | none => st.stuck .badValue
    | some (tag, payload) =>
      match arms.find? (·.1 == tag) with
      | none => st.stuck .noArm
      | some (_, xs, body) =>
        if xs.length != payload.length then st.stuck .badOp else
        -- The scrutinee's holding goes over to the payload. A value that is only
        -- lent has none here, and lends its parts.
        let lend := (st, payload.map fun v => ({ v } : EV))
        let (st, evs) : State × List EV :=
          match (heldTag st.held v).bind fun t => st.held.find? (·.tag == t) with
          | some h =>
            let (t, whole) := p.sigma.opened h.ty
            if whole then splitHolding p st h payload ((((p.sigma.armsOf t).getD []).lookup tag).getD []) else lend
          | none => lend
        { st with ctl := .eval body, env := EEnv.bind st.env xs evs, kont := k }
  | .join _ :: k => { st with kont := k }
  | .jump h done rest :: k => one fun v =>
    match rest with
    | x :: xs => { st with ctl := .eval x, kont := .jump h (done ++ [v]) xs :: k }
    | [] => doJump st h (done ++ [v])
  | .ret done rest :: k => one fun v =>
    match rest with
    | x :: xs => { st with ctl := .eval x, kont := .ret (done ++ [v]) xs :: k }
    | [] => checked p e { st with kont := k } (.done (done ++ [v]))
  | .fail :: k => one fun v => exitAll p e { st with kont := k } .fault v.v
  | .replace x :: k => one fun v =>
    match v.tag, (st.env[x.toNat]?).join.bind (·.tag) with
    | some tn, some to =>
      match st.held.find? (·.tag == to), st.held.find? (·.tag == tn) with
      | some ho, some hn =>
        let held := (st.held.filter (·.tag != tn)).map fun h => if h.tag == to then { hn with level := ho.level } else h
        { st with ctl := .clean [to] (.ret [v]), kont := k, held := held ++ [ho] }
      | _, _ => st.stuck .unheld
    | _, _ => st.stuck .badOp

def evalE (st : State) : Expr → State
  | .atom a =>
    match evalAtomE st.env a with
    | some v => { st with ctl := .ret [v] }
    | none => st.stuck .undefined
  | .values [] => { st with ctl := .ret [] }
  | .values (x :: xs) => { st with ctl := .eval x, kont := .values [] xs :: st.kont }
  | .let_ xs x body => { st with ctl := .eval x, kont := .let_ xs body :: st.kont }
  | .seq a b => { st with ctl := .eval a, kont := .seq b :: st.kont }
  | .scope _ x => { st with ctl := .eval x, kont := .scope :: st.kont }
  | .op o [] _ => { st with ctl := .exec o [] }
  | .op o (x :: xs) _ => { st with ctl := .eval x, kont := .op o [] xs :: st.kont }
  | .await x l => { st with ctl := .eval x, kont := .await (p.waitSite x l) :: st.kont }
  | .case x arms => { st with ctl := .eval x, kont := .case arms :: st.kont }
  | .join defs x => { st with ctl := .eval x, kont := .join defs :: st.kont }
  | .jump h [] => doJump st h []
  | .jump h (x :: xs) => { st with ctl := .eval x, kont := .jump h [] xs :: st.kont }
  | .ret [] => checked p e st (.done [])
  | .ret (x :: xs) => { st with ctl := .eval x, kont := .ret [] xs :: st.kont }
  | .fail _ x => { st with ctl := .eval x, kont := .fail :: st.kont }
  | .replace x y => { st with ctl := .eval y, kont := .replace x :: st.kont }

def slotKey (s : UInt32) (args : List EV) : UInt32 × List Value := (s, args.map (·.v))

def oldAt (store : Store) (key : UInt32 × List Value) : Value :=
  match store[key]? with
  | some w => .full w
  | none => .empty

def execE (st : State) (inp : Input) : Op → List EV → State
  | .prim q, args =>
    if q.holds (args.map (·.v)) then
      match q.eval (args.map (·.v)) with
      | some r => { st with ctl := .ret [{ v := r }] }
      | none => st.stuck .badOp
    else
      -- Outside its precondition the op is the program error its row names, at its site.
      match (q.pre.map (·.fault)).bind p.failOf with
      | some r => { st with ctl := .exec (.ask r) [{ v := .site }] }
      | none => st.stuck .badOp
  | .full ty, [a] =>
    match heldTag st.held a with
    | some t =>
      { st with ctl := .ret [{ v := .full a.v, tag := some st.tags }],
                held := rerecord st.held t st.tags (.full a.v) fun _ => ty, tags := st.tags + 1 }
    | none => { st with ctl := .ret [{ v := .full a.v }] }
  | .empty ty, [] =>
    -- Where the type carries a holding, `Empty` comes with one that holds no object.
    if p.sigma.owns ty then
      let (st, ev) := acquire st .empty ty
      { st with ctl := .ret [ev] }
    else { st with ctl := .ret [{ v := .empty }] }
  | .full _, _ | .empty _, _ => st.stuck .badOp
  | .view ty, [a] =>
    -- Where the class carries a holding, the operand's moves to the result,
    -- which has one on nothing if the operand had none. An `Unowned` has none,
    -- and the operand keeps its own.
    let v := p.sigma.viewVal ty a.v
    if p.sigma.owns ty then
      match heldTag st.held a with
      | some t =>
        { st with ctl := .ret [{ v, tag := some st.tags }],
                  held := rerecord st.held t st.tags v fun _ => ty, tags := st.tags + 1 }
      | none =>
        let (st, ev) := acquire st v ty
        { st with ctl := .ret [ev] }
    else { st with ctl := .ret [{ v }]
                   lent := match p.sigma.kindOf ty with
                     | .unowned _ => st.lent ++ v.tokens
                     | _ => st.lent }
  | .view _, _ => st.stuck .badOp
  | .rep t, [] => { st with ctl := .ret [{ v := .type (showTy p.sigma.types t) }] }
  | .rep _, _ => st.stuck .badOp
  | .row q, args =>
    if !st.lends true args (List.range args.length) then st.stuck .dead else
    match (p.sigma.prims[q.toNat]?).bind fun r => p.sigma.rowVal r (args.map (·.v)) with
    | some v => { st with ctl := .ret [{ v }] }
    | none => st.stuck .badOp
  | .make ty tag, args =>
    match p.sigma.making ty (makeName tag) args.length with
    | some (tag, tys) =>
      if args.length != tys.length then st.stuck .badOp
      else makeE p st ty (p.sigma.made ty tag (args.map EV.v)) args
    | none => st.stuck .badOp
  | .field ty x, [a] =>
    match (p.sigma.fieldAt ty (fieldOp x)).bind fun (k, _) => a.v.items[k]? with
    | some v => { st with ctl := .ret [{ v }] }
    | none => st.stuck .badOp
  | .field .., _ => st.stuck .badOp
  | .borrow, [a] => { st with ctl := .ret [{ v := a.v }] }
  | .borrow, _ => st.stuck .badOp
  -- A frame alone cannot enter another entry; `stepP` does.
  | .direct _, _ | .via _, _ => st.stuck .badOp
  | .load s, args =>
    if !st.lends true args (List.range args.length) then st.stuck .dead else
    match st.store[slotKey s args]? with
    | some w => { st with ctl := .ret [{ v := w }], loans := st.loans ++ w.tokens }
    | none =>
      -- An `Empty` slot is the error Σ③ names for the family, at the op's site,
      -- or a zero where it names none.
      match p.sigma.storages[s.toNat]? with
      | none => st.stuck .badOp
      | some sto => match sto.empty with
        | some k => match p.failOf k with
          | some r => { st with ctl := .exec (.ask r) [{ v := .site }] }
          | none => st.stuck .badOp
        | none => match (p.sigma.kindOf sto.content).zero.bind Lit.value with
          | some v => { st with ctl := .ret [{ v }] }
          | none => st.stuck .badOp
  | .swapIn s, args =>
    match p.sigma.storages[s.toNat]?, args.getLast? with
    | some sto, some new =>
      if !st.lends true args.dropLast (List.range args.dropLast.length) then st.stuck .dead else
      let st := { st with loans := [] }
      let key := slotKey s args.dropLast
      let old := oldAt st.store key
      let store := st.store.insert key new.v
      if p.sigma.owns sto.content then
        match new.tag.bind (takeTag st.held) with
        | none => st.stuck .unheld
        | some held =>
          let (st, ev) := acquire { st with held, store } old (slotTy p.sigma s)
          { st with ctl := .ret [ev] }
      else { st with ctl := .ret [{ v := old }], store }
    | _, _ => st.stuck .badOp
  | .swapOut s, args =>
    match p.sigma.storages[s.toNat]? with
    | none => st.stuck .badOp
    | some sto =>
      if !st.lends true args (List.range args.length) then st.stuck .dead else
      let st := { st with loans := [] }
      let key := slotKey s args
      let old := oldAt st.store key
      let store := st.store.erase key
      if p.sigma.owns sto.content then
        let (st, ev) := acquire { st with store } old (slotTy p.sigma s)
        { st with ctl := .ret [ev] }
      else { st with ctl := .ret [{ v := old }], store }
  | .ask r, args =>
    match p.sigma.requests[r.toNat]? with
    | none => st.stuck .badOp
    | some rq =>
      match takeAt st.held args rq.take.toList with
      | none => st.stuck .unheld
      | some held =>
        if !({ st with held } : State).lends (!rq.yields) args (rq.borrows.toList.map (·.toNat)) then st.stuck .dead else
        match inp with
        | .none => st
        | .reply idx vals store =>
          match rq.replies[idx]? with
          | none => st.stuck .badInput
          | some y =>
            let st := { st with held, store, loans := [], lent := st.lent ++ p.sigma.lentTokens y.payload.toList vals }
            match y.kind, vals with
            | .normal, _ =>
              let (st, evs) := acquireAll st y (p.sigma.ownPos y.payload) vals
              checked p e st (.ret evs)
            | .fault, [f] => exitAll p e st .fault f
            | .stop, [w] => exitAll p e st .stop w
            | _, _ => st.stuck .badInput
        | _ => st.stuck .badInput
  | _, _ => st.stuck .pending

/-- The argument of release request `r` for a holding of type `ty` on object
`w`: `w` as the request's class, through a `view` where the holding's class
derives from that class (§8.2.1). -/
def releaseArg (r : UInt32) (ty : TyId) (w : Value) : Value :=
  let pt := ((p.sigma.requests[r.toNat]?).bind (·.params[0]?)).getD noRef
  if relClass p.sigma ty == pt then w else p.sigma.viewVal pt w

/-- The host request that releases the holding with tag `t`, with its
argument; `none` when nothing is to be asked. Releasing an `Empty+C` looks at
its tag first, as `case` does. -/
def releaseReq (st : State) (t : Nat) : Except Stuck (Option (UInt32 × Value)) :=
  match st.held.find? (·.tag == t) with
  | none => .error .unheld
  | some h =>
    match p.releaseOf h.ty, p.sigma.kindOf h.ty with
    | none, _ => .error .badOp
    | some r, .opt _ =>
      match caseTag h.val with
      | some ("Empty", _) => .ok none
      | some ("Full", [w]) => .ok (some (r, releaseArg p r h.ty w))
      | some _ => .error .noArm
      | none => .error .badValue
    | some r, _ => .ok (some (r, releaseArg p r h.ty h.val))

def cleanE (st : State) (inp : Input) : List Nat → Next → State
  | [], .ret vs => { st with ctl := .ret vs }
  | [], .jump h vs =>
    match st.kont with
    | .join defs :: _ =>
      match defs.find? (·.1 == h) with
      | some (_, ps, body) =>
        if ps.length == vs.length then
          let (st, ws) := takeOver st vs
          { st with ctl := .eval body, env := EEnv.bind st.env (ps.map (·.1)) ws }
        else st.stuck .badOp
      | none => st.stuck .noBlock
    | _ => st.stuck .noBlock
  | [], .exit k vs given handed => { st with kont := [], status := .done k vs given handed }
  | t :: todo, next =>
    let rest := { st with held := st.held.filter (·.tag != t), ctl := .clean todo next }
    match releaseReq p st t with
    | .error why => st.stuck why
    | .ok none => rest
    | .ok (some (r, _)) =>
      match inp with
      | .none => st
      | .reply idx _ store =>
        match (p.sigma.requests[r.toNat]?).bind (·.replies[idx]?) with
        | some _ => { rest with store, loans := [] }
        | none => st.stuck .badInput
      | _ => st.stuck .badInput

/-- The first precondition of op `o` that is false of `args` now (Σ③, Σ⑤, a
slot's, `call direct`). -/
def failedPre (st : State) (o : Op) (args : List EV) : Option Pre :=
  let pres := match o with
    | .load s => ((p.sigma.storages[s.toNat]?).map Storage.pres).getD []
    | .swapIn s | .swapOut s => ((p.sigma.storages[s.toNat]?).map Storage.writePres).getD []
    | .row q => ((p.sigma.prims[q.toNat]?).map PrimDecl.pres).getD []
    | .ask r => ((p.sigma.requests[r.toNat]?).map Request.pres).getD []
    | .direct _ | .via _ => ((p.callOf o).map p.sigma.callPresOf).getD []
    | _ => []
  pres.find? fun pr => !pr.holds p.sigma st.store (args.map EV.v)

/-- Where a precondition is false, the op is the program error its row names,
at its site. -/
def raise (st : State) (pr : Pre) : State :=
  match p.failOf pr.fault with
  | some r => { st with ctl := .exec (.ask r) [{ v := .site }] }
  | none => st.stuck .badOp

def stepE (st : State) (inp : Input) : State :=
  match st.status with
  | .run =>
    match st.ctl with
    | .eval x => evalE p e st x
    | .ret vs => retTo p e st vs
    | .exec o args =>
      match failedPre p st o args with
      | some pr => raise p st pr
      | none => execE p e st inp o args
    | .park _ l =>
      match inp with
      | .none => st
      | .resume v store =>
        -- A resume counts a layer again: a wake too deep raises the call
        -- key's error instead (§8.2.1, `await`).
        match p.sigma.callPres.find? (!·.holds p.sigma store []) with
        | some pr => raise p { st with store, loans := [] } pr
        | none =>
          let (s, value) := resumeValue { st with store, loans := [] } l.held v
          checked p e s (.ret [value])
      | .stop w store => exitAll p e { st with store, loans := [] } .stop w
      | _ => st.stuck .badInput
    | .clean todo next => cleanE p st inp todo next
    | .plan s t next =>
      match st.store[planKey s t]? with
      | some r => exitAll p e { st with loans := st.loans ++ r.tokens } .stop r
      | none => goOn p e st next
  | _ => st

/-- The event of the next step, known before the host answers. -/
def eventE (st : State) : Option Event :=
  match st.status, st.ctl with
  | .run, .exec o args =>
    -- Where a precondition is false, the step raises its error instead.
    if (failedPre p st o args).isSome then none else
    match o with
    | .load s => some (.load s (args.map (·.v)) (oldAt st.store (slotKey s args)))
    | .swapIn s =>
      some (.swap s (args.dropLast.map (·.v)) ((args.getLast?).map (·.v)) (oldAt st.store (slotKey s args.dropLast)))
    | .swapOut s => some (.swap s (args.map (·.v)) none (oldAt st.store (slotKey s args)))
    | .ask r => some (.ask r (args.map (·.v)))
    | _ => none
  | .run, .park t _ => some (.park t.v)
  | .run, .clean (t :: _) _ =>
    match releaseReq p st t with
    | .ok (some (r, v)) => some (.ask r [v])
    | _ => none
  | .run, .plan s t _ => some (.load s [.handle t] (oldAt st.store (planKey s t)))
  | _, _ => none

/-- Whether the next step needs the host's answer. -/
def waitsE (st : State) : Bool :=
  match st.status, st.ctl with
  | .run, .exec (.ask r) args => (failedPre p st (.ask r) args).isNone
  | .run, .park .. => true
  | .run, .clean (t :: _) _ =>
    match releaseReq p st t with
    | .ok (some _) => true
    | _ => false
  | _, _ => false

/-- Entry `e` called with `vs`: the inputs whose type carries a holding come
with one, established in parameter order (§4.3.1). -/
def startE (vs : List Value) (store : Store) : State :=
  let take := (List.range e.params.length).filter fun j => p.sigma.owns ((e.params[j]?.map (·.2)).getD noRef)
  let tagOf (j : Nat) : Option Nat := take.idxOf? j
  let env := EEnv.bind (Array.replicate e.vars.size none) (e.params.map (·.1))
    ((List.range e.params.length).zipWith (fun j v => { v, tag := tagOf j }) vs)
  let held := (take.zipIdx).map fun (j, t) =>
    { level := 0, tag := t, val := vs[j]?.getD default, ty := ((e.params[j]?).map (·.2)).getD noRef }
  let ctx := ((e.params.zip vs).find? fun ((_, t), _) => p.sigma.kindOf t == .ctx).map (·.2)
  { ctl := .eval e.body, env, kont := [], held, tags := take.length, store, status := .run, ctx
    lent := p.sigma.lentTokens (e.params.map (·.2)) vs }

def runE (host : THost) (fuel : Nat) (st : State) : State × List Event :=
  traced (stepE p e) (eventE p) (waitsE p) (fun s => s.status matches .run) host fuel (st, [])

end

/-! ## Calls -/

/-- The call that a running frame is at, and its operands. -/
def State.call? (st : State) : Option (Op × List EV) :=
  match st.status, st.ctl with
  | .run, .exec o args => if o.calls then some (o, args) else none
  | _, _ => none

/-- A caller suspended at a call: its entry and its state. -/
structure Caller where
  entry : Nat
  st : State
  deriving Inhabited

/-- A run: the top frame, a state of entry `entry`, and the suspended
callers, innermost first. -/
structure Run where
  entry : Nat
  top : State
  calls : List Caller := []
  deriving Inhabited

section
variable (p : EProgram)

def EProgram.entry (i : Nat) : EEntry := p.entries[i]?.getD default

/-- The call `o` on `args` from the top frame: the entry that it enters starts
with the arguments, taking the holdings of the owning inputs from the caller. -/
def callE (r : Run) (o : Op) (args : List EV) : Run :=
  match p.callOf o, p.entered (args.map (·.v)) o with
  | some c, some f =>
    match takeAt r.top.held args (p.sigma.ownPos c.inputs).toList with
    | none => { r with top := r.top.stuck .unheld }
    | some held =>
      if !({ r.top with held } : State).lends false args
          ((List.range args.length).filter fun j => p.sigma.isBorrow (c.inputs[j]?.getD noRef))
      then { r with top := r.top.stuck .dead } else
      { entry := f, top := startE p (p.entry f) (args.map (·.v)) r.top.store,
        calls := ⟨r.entry, { r.top with held, loans := [] }⟩ :: r.calls }
  | _, _ => { r with top := r.top.stuck .noEntry }

/-- The contract that the caller goes by in the call it is suspended at. -/
def Caller.contract (cl : Caller) : Contract := ((cl.st.call?).bind (p.callOf ·.1)).getD default

/-- The callee has exited by `k`: its caller resumes with the store as the
callee left it. Results return with holdings on the owning positions of the
contract's outputs; an error or a stop exits the caller. A callee hands nothing
to the finisher. The `call` has an arm for each exit of the contract, but none
for stop where the caller runs only in sync(i) (§8.2.3 point 5): an exit
without an arm, which only a context or an exit against the contracts brings,
is stuck there. -/
def returnE (cl : Caller) (rest : List Caller) (done : State) (k : ExitKind)
    (vals : List Value) (handed : List Value) : Run :=
  let e := p.entry cl.entry
  let st := { cl.st with store := done.store }
  let armed := (cl.contract p).exits.any (·.kind == k) && (k != .stop || (contract p e).ctxs.contains .run)
  let top : State :=
    if !handed.isEmpty then st.stuck .leak else
    if !armed then st.stuck .noArm else
    match k, vals with
    | .ok, _ =>
      let outs := (cl.contract p).outputs
      let (st, evs) := acquireAll st { tag := "ok", payload := outs } (p.sigma.ownPos outs) vals
      checked p e st (.ret evs)
    | .fault, [f] => exitAll p e st .fault f
    | .stop, [w] => exitAll p e st .stop w
    | _, _ => st.stuck .badOp
  { entry := cl.entry, top, calls := rest }

/-- One step of a run. Entering a callee and returning from it are steps of
their own, as Core-K's `call` and `end` are. -/
def stepP (r : Run) (inp : Input) : Run :=
  match r.top.call? with
  | some (o, args) =>
    match failedPre p r.top o args with
    | some pr => { r with top := raise p r.top pr }
    | none => callE p r o args
  | none =>
    let top := stepE p (p.entry r.entry) r.top inp
    match top.status, r.calls with
    | .done k vals _ handed, cl :: rest => returnE p cl rest top k vals handed
    | _, _ => { r with top }

/-- Entry `eid` called from outside with `vs`. -/
def startP (eid : Nat) (vs : List Value) (store : Store) : Run :=
  { entry := eid, top := startE p (p.entry eid) vs store }

def runP (host : THost) (fuel : Nat) (r : Run) : Run × List Event :=
  traced (stepP p) (fun r => eventE p r.top) (fun r => waitsE p r.top) (fun r => r.top.status matches .run)
    host fuel (r, [])

end

end CoreE
