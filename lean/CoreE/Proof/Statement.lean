/-
The pilot's equivalence theorem, stated. `Problems/Theorem2.lean` proves it
(`lowering_preserves`) from the solved problems. That the lowering passes
Core-K admission is checked per fixture (`MainE.lean`), not proved.
-/
import CoreE.Trace
import CoreE.Lower

namespace CoreE
open CoreK

/-- What the host is assumed to do: answer a request with one of the replies
Σ declares for it, carrying a payload of that reply's length. Payload types,
resume values, stops and slot contents are unconstrained, and the host may
stay silent forever. -/
def THost.ok (sig : Program) (h : THost) : Prop :=
  ∀ tr r args, tr.getLast? = some (.ask r args) →
    match h tr with
    | .reply idx vals _ =>
      ∃ y, (sig.requests[r.toNat]?).bind (·.replies[idx]?) = some y ∧ vals.length = y.payload.size
    | _ => True

/-- The run's context fits entry `eid`'s contract: each `Ctx` argument is a
context the entry runs in. The lowering omits the stop self-check from an
entry that runs only in sync(i) (§8.2.3 point 5); a `call` passes the
caller's context on, to an entry that accepts every context the caller runs
in. -/
def CtxFits (p : EProgram) (eid : Nat) (vs : List Value) : Prop :=
  ∀ c, p.sigma.contractOf (p.entry eid).name = some c →
    ∀ pv ∈ (p.entry eid).params.zip vs, p.sigma.kindOf pv.1.2 = .ctx → ∃ k n, pv.2 = .ctx k n ∧ k ∈ c.ctxs

/-- Exit (or still running, or stuck) and events after `n` steps of Core-E,
entry `eid` called from outside. -/
def obsE (p : EProgram) (eid : Nat) (h : THost) (vs : List Value) (store : Store) (n : Nat) :
    Status × List Event :=
  let r := runP p h n (startP p eid vs store)
  (r.1.top.status, r.2)

/-- The same after `n` steps of Core-K. -/
def obsK (k : Program) (eid : Nat) (h : THost) (vs : List Value) (store : Store) (n : Nat) :
    Status × List Event :=
  let r := runK k h n (start k eid vs store)
  (r.1.status, r.2)

/-- The theorem: run against the same host, a well-formed Core-E entry and its
lowering, started in a context the entry runs in, pass through the same
observations: every prefix of one run's events, with its exit or stuck state,
is one of the other's. Events are the requests with their arguments (releases
included, so their order counts), waits, and slot reads and writes with the
values read and written. -/
def LoweringPreserves : Prop :=
  ∀ (p : EProgram) (eid : Nat) (he : eid < p.entries.size) (vs : List Value) (store : Store) (h : THost),
    checkE p = .ok () → vs.length = p.entries[eid].params.length → CtxFits p eid vs → THost.ok p.sigma h →
    (∀ n, ∃ m, obsK (lowerE p) eid h vs store m = obsE p eid h vs store n) ∧
    (∀ m, ∃ n, obsK (lowerE p) eid h vs store m = obsE p eid h vs store n)

end CoreE
