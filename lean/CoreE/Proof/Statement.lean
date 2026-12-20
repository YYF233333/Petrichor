/-
The pilot's two theorems, stated. Neither is proved yet; `Cleanup.lean` and
`Order.lean` hold the parts that are.
-/
import CoreE.Trace
import CoreE.Lower

namespace CoreE
open CoreK

/-- Theorem 1: a well-formed Core-E program lowers to a Core-K program that
passes the first pilot's admission check. -/
def LoweringAdmitted : Prop :=
  ∀ p : EProgram, checkE p = .ok () → check (lowerE p) = .ok ()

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

/-- Exit (or still running, or stuck) and events after `n` steps of Core-E. -/
def obsE (p : EProgram) (e : EEntry) (h : THost) (vs : List Value) (store : Store) (n : Nat) :
    Status × List Event :=
  let r := runE p e h n (startE p e vs store)
  (r.1.status, r.2)

/-- The same after `n` steps of Core-K. -/
def obsK (k : Program) (eid : Nat) (h : THost) (vs : List Value) (store : Store) (n : Nat) :
    Status × List Event :=
  let r := runK k h n (start k eid vs store)
  (r.1.status, r.2)

/-- Theorem 2: run against the same host, a well-formed Core-E entry and its
lowering pass through the same observations: every prefix of one run's
events, with its exit or stuck state, is one of the other's. Events are the
requests with their arguments (releases included, so their order counts),
waits, and slot reads and writes with the values read and written. -/
def LoweringPreserves : Prop :=
  ∀ (p : EProgram) (eid : Nat) (he : eid < p.entries.size) (vs : List Value) (store : Store) (h : THost),
    checkE p = .ok () → vs.length = p.entries[eid].params.length → THost.ok p.sigma h →
    (∀ n, ∃ m, obsK (lowerE p) eid h vs store m = obsE p p.entries[eid] h vs store n) ∧
    (∀ m, ∃ n, obsK (lowerE p) eid h vs store m = obsE p p.entries[eid] h vs store n)

end CoreE
