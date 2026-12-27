/-
Theorem 2, stated: a Core-E program and its lowering show the same events.
`Preserves.lean` proves it (`lowering_preserves`), and `Example.lean` proves
that its assumptions hold together (`assumptions_met`, `assumptions_met_slot`).

It assumes what theorem 1 (`CoreK/Statement.lean`) assumes, and says nothing of
a run that breaks one of them. Who sees to each:

- `checkE p`: whoever makes a Core-E program runs it before anything else.
- `check (lowerE p)`: the compiler checks the lowering of every program before
  it runs (§8.2.3). Theorem 2 gives no reason why it passes. When a theorem
  says that `checkE` implies it, this assumption goes. That theorem speaks of
  the lowering alone, and its proof must not use theorem 2, or the two would
  rest on each other.
- `Ready`: the call starts within the entry's contract. The contract says which
  types the arguments have and which contexts the entry runs in (§8.2.2), and
  whoever calls keeps to it: compiled code by its own check, the adapter for a
  call of the engine by the checks at the boundary (§6.1.2). The values in the
  slots fit their types because only checked code and the adapter write them.
- `HostFits`: each answer of the host has the types that Σ gives it. The adapter
  sees to that: it checks every value that comes from the engine (§6.1.2).

A reference with a binding fits its type only where the binding's class is one of
the program that leaves no slot open (`Program.isOf`), so both of the last two ask
that of each such reference. The loader sees to it: it gives a binding to objects of
such a class alone. Then a `dispatch` always finds its entry.
-/
module

public import CoreE.Trace
public import CoreE.Lower
public import CoreK.Statement

public section

namespace CoreE
open CoreK

/-- The host keeps to Σ in the run of `eid(vs)`: whenever the run waits, a
reply is one that Σ declares for the request, with a payload and slots of the
declared types, and a waiting task goes on with a value of its ticket's type or
stops with a reason (`answerOk`). The host may also stay silent, for ever too.

This speaks of the states of this run, not of any trace: what a trace shows of a
wait is its ticket, and only the program says which type that ticket has. -/
@[expose] def HostFits (k : Program) (h : THost) (eid : Nat) (vs : List Value) (store : Store) : Prop :=
  ∀ n, let r := runK k h n (start k eid vs store)
    answerOk k r.1 (h (r.2 ++ (eventK k r.1).toList))

/-- What theorem 2 assumes of a program, a call of its entry `eid` and a host. -/
structure Assumed (p : EProgram) (eid : Nat) (vs : List Value) (store : Store) (h : THost) : Prop where
  source : checkE p = .ok ()
  lowered : check (lowerE p) = .ok ()
  ready : Ready (lowerE p) eid vs store
  host : HostFits (lowerE p) h eid vs store

/-- Exit (or still running, or stuck) and events after `n` steps of Core-E,
entry `eid` called from outside. -/
@[expose] def obsE (p : EProgram) (eid : Nat) (h : THost) (vs : List Value) (store : Store) (n : Nat) :
    Status × List Event :=
  let r := runP p h n (startP p eid vs store)
  (r.1.top.status, r.2)

/-- The same after `n` steps of Core-K. -/
@[expose] def obsK (k : Program) (eid : Nat) (h : THost) (vs : List Value) (store : Store) (n : Nat) :
    Status × List Event :=
  let r := runK k h n (start k eid vs store)
  (r.1.status, r.2)

/-- The theorem: under these assumptions a Core-E program and its lowering, run
against the same host, pass through the same observations: every prefix of one
run's events, with its exit or stuck state, is one of the other's. Events are
the requests with their arguments (releases included, so their order counts),
waits, and slot reads and writes with the values read and written. -/
@[expose] def LoweringPreserves : Prop :=
  ∀ (p : EProgram) (eid : Nat) (vs : List Value) (store : Store) (h : THost), Assumed p eid vs store h →
    (∀ n, ∃ m, obsK (lowerE p) eid h vs store m = obsE p eid h vs store n) ∧
    (∀ m, ∃ n, obsK (lowerE p) eid h vs store m = obsE p eid h vs store n)

/-- What both theorems give together: neither run ever gets stuck. -/
@[expose] def NeverStuck : Prop :=
  ∀ (p : EProgram) (eid : Nat) (vs : List Value) (store : Store) (h : THost), Assumed p eid vs store h →
    ∀ n why, (obsE p eid h vs store n).1 ≠ .stuck why ∧ (obsK (lowerE p) eid h vs store n).1 ≠ .stuck why

end CoreE
