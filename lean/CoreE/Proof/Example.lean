/-
Theorem 2's assumptions hold together (`assumptions_met`), for two programs, a call
of each, and a host that answers what it asks: one takes a struct with a held and a
plain part apart, and one calls through a slot (`assumptions_met_slot`).

The kernel runs `checkE`, the lowering and Core-K's `check` on each. The
generator recurs along a well-founded order, which the kernel cannot unfold, so
`unroll` takes the first steps of it as a recursion on a number.
-/
import Lean.Elab.Term
import CoreE.Proof.Statement
import CoreK.Proof.Stmt

namespace CoreE
open CoreK

namespace Example

section
universe u v
variable {α : Sort u} {C : α → Sort v} {r : α → α → Prop} (h : WellFounded r) (F : ∀ x, (∀ y, r y x → C y) → C x)

noncomputable def unroll : Nat → ∀ x, C x
  | 0 => h.fix F
  | n + 1 => fun x => F x fun y _ => unroll n y

theorem unroll_eq : ∀ n, unroll h F n = h.fix F
  | 0 => rfl
  | n + 1 => funext fun x => by rw [unroll, unroll_eq n, h.fix_eq]

end

open Lean Meta Elab Term in
elab "unrolled% " id:ident : term => do
  let i ← getConstInfo (← realizeGlobalConstNoOverload id)
  Meta.transform (i.value! (allowOpaque := true)) (pre := fun e => do
    if e.isAppOf ``WellFounded.fix && e.getAppNumArgs ≥ 5 then
      let as := e.getAppArgs
      return .continue (mkAppN (← mkAppM ``unroll #[as[3]!, as[4]!, mkNatLit 100]) as[5:])
    return .continue)

noncomputable def genK := unrolled% gen

theorem gen_eq (cx : LCx) (c : Cfg) : gen cx c = genK cx c := by delta gen genK; simp only [unroll_eq]

/-! ## What the kernel computes -/

def isOk {ε : Type} : Except ε Unit → Bool
  | .ok _ => true
  | .error _ => false

theorem of_isOk {ε : Type} {r : Except ε Unit} (h : isOk r = true) : r = .ok () := by
  cases r with
  | ok => rfl
  | error => cases h

/-- What a call and the host need of the lowered program `k`: the call of its first
entry on `vs` is within the entry's contract, the first reply to each request can
have the payload `answer`, and nothing waits for a task. -/
def fits (k : Program) (vs answer : List Value) : Bool :=
  (decide (0 < k.entries.size) && (k.contractOf (k.entry 0).name).any fun c =>
      k.hasTys vs c.inputs.toList && c.ctxs.contains .sync && vs.all (·.inCtx .sync)) &&
    (k.requests.all fun r => (r.replies[0]?).any fun y => k.hasTys answer y.payload.toList) &&
    k.entries.all fun e => e.blocks.all fun b => !(b.edge matches .park ..)

open Lean.Parser.Tactic in
/-- Runs the check or the lowering of a program in the kernel. -/
macro "by_lowering" : tactic => `(tactic| (simp only [gen_eq]; decide +kernel))

/-! ## The assumptions -/

theorem empty_ok (p : Program) : p.storeOk {} := fun k v h => by simp at h

theorem any_some {α : Type} {o : Option α} {f : α → Bool} (h : o.any f = true) : ∃ a, o = some a ∧ f a = true := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

/-- No block of the program waits for a task. -/
theorem no_park {k : Program} (hp : (k.entries.all fun e => e.blocks.all fun b => !(b.edge matches .park ..)) = true)
    (fr : CoreK.Frame) : ((fr.blk k).edge matches .park ..) = false := by
  unfold CoreK.Frame.blk Program.entry
  cases he : k.entries[fr.entry]? with
  | none => rfl
  | some e =>
    rw [Option.getD_some]
    cases hb : e.blocks[fr.block]? with
    | none => rfl
    | some b =>
      have h1 := Array.all_eq_true_iff_forall_mem.mp hp e (Array.mem_of_getElem? he)
      simpa using Array.all_eq_true_iff_forall_mem.mp h1 b (Array.mem_of_getElem? hb)

theorem awaits_reply {k : Program}
    (hp : (k.entries.all fun e => e.blocks.all fun b => !(b.edge matches .park ..)) = true) (st : CoreK.State) :
    awaits k st = .nothing ∨ ∃ r ∈ k.requests, awaits k st = .reply r := by
  obtain ⟨stack, store, status⟩ := st
  cases status <;> cases stack <;> try exact .inl rfl
  rename_i fr rest
  simp only [awaits]
  split
  · exact .inl rfl
  have := no_park hp fr
  split
  · split
    · rename_i hr; exact .inr ⟨_, Array.mem_of_getElem? hr, rfl⟩
    · exact .inl rfl
  · rename_i he; rw [he] at this; cases this
  · exact .inl rfl

/-- A host that answers each request with its first reply, with `answer` for its payload and
no slots, keeps to Σ, whatever the program asks and when. -/
theorem assumed {p : EProgram} {vs answer : List Value} {store : Store} (source : isOk (checkE p) = true)
    (lowered : isOk (check (lowerE p)) = true) (h : fits (lowerE p) vs answer = true) (slots : (lowerE p).storeOk store) :
    Assumed p 0 vs store fun _ => .reply 0 answer {} := by
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨size, call⟩, replies⟩, parks⟩ := h
  obtain ⟨c, hc, hvs⟩ := any_some call
  simp only [Bool.and_eq_true] at hvs
  refine ⟨of_isOk source, of_isOk lowered,
    ⟨size, ⟨c, hc, hvs.1.1, .sync, List.contains_iff_mem.mp hvs.1.2, hvs.2⟩, slots⟩, fun n => ?_⟩
  generalize runK (lowerE p) (fun _ => .reply 0 answer {}) n _ = r
  generalize lowerE p = k at *
  obtain ⟨st, tr⟩ := r
  show answerOk k st (.reply 0 answer {})
  unfold answerOk
  rcases awaits_reply parks st with h | ⟨r, hr, h⟩ <;> rw [h]
  · trivial
  · obtain ⟨y, hy, he⟩ := any_some (Array.all_eq_true_iff_forall_mem.mp replies r hr)
    exact ⟨⟨y, hy, he⟩, empty_ok k⟩

/-! ## A struct with a held part

```
type Item = class
type Pair = (held: Item, plain: int)
request release(Item) take [0] releases { reply() }
contract f(Pair) -> (int) { ok }

f(p: Pair) -> (int) {
    case p { fields(held, plain) -> return(plain) }
}
```
-/

def release : Request :=
  { name := "release"
    params := #[0]
    take := #[0]
    borrows := #[]
    yields := false
    releases := true
    replies := #[{ tag := "reply", payload := #[], kind := .normal }] }

def contract : Contract :=
  { name := "f"
    typeParams := #[]
    inputs := #[3]
    outputs := #[1]
    delta := none
    version := none
    exits := #[{ kind := .ok }] }

def sigma : Program :=
  { types := #[.named "Item" #[], .named "int" #[], .record #[("held", 0), ("plain", 1)], .named "Pair" #[],
      .named "bool" #[], .named "Fault" #[], .named "Reason" #[], .named "Site" #[]]
    typeDecls := #[.cls "Item" none #[] false #[] #[], .data "Pair" #[] 2]
    units := #[]
    prims := #[]
    storages := #[]
    requests := #[release]
    contracts := #[contract]
    insts := #[]
    impls := #[]
    entries := #[] }

def program : EProgram :=
  { sigma
    entries := #[{ name := "f", params := [(0, 3)], outputs := [1]
                   body := .case (.atom (.var 0)) [("fields", [1, 2], .ret [.atom (.var 2)])]
                   vars := #["p", "held", "plain"], labels := #[] }] }

/-- The argument: an object that the call hands over, and 5. -/
def pair : Value := .product [.obj 0x8000000000000001, .int 5]

theorem source : isOk (checkE program) = true := by
  delta checkE lowerChecked lowerEntry
  by_lowering

theorem lowered : isOk (check (lowerE program)) = true := by
  delta lowerE lowerChecked lowerEntry
  by_lowering

theorem call : fits (lowerE program) [pair] [] = true := by
  delta lowerE lowerChecked lowerEntry
  by_lowering

/-! ## A call through a slot

```
type Task[R] = class
type A = class bound
storage rt.binding_live.A(A): bool ro shared empty BindingTerminated
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
contract f(Ctx, A) -> (int) ctx sync delta 0 { ok fault }
contract A.self.get(Ctx, A) -> (int) ctx sync slot delta 0 pre @rt.binding_live.A(#1) else BindingTerminated { ok fault }
contract A.get(Ctx, A) -> (int) ctx sync delta 0 { ok fault }
impl A: A.self.get = A.get

f(ctx: Ctx, a: A) -> (int) { return(op[dispatch A.self.get](ctx, a) @ℓ) }
A.get(ctx: Ctx, self: A) -> (int) { return(5) }
```
-/

namespace Slot

/-- The three contracts differ in name, and in what makes the second a slot. -/
def contract (name : String) : Contract :=
  { name
    typeParams := #[]
    inputs := #[8, 1]
    outputs := #[2]
    ctxs := [.sync]
    delta := some false
    version := none
    exits := #[{ kind := .ok }, { kind := .fault }] }

def sigma : Program :=
  { types := #[.named "Task" #[], .named "A" #[], .named "int" #[], .named "bool" #[], .named "Fault" #[],
      .named "Reason" #[], .named "Site" #[], .borrow 0, .context 2 7]
    typeDecls := #[.cls "Task" none #["R"] false #[] #[], .cls "A" none #[] true #[] #[]]
    storages := #[{ name := "rt.binding_live.A", locators := #[1], content := 3, access := .read, shared := true
                    empty := some "BindingTerminated" }]
    requests := #[{ name := "rt.fail.BindingTerminated", params := #[6], take := #[], borrows := #[], yields := false
                    fails := some "BindingTerminated", replies := #[{ tag := "failed", payload := #[4], kind := .fault }] }]
    contracts := #[contract "f",
      { contract "A.self.get" with
        slot := true
        pres := [{ check := "", args := [.read "rt.binding_live.A" #[] [.arg 1]], fault := "BindingTerminated" }] },
      contract "A.get"]
    impls := #[{ owner := "A", key := "A.self.get", entry := "A.get" }]
    entries := #[] }

def program : EProgram :=
  { sigma
    entries := #[
      { name := "f", params := [(0, 8), (1, 1)], outputs := [2]
        body := .ret [.op (.via 1) [.atom (.var 0), .atom (.var 1)] .none]
        vars := #["ctx", "a"], labels := #[] },
      { name := "A.get", params := [(0, 8), (1, 1)], outputs := [2]
        body := .ret [.atom (.lit (.int 5))]
        vars := #["ctx", "self"], labels := #[] }] }

/-- An `A`: object 1 under binding 1, which holds. -/
def object : Value := .bound 1 1 "A"

def store : Store := ({} : Store).insert (0, [object]) (.bool true)

theorem source : isOk (checkE program) = true := by
  delta checkE lowerChecked lowerEntry
  by_lowering

theorem lowered : isOk (check (lowerE program)) = true := by
  delta lowerE lowerChecked lowerEntry
  by_lowering

theorem call : fits (lowerE program) [.ctx .sync 0, object] [.fault 0] = true := by
  delta lowerE lowerChecked lowerEntry
  by_lowering

theorem live : (lowerE program).hasTy (.bool true)
    (((lowerE program).storages[(0 : UInt32).toNat]?.map (·.content)).getD noRef) = true := by
  delta lowerE lowerChecked lowerEntry
  by_lowering

end Slot

end Example

/-- Theorem 2 assumes nothing contradictory: a struct with a held and a plain
part is taken apart, and the host answers the release. -/
theorem assumptions_met : ∃ p eid vs store h, Assumed p eid vs store h :=
  ⟨Example.program, 0, [Example.pair], {}, _,
    Example.assumed Example.source Example.lowered Example.call (Example.empty_ok _)⟩

/-- Nor does it for a call through a slot, on an object whose binding holds. The object is
of a class that leaves no slot open, which a value has to be (`Program.isOf`). -/
theorem assumptions_met_slot : ∃ vs store h, Assumed Example.Slot.program 0 vs store h :=
  ⟨[.ctx .sync 0, Example.Slot.object], Example.Slot.store, _,
    Example.assumed Example.Slot.source Example.Slot.lowered Example.Slot.call
      (storeOk_insert (Example.empty_ok _) Example.Slot.live)⟩

end CoreE
