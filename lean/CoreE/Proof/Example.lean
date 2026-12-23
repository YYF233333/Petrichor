/-
Theorem 2's assumptions hold together (`assumptions_met`): for a program that
takes a struct with a held and a plain part apart, a call of it, and a host that
answers its release.

The kernel runs `checkE`, the lowering and Core-K's `check` on the program. The
generator recurs along a well-founded order whose proof the kernel cannot unfold,
so `guardWf` puts steps in front of that proof that it can take. Which proof
stands there changes nothing: any two are equal by definition.
-/
import Lean.Elab.Term
import CoreE.Proof.Statement

namespace CoreE
open CoreK

namespace Example

/-- `h` with `n` steps in front that the kernel can take without unfolding `h`. -/
theorem guardWf {α : Sort _} {r : α → α → Prop} (h : WellFounded r) : Nat → WellFounded r
  | 0 => h
  | n + 1 => ⟨fun a => .intro a fun b _ => (guardWf h n).apply b⟩

open Lean Meta Elab Term in
/-- The value of a definition by well-founded recursion, guarded. -/
elab "guarded% " id:ident : term => do
  let i ← getConstInfo (← realizeGlobalConstNoOverload id)
  Meta.transform (i.value! (allowOpaque := true)) (pre := fun e => do
    if e.isAppOf ``WellFounded.fix && e.getAppNumArgs ≥ 4 then
      let as := e.getAppArgs
      return .continue (mkAppN e.getAppFn (as.set! 3 (← mkAppM ``guardWf #[as[3]!, mkNatLit 100])))
    return .continue)

def genK := guarded% gen

theorem gen_eq (cx : LCx) (c : Cfg) : gen cx c = genK cx c := by delta gen genK; rfl

/-! ## The program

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
    thread := none
    version := none
    exits := #[{ kind := .ok }]
    effects := #[] }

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

/-- The host answers each request with its first reply, without payload or slots. -/
def host : THost := fun _ => .reply 0 [] {}

/-! ## The assumptions -/

theorem source : checkE program = .ok () := by
  have : (match checkE program with | .ok () => true | .error _ => false) = true := by
    delta checkE lowerChecked lowerEntry
    simp only [gen_eq]
    decide +kernel
  split at this <;> first | assumption | cases this

theorem lowered : check (lowerE program) = .ok () := by
  have : (match check (lowerE program) with | .ok () => true | .error _ => false) = true := by
    delta lowerE lowerChecked lowerEntry
    simp only [gen_eq]
    decide +kernel
  split at this <;> first | assumption | cases this

/-- What the call and the host need of the lowered program: the call is within
the entry's contract, each request has a reply without payload, and nothing
waits for a task. -/
theorem fits : (0 < (lowerE program).entries.size ∧
      (((lowerE program).contractOf ((lowerE program).entry 0).name).any fun c =>
        (lowerE program).hasTys [pair] c.inputs.toList && c.ctxs.contains .sync && [pair].all (·.inCtx .sync)) = true) ∧
    ((lowerE program).requests.all fun r => (r.replies[0]?).any (·.payload.isEmpty)) = true ∧
    ((lowerE program).entries.all fun e => e.blocks.all fun b => !(b.edge matches .park ..)) = true := by
  delta lowerE lowerChecked lowerEntry
  simp only [gen_eq]
  decide +kernel

theorem empty_ok (p : Program) : p.storeOk {} := fun k v h => by simp at h

theorem any_some {α : Type} {o : Option α} {f : α → Bool} (h : o.any f = true) : ∃ a, o = some a ∧ f a = true := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

theorem ready : Ready (lowerE program) 0 [pair] {} := by
  obtain ⟨⟨size, call⟩, -, -⟩ := fits
  obtain ⟨c, hc, h⟩ := any_some call
  simp only [Bool.and_eq_true] at h
  exact ⟨size, ⟨c, hc, h.1.1, .sync, List.contains_iff_mem.mp h.1.2, h.2⟩, empty_ok _⟩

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

theorem fair : HostFits (lowerE program) host 0 [pair] {} := by
  obtain ⟨-, replies, parks⟩ := fits
  intro n
  generalize runK (lowerE program) host n _ = r
  generalize lowerE program = k at *
  obtain ⟨st, tr⟩ := r
  show answerOk k st (.reply 0 [] {})
  unfold answerOk
  rcases awaits_reply parks st with h | ⟨r, hr, h⟩ <;> rw [h]
  · trivial
  · obtain ⟨y, hy, he⟩ := any_some (Array.all_eq_true_iff_forall_mem.mp replies r hr)
    exact ⟨⟨y, hy, by rw [Array.isEmpty_iff.mp he]; rfl⟩, empty_ok k⟩

end Example

/-- Theorem 2 assumes nothing contradictory: a struct with a held and a plain
part is taken apart, and the host answers the release. -/
theorem assumptions_met : ∃ p eid vs store h, Assumed p eid vs store h :=
  ⟨Example.program, 0, [Example.pair], {}, Example.host, Example.source, Example.lowered, Example.ready, Example.fair⟩


end CoreE
