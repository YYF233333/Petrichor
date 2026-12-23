/-
A program means all its runs, for every number of steps. With more steps a run does the same, up to where the shorter one
was cut (`Program.act_more`).

Nothing here speaks of a rule. A body names what it enters and cannot go into it (`goInto`), so all that a rule can do is a
tree, and this holds for every tree.
-/
import Meaning.Run

namespace Meaning

/-- §4.1.3.2b The runs do the same, up to where the first one is cut. -/
inductive Run.Begins {α : Type} : Run α → Run α → Prop
  | cut (r : Run α) : Begins .cut r
  | done (x : α) : Begins (.done x) (.done x)
  | asks {q : Ask} {w : World} {go go' : Answer → World → Run α} : (∀ a w', Begins (go a w') (go' a w')) → Begins (.asks q w go) (.asks q w go')
  | enters {e : Enter} {s : State} {go go' : Except Out e.Gives × State → Run α} : (∀ r, Begins (go r) (go' r)) →
      Begins (.enters e s go) (.enters e s go')
  | passes {w : World} {r r' : Run α} : Begins r r' → Begins (.passes w r) (.passes w r')

variable {α β : Type}

theorem Run.Begins.refl (r : Run α) : r.Begins r := by
  induction r with
  | done x => exact .done x
  | asks _ _ _ ih => exact .asks ih
  | enters _ _ _ ih => exact .enters ih
  | passes _ _ ih => exact .passes ih
  | cut => exact .cut _

theorem Run.Begins.trans {a b c : Run α} (h : a.Begins b) (k : b.Begins c) : a.Begins c := by
  induction h generalizing c with
  | cut => exact .cut _
  | done => exact k
  | asks _ ih => cases k with | asks k => exact .asks fun a w => ih a w (k a w)
  | enters _ ih => cases k with | enters k => exact .enters fun r => ih r (k r)
  | passes _ ih => cases k with | passes k => exact .passes (ih k)

theorem Run.Begins.bind {r r' : Run α} {f f' : α → Run β} (h : r.Begins r') (k : ∀ x, (f x).Begins (f' x)) : (r.bind f).Begins (r'.bind f') := by
  induction h with
  | cut => exact .cut _
  | done x => exact k x
  | asks _ ih => exact .asks ih
  | enters _ ih => exact .enters ih
  | passes _ ih => exact .passes ih

/-- §4.1.3.2b What is entered goes further, so the whole does. -/
theorem Run.Begins.within {into into' : (what : Enter) → State → Run (Except Out what.Gives × State)}
    (h : ∀ e s, (into e s).Begins (into' e s)) (r : Run α) : (r.within into).Begins (r.within into') := by
  induction r with
  | done x => exact .done x
  | asks _ _ _ ih => exact .asks ih
  | enters e s _ ih => exact .passes ((h e s).bind ih)
  | passes _ _ ih => exact .passes ih
  | cut => exact .cut _

theorem Program.enter_more (p : Program) {n m : Nat} (h : n ≤ m) (e : Enter) (s : State) : (p.enter n e s).Begins (p.enter m e s) := by
  induction n generalizing m e s with
  | zero => exact .cut _
  | succ n ih => cases m with
    | zero => omega
    | succ m => exact Run.Begins.within (fun e s => ih (by omega) e s) _

/-- §4.1.3.2b For any action of any program: what it does in `n` steps is the beginning of what it does in more. -/
theorem Program.act_more (p : Program) {n m : Nat} (h : n ≤ m) (x : M α) (s : State) : (p.act n x s).Begins (p.act m x s) :=
  Run.Begins.within (fun e s => p.enter_more h e s) _

/-! ## The laws of `M` -/

theorem Run.bind_done (r : Run α) : r.bind .done = r := by
  induction r <;> simp_all [Run.bind]

theorem Run.bind_bind {γ : Type} (r : Run α) (f : α → Run β) (g : β → Run γ) : (r.bind f).bind g = r.bind fun x => (f x).bind g := by
  induction r <;> simp_all [Run.bind]

instance : LawfulMonad Run := LawfulMonad.mk' _
  (id_map := fun r => Run.bind_done r)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun r f g => Run.bind_bind r f g)

end Meaning
