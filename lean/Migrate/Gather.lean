import Migrate.Spec
import Std.Data.HashMap

/-
How the facts of a round get from the checker to the solver.

The checker knows a slot as a declaration or as a local of a body, and a place
in the way the front end names places. Both are type parameters here, `S` and
`P`, so that this module does not depend on the front end.

- A run starts with a list of its slots, each once, which the front end makes
  from the declarations and bodies of the project. The place in this list is the
  slot's number for the whole run: `gather` puts it in each round, and the
  choices that a round gives are read by it.
- Checking a piece of the source, a declaration or a body, gives the facts that
  it tells as an array of `Use`s, beside its output. This is a Lean value that
  nobody encodes. C++ keeps it with the piece's result, unread, and drops it
  when the piece is checked again.
- C++ runs the rounds. It passes the list of slots, the facts of all pieces and
  the choices so far to one call, which does `gather`, `factsOk` and `round`.
  What comes back are the new choices, or that the run is over.

The next round needs a new check of the pieces whose text the choices changed.
A call may also apply `round` again to the same facts first, as long as it
raises and some slot is undecided, so that a value which passes through ten
slots does not take ten checks. Nothing in `Migrate/Sound.lean` or
`Migrate/Ends.lean` speaks of the rounds in between.
-/

namespace Migrate

variable {S P : Type}

def Fact.number? (index : S → Option Slot) : Fact S → Option (Fact Slot)
  | .put p v => some (.put p v)
  | .fresh k => some (.fresh k)
  | .flow s => (index s).map .flow
  | .held t => some (.held t)
  | .escapes => some .escapes

def Use.number? (index : S → Option Slot) (u : Use S P) : Option (Use Slot P) := do
  some ⟨← index u.slot, ← u.fact.number? index, u.place⟩

/-- Each slot's place in the list. -/
def indexOf [DecidableEq S] [Hashable S] (names : Array S) : S → Option Slot :=
  let table : Std.HashMap S Slot :=
    Nat.fold names.size (fun i h m => m.insert names[i] i) (Std.HashMap.emptyWithCapacity names.size)
  fun s => (table[s]?).filter fun i => names[i]? == some s

/-- The facts of a round, with slots by number. `names` lists the slots of the
run and `found` the facts of each piece. A fact about a slot that is not in the
list comes back as the error; the checker and the list then disagree on which
places have no type. -/
def gather [DecidableEq S] [Hashable S] (names : Array S) (found : Array (Array (Use S P))) :
    Except (Use S P) (Facts P) :=
  let index := indexOf names
  let all := found.flatten
  match all.find? fun u => (u.number? index).isNone with
  | some u => .error u
  | none => .ok ⟨names.size, all.filterMap (·.number? index)⟩

/-- `f` with slots by number says the same as `g`. -/
inductive SameFact (names : Array S) : Fact S → Fact Slot → Prop where
  | put (p : Part) (v : Value) : SameFact names (.put p v) (.put p v)
  | fresh (k : Kind) : SameFact names (.fresh k) (.fresh k)
  | flow {s : S} {i : Slot} : names[i]? = some s → SameFact names (.flow s) (.flow i)
  | held (t : Types.Ty) : SameFact names (.held t) (.held t)
  | escapes : SameFact names .escapes .escapes

def SameUse (names : Array S) (u : Use S P) (v : Use Slot P) : Prop :=
  names[v.slot]? = some u.slot ∧ SameFact names u.fact v.fact ∧ v.place = u.place

theorem index_sound [DecidableEq S] [Hashable S] {names : Array S} {s : S} {i : Slot}
    (h : indexOf names s = some i) : names[i]? = some s := by
  simp only [indexOf, Option.filter_eq_some_iff, beq_iff_eq] at h
  exact h.2

theorem number_same [DecidableEq S] [Hashable S] {names : Array S} {u : Use S P} {v : Use Slot P}
    (h : u.number? (indexOf names) = some v) : SameUse names u v := by
  simp only [Use.number?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨i, hi, f, hf, rfl⟩ := h
  refine ⟨index_sound hi, ?_, rfl⟩
  cases e : u.fact <;> rw [e] at hf <;> simp only [Fact.number?, Option.some.injEq, Option.map_eq_some_iff] at hf
  case flow => obtain ⟨j, hj, rfl⟩ := hf; exact .flow (index_sound hj)
  all_goals subst hf; constructor

/-- Nothing is lost and nothing is made up. -/
theorem gathered [DecidableEq S] [Hashable S] {names : Array S} {found : Array (Array (Use S P))}
    {F : Facts P} (h : gather names found = .ok F) :
    F.size = names.size ∧ (∀ piece ∈ found, ∀ u ∈ piece, ∃ v ∈ F.uses, SameUse names u v) ∧
      ∀ v ∈ F.uses, ∃ piece ∈ found, ∃ u ∈ piece, SameUse names u v := by
  simp only [gather] at h
  split at h
  · cases h
  · rename_i none
    cases h
    refine ⟨rfl, fun piece hp u hu => ?_, fun v hv => ?_⟩
    · have m : u ∈ found.flatten := Array.mem_flatten.mpr ⟨piece, hp, hu⟩
      have := Array.find?_eq_none.mp none u m
      obtain ⟨v, e⟩ := Option.ne_none_iff_exists'.mp (by simpa using this)
      exact ⟨v, Array.mem_filterMap.mpr ⟨u, m, e⟩, number_same e⟩
    · obtain ⟨u, m, e⟩ := Array.mem_filterMap.mp hv
      obtain ⟨piece, hp, hu⟩ := Array.mem_flatten.mp m
      exact ⟨piece, hp, u, hu, number_same e⟩

end Migrate
