module

public import Types.Ty

public section

/-
When a `match` covers every value (03 §3.8 items 2 and 3).

The caller types the patterns first. It hands over a row for each alternative
of each branch without a guard, in the order of the source.
-/

namespace Types.Match

/-- What tells the values of a closed type apart. -/
inductive Tag where
  | bool (b : Bool)
  | none | some
  | ok | err
  | finished | cancelled
  /-- The one form of a struct. -/
  | fields
  /-- A case of an enum with fields. -/
  | case (d : DeclId)
  /-- The number of a case of an enum without. Cases with one number are one
  (02:53). -/
  | number (n : Int64)
  deriving DecidableEq, Repr

/-- A pattern, as far as it tells which values are covered. -/
inductive Pat where
  /-- `_`, `var x`, a field that `..` leaves out, and `[..]` or `{..}` on what is
  known to be an array or a dictionary. -/
  | any
  /-- One case of the type, with a pattern for each of its parts in the order of
  the declaration. A constant is split into its cases. -/
  | tag (t : Tag) (parts : List Pat)
  /-- What proves nothing: a value read when the program runs, a constant of a
  type without cases, `[a, b]`, and `[..]` on a `Variant`. -/
  | other
  deriving Repr, Inhabited

/-- The cases of a type in the order of the declaration, each with the types of
its parts. `none` for a type that no list of cases covers, such as `int` or an
enum of the engine (03 §3.8 item 2). -/
abbrev Split (T : Type) := T → Option (List (Tag × List T))

variable {T : Type}

/-- No case is listed twice. -/
def Split.Clear (split : Split T) : Prop :=
  ∀ t cs, split t = some cs → (cs.map (·.1)).Nodup

/-- The pattern is one for a place of type `t`. -/
inductive Fits (split : Split T) : T → Pat → Prop where
  | any {t : T} : Fits split t .any
  | other {t : T} : Fits split t .other
  | tag {t : T} {cs : List (Tag × List T)} {g : Tag} {ts : List T} {ps : List Pat} :
      split t = some cs → (g, ts) ∈ cs → ts.length = ps.length →
      (∀ x ∈ ts.zip ps, Fits split x.1 x.2) → Fits split t (.tag g ps)

/-! ## What is missing

A pattern without `other` also describes values: it stands for every value that
it takes. A description goes as deep as the patterns look, so it needs no value
to exist. An empty `match` on `struct Loop: var next: Loop` misses `_`, although
no `Loop` can be built (03 §3.6.2). -/

/-- `v` describes values of type `t`. -/
inductive Stands (split : Split T) : T → Pat → Prop where
  | any {t : T} : Stands split t .any
  | tag {t : T} {cs : List (Tag × List T)} {g : Tag} {ts : List T} {vs : List Pat} :
      split t = some cs → (g, ts) ∈ cs → ts.length = vs.length →
      (∀ x ∈ ts.zip vs, Stands split x.1 x.2) → Stands split t (.tag g vs)

/-- The pattern on the left is not known to take any value that the one on the
right stands for. -/
inductive Misses : Pat → Pat → Prop where
  | other {v : Pat} : Misses .other v
  | tag {g h : Tag} {ps vs : List Pat} : g ≠ h → Misses (.tag g ps) (.tag h vs)
  | part {g : Tag} {ps vs : List Pat} {x : Pat × Pat} :
      x ∈ ps.zip vs → Misses x.1 x.2 → Misses (.tag g ps) (.tag g vs)

/-- A pattern with the number of its branch. -/
abbrev Row := Nat × Pat

/-- `v` describes values of type `t` that no row takes. -/
def Missing (split : Split T) (t : T) (rows : List Row) (v : Pat) : Prop :=
  Stands split t v ∧ ∀ r ∈ rows, Misses r.2 v

/-- The order in which a reader looks for what is missing: `_` before a case, the
cases in the order of the declaration, and the parts from the left. So the first
one says `_` wherever the case does not matter. -/
inductive Before (split : Split T) : T → Pat → Pat → Prop where
  | any {t : T} {g : Tag} {vs : List Pat} : Before split t .any (.tag g vs)
  | case {t : T} {as bs cs : List (Tag × List T)} {g h : Tag × List T} {vs ws : List Pat} :
      split t = some (as ++ g :: bs ++ h :: cs) → Before split t (.tag g.1 vs) (.tag h.1 ws)
  | part {t : T} {cs : List (Tag × List T)} {g : Tag} {as bs : List T} {u : T}
      {us vs ws : List Pat} {v w : Pat} :
      split t = some cs → (g, as ++ u :: bs) ∈ cs → as.length = us.length → Before split u v w →
      Before split t (.tag g (us ++ v :: vs)) (.tag g (us ++ w :: ws))

/-! ## The limit

Whether rows cover a type is as hard as any question about true and false: with
twenty `bool` fields a hundred short rows can take a hundred thousand steps. So
the rows count up to a limit on how many kinds of values they tell apart. -/

def Pat.isTag : Pat → Bool
  | .tag .. => true
  | _ => false

/-- What the patterns say of part `i` of a value of case `g`. -/
def column (g : Tag) (i : Nat) (ps : List Pat) : List Pat :=
  ps.filterMap fun
    | .tag h qs => if h = g then qs[i]? else none
    | _ => none

theorem column_le (g : Tag) (i : Nat) (ps : List Pat) :
    sizeOf (column g i ps) ≤ sizeOf ps ∧
      (ps.any Pat.isTag = true → sizeOf (column g i ps) < sizeOf ps) := by
  induction ps with
  | nil => exact ⟨Nat.le_refl _, nofun⟩
  | cons p ps ih =>
    suffices h : sizeOf (column g i (p :: ps)) < sizeOf (p :: ps) from ⟨Nat.le_of_lt h, fun _ => h⟩
    have skip : sizeOf (column g i ps) < sizeOf (p :: ps) := by
      have := ih.1; simp only [List.cons.sizeOf_spec]; omega
    unfold column at skip ⊢
    rw [List.filterMap_cons]
    split
    · exact skip
    · rename_i q e
      split at e <;> first | cases e | skip
      split at e <;> first | cases e | skip
      have a := List.sizeOf_lt_of_mem (List.mem_of_getElem? e)
      have b := ih.1
      unfold column at b
      simp only [List.cons.sizeOf_spec, Pat.tag.sizeOf_spec]
      omega

/-- How many kinds of values the patterns at one place tell apart: one if none of
them names a case; otherwise the sum over the cases, and for each the product
over its parts. -/
def kinds (split : Split T) (t : T) (ps : List Pat) : Nat :=
  if _ : ps.any Pat.isTag then
    ((split t).getD []).map (fun c =>
      (c.2.zipIdx.map fun u => kinds split u.1 (column c.1 u.2 ps)).foldl (· * ·) 1)
    |>.sum
  else 1
termination_by sizeOf ps
decreasing_by exact (column_le _ _ ps).2 ‹_›

/-- Rows that tell more kinds of values apart are not looked into. -/
def limit : Nat := 100000

@[expose] def Large (split : Split T) (t : T) (rows : List Row) : Prop :=
  limit < kinds split t (rows.map (·.2))

instance (split : Split T) (t : T) (rows : List Row) : Decidable (Large split t rows) :=
  inferInstanceAs (Decidable (_ < _))

/-! ## The answer -/

inductive Answer where
  /-- The branches up to this one cover every value, and those before it do not.
  So the branches after it are never reached. -/
  | covered (branch : Nat)
  /-- Not covered: the first description of what is missing. -/
  | missing (v : Pat)
  /-- No branch takes everything, and there are too many kinds of values to tell. -/
  | large
  deriving Repr, Inhabited

/-- The branches up to `k` cover every value of type `t`. Beyond the limit only a
row that takes everything does. -/
def CoveredBy (split : Split T) (t : T) (rows : List Row) (k : Nat) : Prop :=
  (∃ r ∈ rows, r.1 ≤ k ∧ r.2 = .any) ∨
    ¬ Large split t rows ∧ ∀ v, ¬ Missing split t (rows.filter (·.1 ≤ k)) v

inductive Covers (split : Split T) (t : T) (rows : List Row) : Answer → Prop where
  | covered {k : Nat} : CoveredBy split t rows k → (∀ j < k, ¬ CoveredBy split t rows j) →
      Covers split t rows (.covered k)
  | missing {v : Pat} : ¬ Large split t rows → Missing split t rows v →
      (∀ w, Missing split t rows w → v = w ∨ Before split t v w) → Covers split t rows (.missing v)
  | large : Large split t rows → (∀ r ∈ rows, r.2 ≠ .any) → Covers split t rows .large

end Types.Match
