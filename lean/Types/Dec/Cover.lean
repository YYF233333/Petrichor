module

public import Types.Spec.Cover

public section

/-! Deciding whether a `match` covers every value (03 §3.8). -/

namespace Types.Match

namespace Matrix

variable {T : Type}

abbrev Table := List (Nat × List Pat)

def project (f : List Pat → Option (List Pat)) (rows : Table) : Table :=
  rows.filterMap fun r => (f r.2).map (r.1, ·)

/-- A tag cannot rule out `_`. Only `other` does. -/
def dropHead : List Pat → Option (List Pat)
  | .any :: ps | .tag .. :: ps => some ps
  | _ => none

def wild : List Pat → Option (List Pat)
  | .any :: ps => some ps
  | _ => none

def expand (g : Tag) (n : Nat) : List Pat → Option (List Pat)
  | .any :: ps => some (List.replicate n .any ++ ps)
  | .tag h qs :: ps => if h = g then some (qs ++ ps) else none
  | _ => none

def named (r : Nat × List Pat) : Bool :=
  match r.2 with
  | .tag .. :: _ => true
  | _ => false

def names (g : Tag) (r : Nat × List Pat) : Bool :=
  match r.2 with
  | .tag h _ :: _ => decide (h = g)
  | _ => false

/- Expanding a wildcard can add columns, but adds no concrete pattern. -/
noncomputable def weight : List Pat → Nat
  | [] => 0
  | .any :: ps => weight ps
  | p :: ps => sizeOf p + weight ps

noncomputable def mass (rows : Table) : Nat := (rows.map fun r => weight r.2).sum

theorem project_le {f : List Pat → Option (List Pat)}
    (h : ∀ ps qs, f ps = some qs → weight qs ≤ weight ps)
    (rows : Table) : mass (project f rows) ≤ mass rows := by
  induction rows with
  | nil => exact Nat.le_refl _
  | cons r rows ih =>
    cases e : f r.2 with
    | none =>
      simp [mass, project, e] at ih ⊢
      omega
    | some qs =>
      simpa [mass, project, e] using Nat.add_le_add (h _ _ e) ih

theorem drop_le (rows : Table) : mass (project dropHead rows) ≤ mass rows := by
  apply project_le
  rintro (_ | ⟨_ | ⟨_, _⟩ | _, _⟩) qs e <;> simp [dropHead] at e <;> subst qs <;> simp [weight]

theorem wild_le (rows : Table) : mass (project wild rows) ≤ mass rows := by
  apply project_le
  rintro (_ | ⟨_ | ⟨_, _⟩ | _, _⟩) qs e <;> simp [wild] at e <;> subst qs <;> simp [weight]

theorem expand_lt (g : Tag) (n : Nat) (rows : Table) (h : rows.any named) :
    mass (project (expand g n) rows) < mass rows := by
  have add (qs ps : List Pat) : weight (qs ++ ps) ≤ sizeOf qs + weight ps := by
    induction qs with
    | nil => simp
    | cons q qs ih =>
      cases q <;> simp only [List.cons_append, weight, List.cons.sizeOf_spec] <;> omega
  have rep (ps : List Pat) : weight (List.replicate n .any ++ ps) = weight ps := by
    clear h
    induction n with
    | zero => rfl
    | succ n ih => simpa [List.replicate_succ, weight] using ih
  have step (rs : Table) :
      mass (project (expand g n) rs) ≤ mass rs ∧
      (rs.any named → mass (project (expand g n) rs) < mass rs) := by
    induction rs with
    | nil => exact ⟨Nat.le_refl _, nofun⟩
    | cons r rs ih =>
      rcases r with ⟨i, _ | ⟨_ | ⟨a, qs⟩ | _, ps⟩⟩
      · simp [mass, project, expand, named, weight] at ih ⊢
        exact ih
      · simp [mass, project, expand, named, weight, rep] at ih ⊢
        exact ih
      · have := add qs ps
        by_cases e : a = g <;>
          simp [mass, project, expand, named, weight, e, Pat.tag.sizeOf_spec] at ih ⊢ <;> omega
      · have lt : mass (project (expand g n) rs) < mass ((i, .other :: ps) :: rs) := by
          simp only [mass, List.map_cons, List.sum_cons, weight, Pat.other.sizeOf_spec] at ih ⊢
          omega
        exact ⟨Nat.le_of_lt lt, fun _ => lt⟩
  exact (step rows).2 h

/-- Defer the description until a gap is known. In particular the search for
`_` does not branch off at each level of a nested constructor. -/
inductive Result where
  | covered (k : Nat)
  | missing (build : Unit → List Pat)

def Result.map (f : List Pat → List Pat) : Result → Result
  | .covered k => .covered k
  | .missing build => .missing fun _ => f (build ())

def pack (g : Tag) (n : Nat) (vs : List Pat) : List Pat :=
  .tag g (vs.take n) :: vs.drop n

def across (check : Tag × List T → Result) : List (Tag × List T) → Result
  | [] => .covered 0
  | c :: cs =>
    match check c with
    | .missing build => .missing build
    | .covered k =>
      match across check cs with
      | .missing build => .missing build
      | .covered j => .covered (max k j)

def preferAny (skip : Unit → Result) : Result → Result
  | .covered k => .covered k
  | .missing build => .missing fun _ =>
    match skip () with
    | .missing first => first ()
    | .covered _ => build ()

def solve (split : Split T) (ts : List T) (rows : Table) : Result :=
  match ts with
  | [] =>
    match (rows.map Prod.fst).min? with
    | some k => .covered k
    | none => .missing fun _ => []
  | t :: tail =>
    let skip := fun _ => (solve split tail (project dropHead rows)).map (.any :: ·)
    if h : rows.any named then
      -- Cases no row names have only wildcard rows and share the same tail.
      let rest := Thunk.mk fun _ => solve split tail (project wild rows)
      preferAny skip (across (fun c =>
        if rows.any (names c.1) then
          (solve split (c.2 ++ tail) (project (expand c.1 c.2.length) rows)).map
            (pack c.1 c.2.length)
        else
          rest.get.map (.tag c.1 (List.replicate c.2.length .any) :: ·))
        ((split t).getD []))
    else skip ()
termination_by (mass rows, ts.length)
decreasing_by
  · have := drop_le rows
    simp_wf
    omega
  · have := wild_le rows
    simp_wf
    omega
  · exact Prod.Lex.left _ _ (expand_lt _ _ rows h)

end Matrix

open Matrix in
/-- The branches of a `match` on a value of type `t` up to which every value is
covered, or the first description of what is missing (`Covers`). -/
def cover {T : Type} (split : Split T) (t : T) (rows : List Row) : Answer :=
  if Large split t rows then
    match (rows.filterMap fun r => match r.2 with
      | .any => some r.1
      | _ => none).min? with
    | some k => .covered k
    | none => .large
  else
    match solve split [t] (rows.map fun r => (r.1, [r.2])) with
    | .covered k => .covered k
    | .missing build => .missing ((build ()).headD .any)

end Types.Match
