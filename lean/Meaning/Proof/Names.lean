/-
The numbers of names: what a name of a source has one number for, in the program that the functions make and in any that is whole.
-/
import Meaning.Judge.File

namespace Meaning.Proof
open Types (NameId)

theorem lookup_table (l : List String) (k : Nat) (h : k + l.length < 2 ^ 32) (v : Nat) (a : v < 2 ^ 32) :
    ((l.zipIdx k).map fun (s, i) => ((UInt32.ofNat i : NameId), s)).lookup (.ofNat v) = if k ≤ v then l[v - k]? else none := by
  induction l generalizing k with
  | nil => simp
  | cons s l ih =>
    simp only [List.length_cons] at h
    simp only [List.zipIdx_cons, List.map_cons, List.lookup_cons]
    have e : ((UInt32.ofNat v : NameId) == .ofNat k) = decide (v = k) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
      constructor
      · intro e
        have := congrArg UInt32.toNat e
        simpa [Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt (show k < 2 ^ 32 by omega)] using this
      · rintro rfl; rfl
    rw [e, ih (k + 1) (by omega)]
    by_cases c : v = k
    · subst c; simp
    · simp only [c, decide_false]
      by_cases d : k ≤ v
      · rw [ite_eq_left (show k + 1 ≤ v by omega), ite_eq_left d, show v - k = (v - (k + 1)) + 1 by omega, List.getElem?_cons_succ]
      · rw [ite_eq_right (show ¬ k + 1 ≤ v by omega), ite_eq_right d]

theorem table_id (n : Judge.Names) (h : n.all.length < 2 ^ 32) (s : String) : n.table.lookup (n.id s) = n.all[n.all.idxOf s]? := by
  have := lookup_table n.all 0 (by omega) (n.all.idxOf s) (Nat.lt_of_le_of_lt List.idxOf_le_length h)
  simpa [Judge.Names.table, Judge.Names.id] using this

/-- §1.3.1a A name that is spelled by its number is none of a source. -/
theorem not_name (v : NameId) : isName s!"<{v}>" = false := by
  have b : Grammar.beginsName '<' = false := by decide
  have e : (s!"<{v}>").toList = '<' :: ((toString v).toList ++ [ '>' ]) := by
    show (("<" ++ toString v ++ ">" : String)).toList = _
    rw [String.toList_append, String.toList_append]; rfl
  simp [isName, e, b]

/-- Two names of a source have one number only where they are one name. -/
theorem id_name {n : Judge.Names} (h : n.all.length < 2 ^ 32) {p : Program} (e : p.names = n.table) {x y : String} (nx : isName x) (tx : p.text (n.id x) = x)
    (i : n.id y = n.id x) : y = x := by
  unfold Program.text at tx
  rw [e, table_id n h] at tx
  have two := (table_id n h y).symm.trans ((congrArg (fun v => List.lookup v n.table) i).trans (table_id n h x))
  cases c : n.all[n.all.idxOf x]? with
  | none => rw [c, Option.getD_none] at tx; rw [← tx, not_name] at nx; cases nx
  | some x' =>
    rw [c] at two
    obtain ⟨lx, ex⟩ := List.getElem?_eq_some_iff.mp c
    obtain ⟨ly, ey⟩ := List.getElem?_eq_some_iff.mp two
    rw [List.getElem_idxOf] at ex ey
    rw [ex, ey]

/-- §1.3.1a Two numbers with the spelling of a name of the source are one. -/
theorem text_inj {p : Program} (w : p.isWhole) {x : String} (nx : isName x) {a b : NameId} (ha : p.text a = x) (hb : p.text b = x) : a = b := by
  have find {a : NameId} (h : p.text a = x) : (a, x) ∈ p.names := by
    unfold Program.text at h
    cases l : p.names.lookup a with
    | none => rw [l, Option.getD_none] at h; rw [← h, not_name] at nx; cases nx
    | some y => rw [l, Option.getD_some] at h; subst h; obtain ⟨_, _, e, _⟩ := List.lookup_eq_some_iff.mp l; rw [e]; simp
  have nodup : (p.names.map (·.2)).Nodup := by simp only [Program.isWhole, Bool.and_eq_true, decide_eq_true_eq] at w; exact w.1.1.1.1.1.1.1.1.2
  have one : ∀ l : List (NameId × String), (l.map (·.2)).Nodup → (a, x) ∈ l → (b, x) ∈ l → a = b := by
    intro l
    induction l with
    | nil => simp
    | cons y l ih =>
      intro n ma mb
      simp only [List.map_cons, List.nodup_cons] at n
      rcases List.mem_cons.mp ma with ea | ma <;> rcases List.mem_cons.mp mb with eb | mb
      · rw [← ea] at eb; exact (Prod.mk.inj eb).1.symm
      · exact absurd (List.mem_map.mpr ⟨_, mb, by rw [← ea]⟩) n.1
      · exact absurd (List.mem_map.mpr ⟨_, ma, by rw [← eb]⟩) n.1
      · exact ih n.2 ma mb
  exact one _ nodup (find ha) (find hb)

end Meaning.Proof
