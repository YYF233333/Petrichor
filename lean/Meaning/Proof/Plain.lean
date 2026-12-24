/-
A type that names no declaration converts, compares and has its row whatever the declarations are. So a function that reads one file
and a reading of the whole program get the same answer for it, though the two number the classes of the engine differently.
-/
import Meaning.Verify

namespace Meaning.Proof
open Types (Ty TyN Hier Env Facet)

/-- A type of the language, and what is made of such. -/
def plain : Ty → Bool
  | .void | .variant | .builtin _ => true
  | .option t | .array t => plain t
  | .dict k v => plain k && plain v
  | _ => false

theorem plain_peel {t : Ty} (h : plain t) : plain t.peel.2 := by
  induction t using TyN.peel.induct with
  | case1 t ih => exact ih h
  | case2 t _ => unfold TyN.peel; split <;> simp_all

/-- What a table of §3.6.1 asks of a plain type names no declaration either. -/
theorem asks_plain (H H' : Hier) (P : Facet) {t : Ty} (h : plain t) :
    H.asks P t = H'.asks P t ∧ ((∃ ps, H.asks P t = .parts ps ∧ ∀ x ∈ ps, plain x.2) ∨ H.asks P t = .no) := by
  cases t <;> simp only [plain, Bool.false_eq_true, Bool.and_eq_true] at h <;> cases P <;>
    simp [Hier.asks, Types.yes, Types.ask, h] <;> first | done | (cases Types.Builtin.ordered _ <;> simp; done) | (cases Types.Builtin.hostKey _ <;> simp; done) | (rintro a b (h | h | h) <;> simp_all) | (rintro a b (h | h) <;> simp_all)

open Types.Capability in
/-- The first job of a list whose jobs wait for nothing, as both hierarchies take it. -/
theorem expand_plain (H H' : Hier) (seen : Seen) (rows rows' : Rows) {q : Query} (s : q.scope = none) (h : plain q.ty) :
    expand H [] seen rows q = expand H' [] seen rows' q ∧
      (expand H [] seen rows q = .refuse ∨ ∃ js, expand H [] seen rows q = .step js ∧ ∀ j ∈ js, j.waitFor = none ∧ (j.query ()).scope = none ∧ plain (j.query ()).ty) := by
  have g : granted [] q = true := by
    unfold granted; rw [s]; split
    · rename_i e; rw [e] at h; cases h
    · rfl
  obtain ⟨e, r⟩ := asks_plain H H' q.facet h
  unfold expand
  by_cases m : q ∈ seen
  · simp [m]
  · simp only [m, g, ← e, ite_true, ite_false]
    rcases r with ⟨ps, r, k⟩ | r
    · simp only [r, true_and]
      refine .inr ⟨_, rfl, fun j m => ?_⟩
      simp only [partJobs, List.mem_map] at m
      obtain ⟨x, i, rfl⟩ := m
      exact ⟨rfl, s, k x ((order_perm ps).mem_iff.mp i)⟩
    · simp [r]

open Types.Capability in
/-- One step of `run`, where the first job waits for nothing. -/
theorem run_cons (H : Hier) (fuel : Nat) (rows : Rows) (seen : Seen) (j : Job) (tail : List Job) (w : j.waitFor = none) :
    (expand H [] seen rows (j.query ()) = .refuse → run H [] fuel rows seen (j :: tail) = false) ∧
    ∀ js, expand H [] seen rows (j.query ()) = .step js →
      run H [] fuel rows seen (j :: tail) = run H [] fuel rows (seen.insert (j.query ())) (js ++ tail) := by
  have b : blocked seen j = false := by simp [blocked, w]
  have d : (j :: tail).dropWhile (blocked seen) = j :: tail := by simp [b]
  have t : (j :: tail).takeWhile (blocked seen) = [] := by simp [b]
  constructor
  · intro a
    rw [run]; split
    · simp_all
    · rename_i e; rw [d] at e; cases e; simp only [t]; split <;> simp_all
  · intro js a
    rw [run]; split
    · simp_all
    · rename_i e; rw [d] at e; cases e; simp only [t]; split <;> simp_all

open Types.Capability in
theorem run_plain (H H' : Hier) (fuel fuel' : Nat) (rows rows' : Rows) (n : Nat) : ∀ (seen : Seen) (todo : List Job), work todo ≤ n →
    (∀ j ∈ todo, j.waitFor = none ∧ (j.query ()).scope = none ∧ plain (j.query ()).ty) → run H [] fuel rows seen todo = run H' [] fuel' rows' seen todo := by
  induction n with
  | zero => intro seen todo w _; cases todo with
    | nil => rw [run, run]; simp
    | cons j js => have := cost_pos (j.query ()).ty; simp [work] at w; omega
  | succ n ih => intro seen todo w p; cases todo with
    | nil => rw [run, run]; simp
    | cons j js =>
      obtain ⟨a, b, c⟩ := p j (by simp)
      obtain ⟨u, v⟩ := expand_plain H H' seen rows rows' b c
      rcases v with v | ⟨js', v, k⟩
      · rw [(run_cons H fuel rows seen j js a).1 v, (run_cons H' fuel' rows' seen j js a).1 (u ▸ v)]
      · rw [(run_cons H fuel rows seen j js a).2 _ v, (run_cons H' fuel' rows' seen j js a).2 _ (u ▸ v)]
        have := step_work v
        refine ih _ _ ?_ fun x m => (List.mem_append.mp m).elim (k x) fun m => p x (by simp [m])
        rw [work_append]
        have h : work (j :: js) = cost (j.query ()).ty + work js := by simp [work]
        omega

theorem has_plain (H H' : Hier) (P : Facet) {t : Ty} (h : plain t) : Types.has H [] P t = Types.has H' [] P t :=
  run_plain H H' _ _ _ _ _ _ _ (Nat.le_refl _) (by simp [h])

theorem sub_plain (H H' : Hier) (s : Ty) {t : Ty} (h : plain t) : Types.sub H [] s t = Types.sub H' [] s t := by
  cases t <;> simp only [plain, Bool.false_eq_true] at h <;> simp [Types.sub]

theorem keeps_plain (H H' : Hier) : ∀ (t s : Ty), plain t → Types.keeps H [] s t = Types.keeps H' [] s t
  | .option t, s, h => by
    cases s <;> rw [Types.keeps, Types.keeps] <;> first | exact keeps_plain H H' t _ h | simp [Types.sub]
  | .void, s, h | .variant, s, h | .builtin _, s, h | .array _, s, h | .dict .., s, h => by
    cases s <;> rw [Types.keeps, Types.keeps] <;> first | exact sub_plain H H' _ h | simp

theorem toHost_plain (H H' : Hier) (o : Types.Origin) {t : Ty} (h : plain t) : Types.Conv.toHost H [] o t = Types.Conv.toHost H' [] o t := by
  unfold Types.Conv.toHost; split <;> first | simp only [plain, Bool.false_eq_true] at h | exact has_plain H H' _ h

theorem goesBare_plain (H H' : Hier) (o : Types.Origin) {s : Ty} (t : Ty) (h : plain s) : Types.Conv.goesBare H [] o s t = Types.Conv.goesBare H' [] o s t := by
  unfold Types.Conv.goesBare; split <;> first | rfl | exact has_plain H H' _ h | simp only [plain, Bool.false_eq_true] at h

theorem atom_plain (H H' : Hier) (o : Types.Origin) {s t : Ty} (hs : plain s) (ht : plain t) : Types.Conv.atom H [] o s t = Types.Conv.atom H' [] o s t := by
  have w : Types.Conv.widens H s t = Types.Conv.widens H' s t := by
    unfold Types.Conv.widens; split <;> first | rfl | simp only [plain, Bool.false_eq_true] at hs
  simp only [Types.Conv.atom, keeps_plain H H' t s ht, w, toHost_plain H H' o hs, goesBare_plain H H' o t hs]

theorem conv_plain (H H' : Hier) (o : Types.Origin) (s t : Ty) (hs : plain s) (ht : plain t) : Types.conv H [] o s t = Types.conv H' [] o s t := by
  fun_induction Types.conv H [] o s t with
  | case1 o s b n m k ih => rw [Types.conv]; rw [Types.Conv.room, has_plain H H' _ (plain_peel hs)] at k; rw [Types.Conv.room, ite_eq_left k, ih (plain_peel hs) (plain_peel (t := b) ht)]
  | case2 o s b n m k => rw [Types.conv]; rw [Types.Conv.room, has_plain H H' _ (plain_peel hs)] at k; rw [Types.Conv.room, ite_eq_right k]
  | case6 o s t no1 no2 no3 => rw [Types.conv]; exact atom_plain H H' o hs ht; all_goals assumption
  | _ => cases hs

theorem eqable_plain (H H' : Hier) {s t : Ty} (hs : plain s) (ht : plain t) : Types.eqable H [] {} {} s t = Types.eqable H' [] {} {} s t := by
  have n (t : Ty) (h : plain t) : H.isNumeric t = H'.isNumeric t := by cases t <;> simp only [plain, Bool.false_eq_true] at h <;> rfl
  have a := plain_peel hs
  have b := plain_peel ht
  simp only [Types.eqable, Types.Conv.numbers, n _ a, n _ b, toHost_plain H H' _ a, toHost_plain H H' _ b, goesBare_plain H H' _ _ a, goesBare_plain H H' _ _ b]

theorem orderable_plain (H H' : Hier) {s t : Ty} (hs : plain s) (ht : plain t) : Types.orderable H [] s t = Types.orderable H' [] s t := by
  have n (t : Ty) (h : plain t) : H.isNumeric t = H'.isNumeric t := by cases t <;> simp only [plain, Bool.false_eq_true] at h <;> rfl
  simp only [Types.orderable, Types.Conv.numbers, n _ hs, n _ ht, has_plain H H' _ hs]

/-- §3.5.1 The row is the same, and what it names is plain. -/
theorem row_plain (H H' : Hier) (op : SyntaxKinds.BinaryOp) {s t : Ty} (hs : plain s) (ht : plain t) :
    row H op s t = row H' op s t ∧ ∀ a b c, row H op s t = some (a, b, c) → plain a ∧ plain b ∧ plain c := by
  have l (s t : Ty) (h : plain s) : plain ((List.range (t.peel.1 - s.peel.1)).foldl (fun s _ => .option s) s) := by
    generalize List.range _ = r
    induction r generalizing s with
    | nil => exact h
    | cons _ _ ih => exact ih (.option s) h
  have e := eqable_plain H H' hs ht
  have o := orderable_plain H H' hs ht
  refine ⟨by simp only [row, e, o], fun a b c h => ?_⟩
  cases op <;> simp only [row, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  case equal | notEqual => obtain ⟨_, rfl, rfl, rfl⟩ := h; exact ⟨l s t hs, l t s ht, rfl⟩
  case less | lessEqual | greater | greaterEqual => obtain ⟨_, rfl, rfl, rfl⟩ := h; exact ⟨hs, ht, rfl⟩
  case bitAnd | bitOr | bitXor | shiftLeft | shiftRight => obtain ⟨_, rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl⟩
  all_goals
    repeat' split at h
    all_goals first
      | (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; first | exact ⟨rfl, rfl, rfl⟩ | exact ⟨hs, ht, rfl⟩ | exact ⟨hs, hs, hs⟩)
      | simp at h

end Meaning.Proof
