module

public import Front.Transcript
public import Front.Proof.Facts
import all Front.Facts
import all Front.Transcript

public section

/-
A transcript in which `front-check` finds nothing wrong tells of a project of which
`FactsOk` holds. So what is left to trust of C++ is that a transcript has all the
facts that there are.
-/

namespace Front.Transcript
open Types

variable {t : Transcript}

instance : LawfulBEq ByteArray where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg _ (eq_of_beq (α := Array UInt8) h)
  rfl {a} := by
    show (a.data == a.data) = true
    simp

theorem question_inj {p q : Question} (h : Wire.question.encode p = Wire.question.encode q) : p = q := by
  have a := Codec.decode_encode Wire.question p
  rw [h, Codec.decode_encode] at a
  exact (Option.some.inj a).symm

theorem of_table {f : Fact} {b : ByteArray} (h : (table t.facts)[Wire.question.encode (.inl f)]? = some b) :
    ∃ a, (⟨.inl f, a⟩ : Answered) ∈ t.facts := by
  refine Classical.byContradiction fun c => ?_
  have : (table t.facts)[Wire.question.encode (.inl f)]? = none := by
    refine Std.HashMap.getElem?_ofList_of_contains_eq_false (Bool.eq_false_iff.mpr fun m => c ?_)
    simp only [List.contains_iff_mem, List.mem_map] at m
    obtain ⟨_, ⟨⟨q, a⟩, hm, rfl⟩, hq⟩ := m
    cases question_inj hq
    exact ⟨a, hm⟩
  rw [this] at h; cases h

/-- The facts that are looked up as they are asked. -/
def direct : Fact → Prop
  | .name _ | .text _ | .hostMember (.cls _) _ => False
  | _ => True

/-- A fact that the transcript does not have is "nothing there". -/
theorem listed {f : Fact} (n : t.project.fact f ≠ default) (h : direct f) : ∃ a, (⟨.inl f, a⟩ : Answered) ∈ t.facts := by
  have e : t.project.fact f = ((table t.facts)[Wire.question.encode (.inl f)]?.bind (Wire.answer f).decode).getD default := by
    cases f with
    | hostMember o n => cases o <;> first | rfl | exact absurd h id
    | _ => first | rfl | exact absurd h id
  rw [e] at n
  cases b : (table t.facts)[Wire.question.encode (.inl f)]? with
  | none => rw [b] at n; exact absurd rfl n
  | some b' => exact of_table b

theorem memberFrom_here {facts : Table} {n : NameId} {b : ByteArray} : ∀ {k c d}, memberFrom facts n k c = some (d, b) →
    facts[Wire.question.encode (.inl (.hostMember (.cls d) n))]? = some b
  | 0, _, _, h => by cases h
  | k + 1, c, d, h => by
    unfold memberFrom at h
    split at h
    · rename_i e; cases h; exact e
    · split at h
      · exact memberFrom_here h
      · cases h

theorem covers : t.seen.Covers t.project where
  decls d h := by
    obtain ⟨a, m⟩ := listed (f := .decl d) h trivial
    exact List.mem_filterMap.mpr ⟨_, m, rfl⟩
  outer d h := by
    obtain ⟨a, m⟩ := listed (f := .members d) h trivial
    exact List.mem_filterMap.mpr ⟨_, m, rfl⟩
  named d n h := by
    obtain ⟨a, m⟩ := listed (f := .named d n) h trivial
    exact List.mem_filterMap.mpr ⟨_, m, rfl⟩
  globals n h := by
    obtain ⟨a, m⟩ := listed (f := .global n) h trivial
    exact List.mem_filterMap.mpr ⟨_, m, rfl⟩
  hosts c h := by
    obtain ⟨a, m⟩ := listed (f := .hostClass c) h trivial
    exact List.mem_filterMap.mpr ⟨_, m, rfl⟩
  members h n k := by
    cases h with
    | builtin b =>
      obtain ⟨a, m⟩ := listed (f := .hostMember (.builtin b) n) k trivial
      exact ⟨_, List.mem_filterMap.mpr ⟨_, m, rfl⟩, rfl, rfl⟩
    | cls c =>
      have at_ (c : ClassRef) : t.project.fact (.hostMember (.cls c) n) = ((memberFrom (table t.facts) n 64 c).bind
        fun (c, b) => (Wire.answer (.hostMember (.cls c) n)).decode b).getD default := rfl
      cases e : memberFrom (table t.facts) n 64 c with
      | none => rw [at_, e] at k; exact absurd rfl k
      | some r =>
        obtain ⟨d, b⟩ := r
        have here := memberFrom_here e
        obtain ⟨a, m⟩ := of_table here
        refine ⟨.cls d, List.mem_filterMap.mpr ⟨_, m, rfl⟩, trivial, ?_⟩
        rw [at_, at_, e]
        simp [memberFrom, here]
  resources w p h := by
    obtain ⟨a, m⟩ := listed (f := .resource w p) h trivial
    exact List.mem_filterMap.mpr ⟨_, m, rfl⟩

theorem facts_ok (h : t.wrong = []) : FactsOk t.project := by
  simp only [wrong, List.append_eq_nil_iff] at h
  exact facts_check _ _ covers h.1.1.1 h.1.1.2

end Front.Transcript
