import Front.OutSample
import Front.Proof.Sample

/-
The conditions on what the calls give can hold together, for outputs with errors
and for outputs without: `Out.Sample` meets them, in a view that meets the
conditions of the declaration layer (`view_ok`).
-/

namespace Out.Sample
open Syntax SyntaxKinds Types
open Front.Sample
open Front (DeclView)

theorem view_ok : Front.FactsOk view ∧ Front.ItemsOk view := ⟨facts_ok, items_ok⟩

/-! ## Trees that the parser can make -/

theorem right_valid : (Stmt.rawPart rightCode).Valid false where
  origin := by decide +kernel
  ids := by decide +kernel
  keeps := by decide +kernel
  whole := by decide +kernel

theorem wrong_valid : (Stmt.rawPart wrongCode).Valid true where
  origin := by decide +kernel
  ids := by decide +kernel
  keeps := by decide +kernel
  whole := by simp

theorem broken_valid : brokenClass.raw.Valid false where
  origin := by decide +kernel
  ids := by decide +kernel
  keeps := by decide +kernel
  whole := by decide +kernel

theorem d_valid : dClass.raw.Valid false where
  origin := by decide +kernel
  ids := by decide +kernel
  keeps := by decide +kernel
  whole := by decide +kernel

/-- The files with a syntax error: none, and file 2 with the wrong body. -/
def none_ : UInt32 → Bool := fun _ => false
def second : UInt32 → Bool := (· == 2)

/-- The trees of each piece of file 2, with the body `b`. -/
def trees (b : Block) : Piece → List Raw
  | .body _ => [Stmt.rawPart b]
  | .decl c => if c = d then [dClass.raw] else if c = broken then [brokenClass.raw] else []

/-! ## Bodies -/

/-- A row without a type claims only its name. -/
theorem untyped_true {v : DeclView} {Δ : Env} {r : List Raw} {ls : List Local} {m : Mark} {s : Symbol}
    (e : s.exists_ v r = true) (n : m.names v r s = true) : Use.True_ v Δ r ls ⟨m, s, none⟩ where
  exists_ := e
  named := n
  shaped := by simp
  declared := by simp

/-- The field `a` in `S(a = ...)`, an `int`. -/
theorem field_true {r : List Raw} {ls : List Local} {m : Mark} (n : m.names view r (.decl sA) = true) :
    Use.True_ view (view.env dGet) r ls ⟨m, .decl sA, some (.builtin .int)⟩ where
  exists_ := by show (view.decl? sA).isSome = true; decide +kernel
  named := n
  shaped := by
    intro t e
    cases e
    exact .builtin _
  declared := by
    intro t e ss h
    cases e
    have : Symbol.views view ls (.decl sA) = some [.builtin .int] := by
      simp only [Symbol.views]
      decide +kernel
    rw [this] at h
    cases h
    exact ⟨_, .head _, [], .refl _⟩

theorem right_ok : BodyOk view none_ code (trees rightCode (.body code)) rightOut rightDraft where
  diags := ⟨by decide +kernel, by decide +kernel⟩
  sorted := by decide +kernel
  uses := by
    intro u m
    simp only [rightOut, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact untyped_true (by decide +kernel) (by decide +kernel)
    · exact field_true (by decide +kernel)
  locals := by simp [rightOut]
  covers := fun _ _ _ => by decide +kernel
  gaps := by decide +kernel
  names := fun _ => by decide +kernel
  places := by decide +kernel

/-- Without `S` among its names, its error would pass unseen. -/
example : ({ rightDraft with names := [] } : Draft).namesAll view = false := by decide +kernel

theorem wrong_ok : BodyOk view second code (trees wrongCode (.body code)) wrongOut wrongDraft where
  diags := ⟨by decide +kernel, by decide +kernel⟩
  sorted := by decide +kernel
  uses := by
    intro u m
    simp only [wrongOut, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl
    · exact untyped_true (by decide +kernel) (by decide +kernel)
    · exact untyped_true (by decide +kernel) (by decide +kernel)
    · exact untyped_true (by decide +kernel) (by decide +kernel)
    · exact field_true (by decide +kernel)
  locals := by simp [wrongOut]
  covers := by intro h; cases h
  gaps := by decide +kernel
  names := fun h => absurd h (by decide +kernel)
  places := by decide +kernel

/-! ## Headers -/

theorem broken_base_ok : AnswerOk view none_ (.decl broken) [brokenClass.raw] brokenBase where
  diags := ⟨by decide +kernel, by decide +kernel⟩
  failed := fun _ => .inl (by decide +kernel)
  holds := by decide +kernel

theorem broken_cls_ok : AnswerOk view none_ (.decl broken) [brokenClass.raw] brokenCls where
  diags := ⟨by decide +kernel, by decide +kernel⟩
  failed := fun _ => .inr (by decide +kernel)
  holds := by decide +kernel

/-- C++ hands back what these two answered. -/
theorem broken_answers : view.item (.base broken) = brokenBase.ans ∧ view.item (.cls broken) = brokenCls.ans := by
  decide +kernel

/-- What stopped the class is reported at its base. -/
theorem broken_leads : ∃ d ∈ brokenBase.diags, d.isError = true ∧ d.at_ = .code ⟨.decl broken, .name 3⟩ := by
  decide +kernel

theorem d_ok (broken : UInt32 → Bool) (b : Block) : DeclOk view broken d (trees b (.decl d)) dOut where
  diags := ⟨by simp [dOut], by simp [dOut]⟩
  sorted := by decide +kernel
  uses := by
    intro u m
    simp only [dOut, List.mem_cons, List.not_mem_nil, or_false] at m
    have (s : Symbol) (id : UInt32) (h : (s.exists_ view [dClass.raw] && (Mark.mk id none).names view [dClass.raw] s) = true) :
        Use.True_ view (view.env d) (trees b (.decl d)) [] ⟨⟨id, none⟩, s, none⟩ := by
      rw [Bool.and_eq_true] at h
      exact untyped_true h.1 h.2
    rcases m with rfl | rfl | rfl <;> exact this _ _ (by decide +kernel)
  same := by
    show ∀ p ∈ dOut.same, p.1.exists_ view [dClass.raw] = true ∧ p.2.exists_ view [dClass.raw] = true ∧
      p.1.name? view [dClass.raw] = p.2.name? view [dClass.raw]
    decide +kernel
  covers := fun _ _ _ => by
    show covers [dClass.raw] dOut.uses = true
    decide +kernel
  holds := by simp [dOut]

/-! ## Files -/

theorem right_file_ok : FileOk view none_ 2 (trees rightCode) [(code, rightDraft)] rightFile where
  decls := by simpa [rightFile] using d_ok none_ rightCode
  bodies := by simpa [rightFile] using right_ok
  summaries := by decide +kernel
  diags := by decide +kernel
  ran := by
    intro p _
    refine ⟨rfl, by decide +kernel, ?_⟩
    simp only [List.mem_singleton, forall_eq]
    exact ⟨by decide +kernel, by unfold Front.Backed; decide +kernel⟩
  why := by
    intro ws h
    have : rightDraft.program?.isSome = true := by decide +kernel
    simp only [rightFile] at h
    split at h <;> simp_all

theorem wrong_file_ok : FileOk view second 2 (trees wrongCode) [(code, wrongDraft)] wrongFile where
  decls := by simpa [wrongFile] using d_ok second wrongCode
  bodies := by simpa [wrongFile] using wrong_ok
  summaries := by decide +kernel
  diags := by decide +kernel
  ran := by intro p h; cases h
  why := by
    intro ws h
    cases h
    decide +kernel

end Out.Sample
