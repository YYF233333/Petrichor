/-
The same as `Meaning.Proof.Expr` for a new array or dictionary.
-/
import Meaning.Proof.Expr

namespace Meaning.Proof
open Types (Ty NameId DeclId)
open SyntaxKinds (BinaryOp UnaryOp)

variable {f : Fill} {c d : Ctx}

/-! ## Arrays and dictionaries -/

/-- §3.2.1h §3.2.3 The type `ty` of a new array or dictionary, as `Ctx.built` asks for it. -/
def As (d : Ctx) (bare : Ty) (s : Types.Src) (ty : Ty) : Option Ty → Prop
  | some w => ty = if w.peel.2 == .variant then bare else w.peel.2
  | none => Types.common d.H [] [s] = some ty

/-- §3.2.1h §3.2.1h1 §3.2.3 The type of a new array or dictionary. -/
theorem literal_type (S : Sight f c d) {β : Type} {id : UInt32} {want : Option Ty} {src : Unit → J Types.Src} {bare ty : Ty} {items : Ty → Option β} {u : β} {s : Types.Src}
    (hs : Holds (· = s) (src ())) (hw : As d bare s ty want) (hu : items ty = some u) :
    Holds (· = (ty, u)) (Judge.literalType c id want src bare items) := by
  unfold Judge.literalType
  cases want with
  | some w => simp only [As] at hw ⊢; subst hw; simp only [hu]; exact rfl
  | none =>
    refine holds_bind hs fun _ e => ?_
    subst e
    simp only [As] at hw
    simp only [S.hier, hw, hu]
    exact rfl

theorem terms_map (es : List Syntax.Expr) : Judge.terms f c es = es.map fun e => (Judge.exprId e, Judge.term f c e) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [Judge.terms, ih, List.map_cons]

theorem items_only (S : Sight f c d) {u : Ty} : ∀ (es : List Syntax.Expr) (ts : List Into), (∀ e ∈ es, Fixed f c d e) → Sames (nodes f.text es) (Into.nodes d.P.text d.root ts) →
    Clear (Into.checkAll d ts) → Into.allTo u ts → Holds (· = ts) (J.all ((Judge.terms f c es).map fun (at_, p) => Judge.fit c at_ u p)) ∧ Holds (· = Into.srcs ts) (J.all ((Judge.terms f c es).map (·.2.src ())))
  | [], [], _, _, _, _ => ⟨rfl, rfl⟩
  | [], _ :: _, _, s, _, _ => s.elim
  | _ :: _, [], _, s, _, _ => s.elim
  | e :: es, .mk t k to :: ts, g, s, h, a => by
    simp only [Into.allTo, Bool.and_eq_true, beq_iff_eq] at a
    obtain ⟨rfl, a⟩ := a
    simp only [Into.checkAll, clear_append] at h
    obtain ⟨x, y⟩ := items_only S es ts (fun e m => g e (by simp [m])) s.2 h.2 a
    have g := g e (by simp)
    have k := h.1
    simp only [Into.check, clear_append] at k
    exact ⟨holds_map (holds_both (fit_only S g s.1 h.1) x) fun ⟨_, _⟩ ⟨a, b⟩ => by simp only at a b; rw [a, b],
      holds_map (holds_both (g.src _ t s.1 k.1) y) fun ⟨_, _⟩ ⟨a, b⟩ => by simp only at a b; rw [a, b]; rfl⟩

theorem fixed_array (S : Sight f c d) {l : Syntax.Loc} {es : List Syntax.Expr} (n : Judge.numberedNode l) (g : ∀ e ∈ es, Fixed f c d e) : Fixed f c d (.array l es) := by
  have inv {want : Option Ty} {t : Expr} (s : Of f d (.array l es) t) (k : Clear (t.check d want)) : ∃ ts ty u, t = .array (.node (l.id - d.root)) ts ty ∧ elementOf ty = some u ∧
      (Holds (· = ts) (J.all ((Judge.terms f c es).map fun (at_, p) => Judge.fit c at_ u p)) ∧ Holds (· = Into.srcs ts) (J.all ((Judge.terms f c es).map (·.2.src ())))) ∧
      As d (.builtin .bareArray) (.array (Into.srcs ts)) ty want := by
    obtain ⟨h, s'⟩ := form (by rw [links]) s (by simp)
    cases t <;> simp only [kind, reduceCtorEq, exists_const, or_self] at h
    rename_i loc ts ty
    obtain rfl := placed_only (s'.2.2.1 rfl rfl).symm (by simpa [Judge.numberedNode] using n)
    simp only [Expr.check, clear_append, ne_eq, String.reduceEq, not_false_eq_true, clear_need, Option.any_eq_true] at k
    obtain ⟨⟨k1, u, e, a⟩, b⟩ := k
    refine ⟨ts, ty, u, rfl, e, items_only S es ts g s'.2.2.2 k1 a, ?_⟩
    cases want <;> simpa [As, Ctx.built, Expr.src] using b
  constructor
  · intro want want' t s k w
    obtain ⟨ts, ty, u, rfl, e, ⟨a, b⟩, ty'⟩ := inv s k
    obtain rfl : want' = want := w.resolve_right (by simp [fresh])
    rw [Judge.term]
    show Holds _ (Judge.array c l.id (Judge.terms f c es) want')
    have b : Holds (· = Types.Src.array (Into.srcs ts)) (Judge.sources (Judge.terms f c es)) := holds_map b fun _ e => by rw [e]
    refine holds_bind (literal_type S (src := fun _ => Judge.sources (Judge.terms f c es)) b ty' e) fun _ e' => ?_
    subst e'
    exact holds_map a fun _ e => by rw [e, at_same S]; exact ⟨rfl, rfl⟩
  · intro want t s k
    obtain ⟨ts, ty, u, rfl, e, ⟨a, b⟩, _⟩ := inv s k
    rw [Judge.term]
    exact holds_map b fun _ e => by rw [e]; rfl

/-- §1.4.2b The entries of a dictionary, whose keys and values are fixed. -/
def EntriesFixed (f : Fill) (c d : Ctx) : List Syntax.DictEntry → Prop
  | [] => True
  | .entry l k v :: es => Judge.numberedNode l ∧ Fixed f c d k ∧ Fixed f c d v ∧ EntriesFixed f c d es
  | .named l _ v :: es => Judge.numberedNode l ∧ Fixed f c d v ∧ EntriesFixed f c d es
  | .missing _ :: _ => False

theorem pair_srcs {x y : Types.Src} {xs ys k v : List Types.Src} (hk : k = x :: xs) (hv : v = y :: ys) (p : (Types.Src × Types.Src) × List (Types.Src × Types.Src))
    (h : p.1 = (x, y) ∧ p.2.map (·.1) = xs ∧ p.2.map (·.2) = ys) : (p.1 :: p.2).map (·.1) = k ∧ (p.1 :: p.2).map (·.2) = v := by
  subst hk hv; rw [h.1]; simp [h.2.1, h.2.2]

theorem entries_only (S : Sight f c d) {k v : Ty} : ∀ (es : List Syntax.DictEntry) (ts : List Entry), EntriesFixed f c d es → Sames (entryNodes f.text es) (Entry.nodes d.P.text d.root ts) →
    Clear (Entry.checkAll d ts) → Entry.allTo k v ts → Holds (· = ts) (J.all ((Judge.entryTerms f c es).map (·.into c k v)))
      ∧ Holds (fun ps => ps.map (·.1) = (Entry.srcs ts).1 ∧ ps.map (·.2) = (Entry.srcs ts).2) (J.all ((Judge.entryTerms f c es).map (·.srcs)))
  | [], [], _, _, _, _ => ⟨rfl, rfl, rfl⟩
  | [], t :: _, _, s, _, _ => by cases t <;> exact s.elim
  | .missing _ :: _, _, g, _, _, _ => g.elim
  | .entry .. :: _, [], _, s, _, _ | .named .. :: _, [], _, s, _, _ => s.elim
  | .entry l ek ev :: es, t :: ts, ⟨n, gk, gv, g⟩, s, h, a => by
    cases t with
    | named => have := same_made s.1 ▸ s.1; simp [Same, Node.of] at this
    | pair loc tk tv =>
      have s1 := s.1
      rw [same_made s1] at s1
      obtain ⟨tk, kk, k'⟩ := tk
      obtain ⟨tv, kv, v'⟩ := tv
      simp only [Entry.allTo, Bool.and_eq_true, beq_iff_eq] at a
      obtain ⟨⟨rfl, rfl⟩, a⟩ := a
      simp only [Entry.checkAll, clear_append] at h
      obtain ⟨⟨h1, h2⟩, h⟩ := h
      obtain ⟨x, y⟩ := entries_only S es ts g s.2 h a
      obtain rfl := placed_only (s1.2.2.1 rfl rfl).symm (by simpa [Judge.numberedNode] using n)
      have k1 := h1
      have k2 := h2
      simp only [Into.check, clear_append] at k1 k2
      exact ⟨holds_map (holds_both (P := (· = .pair (.node (l.id - d.root)) (.mk tk kk k') (.mk tv kv v')))
          (holds_map (holds_both (fit_only S gk s1.2.2.2.1 h1) (fit_only S gv s1.2.2.2.2.1 h2)) fun ⟨_, _⟩ ⟨a, b⟩ => by simp only at a b; rw [a, b, at_same S]) x)
            fun ⟨_, _⟩ ⟨a, b⟩ => by simp only at a b; rw [a, b],
        holds_map (holds_both (holds_pair (gk.src _ tk s1.2.2.2.1 k1.1) (gv.src _ tv s1.2.2.2.2.1 k2.1)) y) (pair_srcs rfl rfl)⟩
  | .named l key ev :: es, t :: ts, ⟨n, gv, g⟩, s, h, a => by
    cases t with
    | pair => have := same_made s.1 ▸ s.1; simp [Same, Node.of] at this
    | named loc key' kind k' tv =>
      have s1 := s.1
      rw [same_made s1] at s1
      obtain ⟨tv, kv, v'⟩ := tv
      obtain rfl : key = key' := by simpa using s1.2.1
      simp only [Entry.allTo, Bool.and_eq_true, beq_iff_eq] at a
      obtain ⟨⟨rfl, rfl⟩, a⟩ := a
      simp only [Entry.checkAll, clear_append, ne_eq, String.reduceEq, not_false_eq_true, clear_need, beq_iff_eq] at h
      obtain ⟨⟨h1, h2⟩, h⟩ := h
      obtain ⟨x, y⟩ := entries_only S es ts g s.2 h a
      obtain rfl := placed_only (s1.2.2.1 rfl rfl).symm (by simpa [Judge.numberedNode] using n)
      have k1 := h1
      simp only [Into.check, clear_append] at k1
      refine ⟨holds_map (holds_both (P := (· = .named (.node (l.id - d.root)) key kind k' (.mk tv kv v'))) ?_ x) fun ⟨_, _⟩ ⟨a, b⟩ => by simp only at a b; rw [a, b],
        holds_map (holds_both (holds_map (Q := (· = (Types.Src.val {} (.builtin .string), tv.src))) (gv.src _ tv s1.2.2.2.1 k1.1) fun _ e => by rw [e]) y)
          (pair_srcs rfl rfl)⟩
      simp only [Judge.EntryTerm.into, S.hier, h2]
      exact holds_map (fit_only S gv s1.2.2.2.1 h1) fun _ e => by rw [e, at_same S]

theorem fixed_dict (S : Sight f c d) {l : Syntax.Loc} {es : List Syntax.DictEntry} (n : Judge.numberedNode l) (g : EntriesFixed f c d es) : Fixed f c d (.dict l es) := by
  have inv {want : Option Ty} {t : Expr} (s : Of f d (.dict l es) t) (k : Clear (t.check d want)) : ∃ ts ty u v, t = .dict (.node (l.id - d.root)) ts ty ∧ entryOf ty = some (u, v) ∧
      (Holds (· = ts) (J.all ((Judge.entryTerms f c es).map (·.into c u v))) ∧ Holds (· = Types.Src.dict (Entry.srcs ts).1 (Entry.srcs ts).2) (Judge.entrySources (Judge.entryTerms f c es))) ∧
      As d (.builtin .bareDict) (.dict (Entry.srcs ts).1 (Entry.srcs ts).2) ty want := by
    obtain ⟨h, s'⟩ := form (by rw [links]) s (by simp)
    cases t <;> simp only [kind, reduceCtorEq, exists_const, or_self] at h
    rename_i loc ts ty
    obtain rfl := placed_only (s'.2.2.1 rfl rfl).symm (by simpa [Judge.numberedNode] using n)
    simp only [Expr.check, clear_append, ne_eq, String.reduceEq, not_false_eq_true, clear_need, Option.any_eq_true] at k
    obtain ⟨⟨k1, ⟨u, v⟩, e, a⟩, b⟩ := k
    obtain ⟨x, y⟩ := entries_only S es ts g s'.2.2.2 k1 a
    refine ⟨ts, ty, u, v, rfl, e, ⟨x, holds_map y fun _ ⟨a, b⟩ => by rw [a, b]⟩, ?_⟩
    cases want <;> simpa [As, Ctx.built, Expr.src] using b
  constructor
  · intro want want' t s k w
    obtain ⟨ts, ty, u, v, rfl, e, ⟨a, b⟩, ty'⟩ := inv s k
    obtain rfl : want' = want := w.resolve_right (by simp [fresh])
    rw [Judge.term]
    show Holds _ (Judge.dict c l.id (Judge.entryTerms f c es) want')
    refine holds_bind (literal_type S (src := fun _ => Judge.entrySources (Judge.entryTerms f c es)) b ty' e) fun _ e' => ?_
    subst e'
    exact holds_map a fun _ e => by rw [e, at_same S]; exact ⟨rfl, rfl⟩
  · intro want t s k
    obtain ⟨ts, ty, u, v, rfl, e, ⟨a, b⟩, _⟩ := inv s k
    rw [Judge.term]
    exact b

end Meaning.Proof
