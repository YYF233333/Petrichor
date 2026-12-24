/-
The three sentences together, for an expression and for a body: an answer is a tree of the source that the verifier takes, it is the only
one, and where the functions refuse the source there is none.
-/
import Meaning.Proof.Body
import Meaning.Proof.Only

namespace Meaning.Proof
open Types (Ty NameId DeclId)

/-- `ok` is what the verifier takes. -/
def Sound {α : Type} (ok : α → Prop) (j : J α) : Prop :=
  match j with
  | .is a => ok a ∧ ∀ b, ok b → b = a
  | .refused .. => ∀ b, ¬ ok b
  | .unsettled .. => True

theorem sound {α : Type} {ok : α → Prop} {j : J α} (legal : Gives ok j) (only : ∀ b, ok b → Gives (· = b) j) (none : ∀ b, ok b → Holds (fun _ => True) j) : Sound ok j := by
  cases j with
  | is a => exact ⟨legal a rfl, fun b h => (only b h a rfl).symm⟩
  | refused => exact fun b h => none b h
  | unsettled => trivial

/-- What the source and the program are taken to be. `Grammar.read` and `Judge.fill` make them so. -/
structure Given (f : Fill) (c : Ctx) : Prop where
  agree : Agree f c c
  whole : c.P.isWhole
  own : Own c

variable {f : Fill} {c : Ctx}

theorem holds_any {α : Type} {Q : α → Prop} {j : J α} (h : Holds Q j) : Holds (fun _ => True) j := by cases j <;> first | trivial | exact h

/-- An expression where `want` is asked for, or nothing. -/
theorem expression_sound (G : Given f c) {e : Syntax.Expr} (small : Small e) (clean : Clean f.text e) (numbered : Numbered e) {want : Option Ty} (pw : want.all plain) :
    Sound (fun t => Same (exprNode f.text e) (.chain 0 (t.links c.P.text c.root)) ∧ t.check c want = []) ((Judge.term f c e).build want) :=
  sound (fun u h => let t := legal G.agree.said G.own e small clean want u h; ⟨t.1, t.2 want (.inl rfl)⟩)
    (fun t h => only G.agree.said G.whole G.own G.agree.listed e small numbered want want t h.1 h.2 (.inl rfl))
    (fun t h => holds_any (good G.agree e small want want t pw h.1 h.2 (.inl rfl)))

theorem literal_sound (G : Given f c) {l : Syntax.Loc} {v : Syntax.Literal} (clean : Clean f.text (.literal l v)) (numbered : l.id ≠ 0xFFFFFFFF) {want : Option Ty} (pw : want.all plain) :
    Sound (fun t => Same (exprNode f.text (.literal l v)) (.chain 0 (t.links c.P.text c.root)) ∧ t.check c want = []) (Judge.literal c l.id v want) :=
  expression_sound G (e := .literal l v) trivial clean numbered pw

/-! ## Statements -/

def CleanStmt (text : NameId → String) : Syntax.Stmt → Prop
  | .expr l e | .return_ l (some e) => l.damaged = false ∧ l.id ≠ 0xFFFFFFFF ∧ Clean text e ∧ Numbered e
  | .return_ l none | .pass l => l.damaged = false ∧ l.id ≠ 0xFFFFFFFF
  | _ => True

/-- What the verifier takes for a statement. -/
def TakenStmt (f : Fill) (c : Ctx) (s : Syntax.Stmt) (t : Stmt) : Prop := Same (stmtNode f.text s) (t.node c.P.text c.root) ∧ (t.check c).1 = []

theorem give_none (l : Syntax.Loc) (h : c.ret = .void) : Judge.give c l.id none = .is (.ret (Judge.at_ c l.id) none) := by simp [Judge.give, h]

theorem legal_statement (G : Given f c) : ∀ s : Syntax.Stmt, SmallStmt s → CleanStmt f.text s → Gives (fun x => x.2 = c ∧ TakenStmt f c s x.1) (Judge.statement f c s)
  | .pass l, _, h => gives_is ⟨rfl, by rw [stmtNode, made_whole h.1]; simp only [Stmt.node, placed_at]; exact ⟨rfl, rfl, fun _ _ => rfl, trivial⟩, rfl⟩
  | .expr l e, small, h => gives_map (legal G.agree.said G.own e small h.2.2.1 none) fun u t =>
      ⟨rfl, by rw [stmtNode, made_whole h.1]; simp only [Stmt.node, placed_at]; exact ⟨rfl, rfl, fun _ _ => rfl, t.1, trivial⟩, t.2 none (.inl rfl)⟩
  | .return_ l none, _, h => by
    refine gives_map (P := TakenStmt f c (.return_ l none)) ?_ fun _ t => ⟨rfl, t⟩
    simp only [Option.map_none, Judge.give]
    split
    · rename_i v
      exact gives_is ⟨by rw [stmtNode, made_whole h.1]; simp only [Stmt.node, placed_at]; exact ⟨rfl, rfl, fun _ _ => rfl, trivial⟩, by simpa [Stmt.check] using v⟩
    · nofun
  | .return_ l (some e), small, h => by
    refine gives_map (P := TakenStmt f c (.return_ l (some e))) ?_ fun _ t => ⟨rfl, t⟩
    have node (u : Expr) (k to) (s : Same (exprNode f.text e) (.chain 0 (u.links c.P.text c.root))) :
        Same (stmtNode f.text (.return_ l (some e))) (Stmt.node c.P.text c.root (.ret (Judge.at_ c l.id) (some (.mk u k to)))) := by
      rw [stmtNode, made_whole h.1]; simp only [Stmt.node, placed_at]; exact ⟨rfl, rfl, fun _ _ => rfl, s, trivial⟩
    have g := legal G.agree.said G.own e small h.2.2.1
    simp only [Option.map_some, Judge.give, Judge.numbered]
    split
    · rename_i v
      refine gives_bind (g none) fun u t => ?_
      split
      · rename_i k
        exact gives_is ⟨node _ _ _ t.1, by simp only [Stmt.check, v, ite_true, t.2 none (.inl rfl), List.nil_append, need_nil]; simpa using k⟩
      · nofun
    · rename_i v
      refine gives_map (P := fun x => ∃ u k, x = .mk u k c.ret ∧ Taken' c (some c.ret) (exprNode f.text e) u ∧ Types.conv c.H [] {} u.ty c.ret = some k)
        (gives_bind (g (some c.ret)) fun u t => ?_) ?_
      · unfold Judge.into
        split
        · rename_i k; exact gives_is ⟨u, _, rfl, t, k⟩
        · nofun
      · rintro _ ⟨u, k, rfl, t, e'⟩
        exact ⟨node _ _ _ t.1, by simp [Stmt.check, v, Into.check, t.2 (some c.ret) (.inl rfl), e', Into.to]⟩

theorem only_statement (G : Given f c) : ∀ (s : Syntax.Stmt) (t : Stmt), SmallStmt s → CleanStmt f.text s → TakenStmt f c s t → Gives (·.1 = t) (Judge.statement f c s)
  | .pass l, t, _, h, ⟨s, k⟩ => by
    rw [stmtNode, made_whole h.1] at s
    cases t <;> first | (have := s.2.1; simp only [reduceCtorEq] at this; done) | skip
    obtain rfl := placed_only (s.2.2.1 rfl rfl).symm h.2
    exact gives_is rfl
  | .expr l e, t, small, h, ⟨s, k⟩ => by
    rw [stmtNode, made_whole h.1] at s
    cases t <;> first | (have := s.2.1; simp only [reduceCtorEq] at this; done) | skip
    obtain rfl := placed_only (s.2.2.1 rfl rfl).symm h.2.1
    exact gives_map (only G.agree.said G.whole G.own G.agree.listed e small h.2.2.2 none none _ s.2.2.2.1 k (.inl rfl)) fun _ e => by simp only at e ⊢; rw [e]; rfl
  | .return_ l none, t, _, h, ⟨s, k⟩ => by
    rw [stmtNode, made_whole h.1] at s
    cases t <;> first | (have := s.2.1; simp only [reduceCtorEq] at this; done) | skip
    rename_i u
    obtain rfl := placed_only (s.2.2.1 rfl rfl).symm h.2
    cases u with
    | some => exact s.2.2.2.elim
    | none =>
      simp only [Stmt.check, need_nil, beq_iff_eq] at k
      simp only [Judge.statement, Option.map_none, give_none l k]
      exact gives_is rfl
  | .return_ l (some e), t, small, h, ⟨s, k⟩ => by
    rw [stmtNode, made_whole h.1] at s
    cases t <;> first | (have := s.2.1; simp only [reduceCtorEq] at this; done) | skip
    rename_i u
    obtain rfl := placed_only (s.2.2.1 rfl rfl).symm h.2.1
    cases u with
    | none => exact s.2.2.2.elim
    | some u =>
      obtain ⟨u, kd, to⟩ := u
      have s' : Same (exprNode f.text e) (.chain 0 (u.links c.P.text c.root)) := s.2.2.2.1
      clear s
      have g := only G.agree.said G.whole G.own G.agree.listed e small h.2.2.2
      refine gives_map (P := (· = .ret (.node (l.id - c.root)) (some (.mk u kd to)))) ?_ fun _ e => e
      simp only [Option.map_some, Judge.give, Judge.numbered]
      simp only [Stmt.check] at k
      split at k
      · rename_i v
        simp only [v, ite_true]
        simp only [List.append_eq_nil_iff, need_nil, Bool.and_eq_true, beq_iff_eq] at k
        obtain ⟨k, ⟨⟨kn, x⟩, rfl⟩, rfl⟩ := k
        refine gives_bind (g none none u s' k (.inl rfl)) fun w e => ?_
        subst e
        simp only [kn, x, beq_self_eq_true, Bool.and_self, ite_true]
        exact gives_is rfl
      · rename_i v
        simp only [v]
        simp only [Into.check, List.append_eq_nil_iff, need_nil, beq_iff_eq, Into.to] at k
        obtain ⟨⟨a, b⟩, rfl⟩ := k
        refine gives_map (P := (· = .mk u kd c.ret)) (gives_bind (g (some c.ret) (some c.ret) u s' a (.inl rfl)) fun w e => ?_) fun _ e => by rw [e]; rfl
        subst e
        simp only [Judge.into, b]
        exact gives_is rfl

/-- What the verifier takes for a body. -/
def TakenBody (f : Fill) (c : Ctx) (ss : List Syntax.Stmt) (ts : List Stmt) : Prop :=
  Sames (ss.map (stmtNode f.text)) (ts.map (Stmt.node c.P.text c.root)) ∧ checkBody c ts = []

/-- The statements of the slice of this proof leave what the code sees as it is. -/
theorem same_sight (A : AgreeBody f c c) {s : Syntax.Stmt} {t : Stmt} (small : SmallStmt s) (h : TakenStmt f c s t) : (t.check c).2 = c := (statement_fit A s t small h.1 h.2).1

theorem legal_body (G : Given f c) (A : AgreeBody f c c) : ∀ ss : List Syntax.Stmt, (∀ s ∈ ss, SmallStmt s ∧ CleanStmt f.text s) → Gives (TakenBody f c ss) (Judge.body f c ss)
  | [], _ => gives_is ⟨trivial, rfl⟩
  | s :: ss, h => gives_bind (legal_statement G s (h s (by simp)).1 (h s (by simp)).2) fun ⟨t, c'⟩ ⟨e, k⟩ => by
      simp only at e k
      rw [e]
      exact gives_map (legal_body G A ss fun s m => h s (by simp [m])) fun ts b =>
        ⟨⟨k.1, b.1⟩, by simp only [checkBody, k.2, same_sight A (h s (by simp)).1 k, b.2, List.append_nil]⟩

theorem only_body (G : Given f c) (A : AgreeBody f c c) : ∀ (ss : List Syntax.Stmt) (ts : List Stmt), (∀ s ∈ ss, SmallStmt s ∧ CleanStmt f.text s) → TakenBody f c ss ts →
    Gives (· = ts) (Judge.body f c ss)
  | [], [], _, _ => gives_is rfl
  | [], _ :: _, _, h => h.1.elim
  | _ :: _, [], _, h => h.1.elim
  | s :: ss, t :: ts, h, ⟨a, k⟩ => by
    simp only [checkBody, List.append_eq_nil_iff] at k
    have hs := h s (by simp)
    have t1 : TakenStmt f c s t := ⟨a.1, k.1⟩
    rw [same_sight A hs.1 t1] at k
    refine fun v e => ?_
    unfold Judge.body at e
    cases x : Judge.statement f c s with
    | refused | unsettled => rw [x] at e; cases e
    | is y =>
      rw [x] at e
      have y1 := only_statement G s t hs.1 hs.2 t1 y x
      have y2 := (legal_statement G s hs.1 hs.2 y x).1
      obtain ⟨y, c'⟩ := y
      simp only at y1 y2
      subst y1
      rw [y2] at e
      cases z : Judge.body f c ss with
      | refused | unsettled => simp only [J.bind, z, J.map] at e; cases e
      | is us =>
        simp only [J.bind, z, J.map] at e
        cases e
        rw [only_body G A ss ts (fun s m => h s (by simp [m])) ⟨a.2, k.2⟩ us z]

/-- A body of expressions and `return`. -/
theorem body_sound (G : Given f c) (A : AgreeBody f c c) {ss : List Syntax.Stmt} (h : ∀ s ∈ ss, SmallStmt s ∧ CleanStmt f.text s) : Sound (TakenBody f c ss) (Judge.body f c ss) :=
  sound (legal_body G A ss h) (fun ts t => only_body G A ss ts h t) (fun ts t => holds_any (body_fit A ss ts (fun s m => (h s m).1) t.1 t.2))

end Meaning.Proof
