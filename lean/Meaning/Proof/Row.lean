/-
The same as `Meaning.Proof.Expr` for a row of operators.
-/
import Meaning.Proof.Expr

namespace Meaning.Proof
open Types (Ty NameId DeclId)
open SyntaxKinds (BinaryOp UnaryOp)

variable {f : Fill} {c d : Ctx}

/-! ## Two operands -/

/-- §3.2.1b §3.2.1c What `e` is built for beside the operand `o`, if it is a new array or dictionary and `o` is none. -/
def beside (e o : Expr) : Option Ty := if fresh e && !fresh o then some o.ty.peel.2 else none

/-- §3.5.1a §3.5.1e2 The operators for which the function answers nothing before it looks at the operands. -/
def Early (op : BinaryOp) (l r : Expr) : Prop := op = .in_ ∨ op = .notIn ∨ (op = .equal ∨ op = .notEqual) ∧ (none' l ∨ none' r)

/-- What a tree of two operands without a breach has. The slice has no rule for the first kind (`operatorBeyond`), and the function no answer. -/
def Joined (d : Ctx) (op : BinaryOp) (l r t : Expr) : Prop :=
  (Early op l r ∨ op = .modulo ∧ l.ty.isText ∧ fresh l = false)
  ∨ (∃ loc j s k u ty, t = .binary loc op (.mk l j s) (.mk r k u) ty ∧ Types.conv d.H [] {} l.ty s = some j ∧ Types.conv d.H [] {} r.ty u = some k
    ∧ row d.H op l.ty r.ty = some (s, u, ty))
  ∨ ∃ loc isOr, t = .logic loc isOr l r ∧ op = (if isOr then .or else .and) ∧ l.ty = .builtin .bool ∧ r.ty = .builtin .bool ∧ fresh l = false ∧ (l.tests = false → fresh r = false)

theorem is_none {e : Expr} {j : Types.ConvKind} {s : Ty} : (Into.mk e j s).isNone = true ↔ none' e := by
  cases e <;> try (simp [Into.isNone, none']; done)
  rename_i v _
  cases v <;> simp [Into.isNone, none']

theorem is_new {e : Expr} {j : Types.ConvKind} {s : Ty} : (Into.mk e j s).isNew = fresh e := by cases e <;> rfl

theorem binary_only (S : Sight f c d) {id i : UInt32} {op : BinaryOp} {l r t : Expr} (j : Joined d op l r t) (o : t.loc = .operator (id - d.root) i)
    (tl : l.tests = false) (tr : r.tests = false) (n : ¬ Early op l r) :
    Holds (fun u => u = t ∧ t.tests = false) (Judge.binary c id i op l r) := by
  unfold Judge.binary
  simp only [S.root, S.hier]
  rcases j with j | ⟨loc, j, s, k, u, ty, rfl, hj, hk, hr⟩ | ⟨loc, isOr, rfl, e, x, y, _⟩
  · rcases j with j | ⟨rfl, j, _⟩
    · exact absurd j n
    · simp only [beq_self_eq_true, j, Bool.and_self, ite_true]; trivial
  · simp only [Expr.loc] at o
    subst o
    split
    · trivial
    · trivial
    · simp [row] at hr
    · simp [row] at hr
    · split
      · trivial
      · rw [hr]; simp only [hj, hk]
        refine ⟨rfl, ?_⟩
        simp only [Expr.tests, Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        by_cases x : op = .equal ∨ op = .notEqual
        · exact .inr ⟨Bool.eq_false_iff.mpr fun z => n (.inr (.inr ⟨x, .inl (is_none.mp z)⟩)), Bool.eq_false_iff.mpr fun z => n (.inr (.inr ⟨x, .inr (is_none.mp z)⟩))⟩
        · exact .inl (not_or.mp x)
  · simp only [Expr.loc] at o
    subst o
    cases isOr <;> simp at e <;> subst e <;> simp only [x, y, beq_self_eq_true, Bool.and_self, ite_true] <;>
      exact ⟨rfl, by simp [Expr.tests, tl, tr]⟩

/-- The two operands are settled one after the other or both at once. In each way the function refuses nothing here. -/
theorem operands_only (S : Sight f c d) {id i : UInt32} {op : BinaryOp} {L R : Term} {l r t : Expr} (nl : L.new = fresh l) (nr : R.new = fresh r)
    (vl : L.none = true ↔ none' l) (vr : R.none = true ↔ none' r)
    (gl : ¬ none' l → ¬ Early op l r → Holds (fun u => u = l ∧ l.tests = false) (L.build (beside l r)))
    (gr : ¬ none' r → ¬ Early op l r → (op = .and ∨ op = .or → l.tests = false) → ¬ (op = .modulo ∧ l.ty.isText ∧ fresh l = false) → Holds (fun u => u = r ∧ r.tests = false) (R.build (beside r l)))
    (j : Joined d op l r t) (o : t.loc = .operator (id - d.root) i)
    (bl : none' l → Early op l r) (br : none' r → (op = .and ∨ op = .or → l.tests = false) → Early op l r ∨ op = .modulo ∧ l.ty.isText ∧ fresh l = false) :
    Holds (fun u => u = t ∧ t.tests = false) (Judge.operands c id i op L R) := by
  unfold Judge.operands
  simp only [nl, nr]
  split
  · trivial
  rename_i n1
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at n1
  split
  · trivial
  rename_i n2
  have n : ¬ Early op l r := by
    rintro (x | x | ⟨a, b⟩)
    · exact n1.1 x
    · exact n1.2 x
    · exact n2 (by simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]; exact ⟨a, b.imp vl.mpr vr.mpr⟩)
  split
  · rename_i o'
    simp only [Bool.and_eq_true, Bool.or_eq_true] at o'
    -- No tree has `None` there without a breach.
    rcases o'.2 with x | x
    · exact n (bl (vl.mp x))
    · rcases br (vr.mp x) (by rintro (rfl | rfl) <;> simp [isOrder] at o') with x | ⟨rfl, _⟩
      · exact n x
      · simp [isOrder] at o'
  have gl := gl (fun x => n (bl x)) n
  have gr (z : op = .and ∨ op = .or → l.tests = false) (m : ¬ (op = .modulo ∧ l.ty.isText ∧ fresh l = false)) := gr (fun x => (br x z).elim n m) n z m
  have done {a b : Expr} (x : a = l ∧ l.tests = false) (y : b = r ∧ r.tests = false) : Holds (fun u => u = t ∧ t.tests = false) (Judge.binary c id i op a b) := by
    obtain ⟨rfl, tl⟩ := x; obtain ⟨rfl, tr⟩ := y; exact binary_only S j o tl tr n
  -- `and` and `or` take no array or dictionary.
  have plain (x : op = .and ∨ op = .or) : fresh l = false ∧ (l.tests = false → fresh r = false) := by
    rcases j with j | ⟨_, _, _, _, _, _, rfl, _, _, hr⟩ | ⟨_, _, rfl, _, _, _, a, b⟩
    · rcases j with j | ⟨rfl, _⟩
      · exact absurd j n
      · simp at x
    · rcases x with rfl | rfl <;> simp [row] at hr
    · exact ⟨a, b⟩
  split
  · rename_i n3
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true'] at n3
    have fl : fresh l = false := n3.elim (fun x => (plain x).1) (·.2)
    rw [show beside l r = none by simp [beside, fl]] at gl
    refine holds_bind gl fun a x => ?_
    obtain ⟨rfl, tl⟩ := x
    split
    · trivial
    · rename_i m
      have m : ¬ (op = .modulo ∧ a.ty.isText ∧ fresh a = false) := fun x => m (by simp [x.1, x.2.1])
      have gr := gr (fun _ => tl) m
      rw [show beside r a = (if op == .modulo && fresh r then some a.ty.peel.2 else none) by
        rcases n3 with x | x
        · simp [beside, (plain x).2 tl]
        · simp [beside, x.1, fl]] at gr
      exact holds_bind gr fun b y => done ⟨rfl, tl⟩ y
  · rename_i n3
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true', not_or, not_and, Bool.not_eq_false] at n3
    have m : ¬ (op = .modulo ∧ l.ty.isText ∧ fresh l = false) := fun x => by have := n3.2 x.1; rw [x.2.2] at this; cases this
    have z : op = .and ∨ op = .or → l.tests = false := fun x => (x.elim n3.1.1 n3.1.2).elim
    have gr := gr z m
    cases a : fresh l <;> cases b : fresh r <;> simp only [beside, a, b, Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, ite_true, ite_false, Bool.false_eq_true] at gl gr ⊢
    · exact holds_bind (holds_both gl gr) fun _ x => done x.1 x.2
    · exact holds_bind gl fun _ x => holds_bind (by rw [x.1]; exact gr) fun _ y => done x y
    · exact holds_bind gr fun _ y => holds_bind (by rw [y.1]; exact gl) fun _ x => done x y
    · exact holds_bind (holds_both gl gr) fun _ x => done x.1 x.2

/-! ## A row of operators -/

/-- A tree that is a row of operators, by its last one. -/
theorem binary_node {root : UInt32} {loc : At} {op : BinaryOp} {l r : Node} {i : UInt32} {n : Bool} {ops : List BinaryOp} {ps : List Node}
    (h : binaryNode root loc op l r = .mk i n (.binary ops) ps) : n = true ∧ (∃ j : UInt32, loc = .operator (i - root) j ∧ j.toNat + 1 = ops.length) ∧
    ((ops = [op] ∧ ps = [l, r]) ∨ ∃ ops' ps', l = .mk i true (.binary ops') ps' ∧ ops = ops' ++ [op] ∧ ps = ps' ++ [r]) := by
  have back (id : UInt32) : root + id - root = id := by rw [UInt32.add_comm, UInt32.add_sub_cancel]
  unfold binaryNode at h
  split at h
  · split at h
    · rename_i a
      simp only [beq_iff_eq] at a
      split at h
      · rename_i b
        simp only [beq_iff_eq] at b
        simp only [Node.of, Node.mk.injEq, Says.binary.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact ⟨rfl, ⟨_, by rw [a, back], by simp [b]⟩, .inr ⟨_, _, rfl, rfl, rfl⟩⟩
      · simp [Node.of] at h
    · split at h
      · rename_i b
        simp only [beq_iff_eq] at b
        simp only [Node.of, Node.mk.injEq, Says.binary.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact ⟨rfl, ⟨0, by rw [b, back], rfl⟩, .inl ⟨rfl, rfl⟩⟩
      · simp [Node.of] at h
  · simp only [Node.of, Node.mk.injEq, Says.binary.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨rfl, ⟨0, by rw [back], rfl⟩, .inl ⟨rfl, rfl⟩⟩
  · simp [Node.of] at h

theorem none_plain {e : Expr} (n : none' e) : fresh e = false := by unfold none' at n; split at n <;> first | exact n.elim | rfl

theorem rule_names (op : BinaryOp) : operandsRule op ≠ "outside" := by cases op <;> simp [operandsRule]

/-- What the verifier has seen of the last operator of a row. -/
theorem row_inv {t : Expr} {i : UInt32} {n : Bool} {ops : List BinaryOp} {ps : List Node} {want : Option Ty}
    (h : Node.chain 0 (t.links d.P.text d.root) = .mk i n (.binary ops) ps) (k : Clear (t.check d want)) :
    n = true ∧ ∃ op l r, Joined d op l r t ∧ (∃ j : UInt32, t.loc = .operator (i - d.root) j ∧ j.toNat + 1 = ops.length) ∧
      (¬ none' l → (Early op l r → fresh l = false) → Clear (l.check d (beside l r))) ∧
      (¬ none' r → ¬ Early op l r → (op = .and ∨ op = .or → l.tests = false) → ¬ (op = .modulo ∧ l.ty.isText ∧ fresh l = false) → Clear (r.check d (beside r l))) ∧
      (none' l → Early op l r) ∧ (none' r → (op = .and ∨ op = .or → l.tests = false) → Early op l r ∨ op = .modulo ∧ l.ty.isText ∧ fresh l = false) ∧
      ((ops = [op] ∧ ps = [.chain 0 (l.links d.P.text d.root), .chain 0 (r.links d.P.text d.root)]) ∨
        ∃ ops' ps', Node.chain 0 (l.links d.P.text d.root) = .mk i true (.binary ops') ps' ∧ ops = ops' ++ [op] ∧ ps = ps' ++ [.chain 0 (r.links d.P.text d.root)]) := by
  obtain ⟨o, h'⟩ := link_of_node (t := t) (s := .binary ops) (by rw [h]; rfl) (by simp)
  rw [h] at o
  have no {e : Expr} (n : none' e) (w : Clear (e.check d none)) : False := by unfold none' at n; split at n <;> first | exact n | simp [Expr.check] at w
  cases t <;> simp only [kind, reduceCtorEq, exists_const, or_self] at h'
  case logic loc isOr l r =>
    simp only [Expr.links, List.cons.injEq, and_true] at o
    simp only [Expr.check, clear_append, ne_eq, String.reduceEq, not_false_eq_true, clear_need, Bool.and_eq_true, beq_iff_eq] at k
    obtain ⟨⟨k1, k2⟩, x, y⟩ := k
    obtain ⟨a, b, s⟩ := binary_node o
    have k2 (z : l.tests = false) : Clear (r.check d none) := by simpa only [z, Bool.false_eq_true, ite_false] using k2
    have fl : fresh l = false := not_fresh k1 (by rw [x]; rfl) (by rw [x]; rfl)
    have fr (z : l.tests = false) : fresh r = false := not_fresh (k2 z) (by rw [y]; rfl) (by rw [y]; rfl)
    have both : (if isOr then BinaryOp.or else .and) = .and ∨ (if isOr then BinaryOp.or else .and) = .or := by cases isOr <;> simp
    exact ⟨a, _, l, r, .inr (.inr ⟨loc, isOr, rfl, rfl, x, y, fl, fr⟩), b, fun _ _ => by simpa [beside, fl] using k1, fun _ _ z _ => by simpa [beside, fr (z both)] using k2 (z both),
      fun n => (no n k1).elim, fun n z => (no n (k2 (z both))).elim, s⟩
  case binary loc op l r ty =>
    obtain ⟨l, j, s⟩ := l
    obtain ⟨r, j', s'⟩ := r
    simp only [Expr.links, Into.node, List.cons.injEq, and_true] at o
    obtain ⟨a, b, shape⟩ := binary_node o
    simp only [Expr.check] at k
    split at k
    · rename_i y
      simp only [clear_append] at k
      have j0 : Early op l r ∨ op = .modulo ∧ l.ty.isText ∧ fresh l = false := by
        unfold operatorBeyond at y
        split at y
        · exact .inl (.inl rfl)
        · exact .inl (.inr (.inl rfl))
        · simp only [Bool.and_eq_true, Into.from_, is_new, Bool.not_eq_true'] at y; exact .inr ⟨rfl, y.2, y.1.1⟩
        · simp only [Bool.or_eq_true, is_none] at y; exact .inl (.inr (.inr ⟨.inl rfl, y⟩))
        · simp only [Bool.or_eq_true, is_none] at y; exact .inl (.inr (.inr ⟨.inr rfl, y⟩))
        · cases y
      refine ⟨a, op, l, r, .inl j0, b, fun m e => ?_, fun _ e _ u => (j0.elim e u).elim, fun n => ?_, fun _ _ => j0, shape⟩
      · have fl : fresh l = false := j0.elim e (·.2.2)
        have k := k.1.1
        unfold Into.checkLoose at k
        split at k <;> simp_all [none', fresh, beside]
      · rcases j0 with x | ⟨rfl, _⟩
        · exact x
        · simp [operatorBeyond, is_none.mpr n] at y
    · rename_i y
      split at k
      · simp at k
      simp only [clear_append, ne_eq, String.reduceEq, not_false_eq_true, clear_need, clear_need (rule_names op), is_new, Into.checkFor, beq_iff_eq, Into.from_, Into.to] at k
      obtain ⟨⟨⟨k1, a'⟩, k2, b2⟩, k⟩ := k
      have k1 : Clear (l.check d (beside l r)) := k1
      have k2 : Clear (r.check d (beside r l)) := k2
      exact ⟨a, op, l, r, .inr (.inl ⟨loc, j, s, j', s', ty, rfl, a', b2, k⟩), b, fun _ _ => k1, fun _ _ _ _ => k2, fun n => (no n (by simpa [beside, none_plain n] using k1)).elim,
        fun n _ => (no n (by simpa [beside, none_plain n] using k2)).elim, shape⟩

/-- One more operator behind a row. -/
theorem operators_snoc {id : UInt32} {op : BinaryOp} {r : Term} : ∀ (rest : List (BinaryOp × Term)) (i : Nat) (l : Term), rest ≠ [] →
    Judge.operators c id (.ofNat i) l (rest ++ [(op, r)]) = (Judge.operators c id (.ofNat i) l rest).bind fun e => Judge.operands c id (.ofNat (i + rest.length)) op (.settled e) r
  | [x], i, l, _ => by simp only [List.cons_append, List.nil_append, Judge.operators, List.length_singleton, UInt32.ofNat_add]; rfl
  | (o, x) :: y :: rest, i, l, _ => by
    simp only [List.cons_append, Judge.operators]
    cases Judge.operands c id (.ofNat i) o l x <;> simp only [J.bind]
    rename_i e
    have := operators_snoc (id := id) (op := op) (r := r) (y :: rest) (i + 1) (.settled e) (by simp)
    simp only [List.length_cons, show i + 1 + (rest.length + 1) = i + (rest.length + 1 + 1) by omega, UInt32.ofNat_add i 1] at this ⊢
    simpa [J.bind] using this

theorem sames_snoc {x y : Node} : ∀ {xs ys : List Node}, Sames (xs ++ [x]) (ys ++ [y]) → Sames xs ys ∧ Same x y
  | [], [], h => ⟨trivial, h.1⟩
  | _ :: _, _ :: _, h => ⟨⟨h.1, (sames_snoc h.2).1⟩, (sames_snoc h.2).2⟩
  | [], [_], h => h.2.elim
  | [], _ :: _ :: _, h => h.2.elim
  | [_], [], h => h.2.elim
  | _ :: _ :: _, [], h => h.2.elim

theorem operand_nodes (es : List (BinaryOp × Syntax.Expr)) : operandNodes f.text es = es.map (exprNode f.text ·.2) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [operandNodes, ih, List.map_cons]; rfl

theorem operand_terms (es : List (BinaryOp × Syntax.Expr)) : Judge.operandTerms f c es = es.map fun e => (e.1, Judge.term f c e.2) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [Judge.operandTerms, ih, List.map_cons]

/-- What a node says that is a new array or dictionary. -/
def isNew : Says → Bool
  | .array | .dict => true
  | _ => false

/-- What a node says that is `None`. -/
def isNone : Says → Bool
  | .literal .none | .literal .null => true
  | _ => false

theorem term_says (f : Fill) (c : Ctx) : ∀ (e : Syntax.Expr), Judge.covered e → ∀ t, Same (exprNode f.text e) t →
    (Judge.term f c e).new = isNew (says t) ∧ (Judge.term f c e).none = isNone (says t)
  | .name .., _, t, h | .unary .., _, t, h | .binary .., _, t, h | .array .., _, t, h | .dict .., _, t, h => by
    have := h.says.2; simp only [exprNode, links, Node.chain] at h this; rw [same_made h] at this; rw [this]; exact ⟨rfl, rfl⟩
  | .literal _ v, _, t, h => by
    have := h.says.2; simp only [exprNode, links, Node.chain] at h this; rw [same_made h] at this; rw [this]; cases v <;> exact ⟨rfl, rfl⟩
  | .paren l e, s, t, h => by rw [Judge.term]; exact term_says f c e s t (same_paren h).1
  | .postfix l (.name k n) [.call i as], _, t, h => by
    have := h.says.2
    simp only [exprNode, links, held, linkNodes, List.cons_append, List.nil_append] at this
    have own : (Judge.term f c (.postfix l (.name k n) [.call i as])).new = false ∧ (Judge.term f c (.postfix l (.name k n) [.call i as])).none = false := by
      simp only [Judge.term, Judge.chain]; split <;> exact ⟨rfl, rfl⟩
    rw [own.1, own.2]
    split at this <;> rw [this] <;> exact ⟨rfl, rfl⟩

/-- §3.2.1h The function takes a form for a new array or dictionary where the tree has one. -/
theorem new_of (c : Ctx) {e : Syntax.Expr} (s : Judge.covered e) {t : Expr} (h : Of f d e t) : (Judge.term f c e).new = fresh t := by
  rw [(term_says f c e s _ h).1]
  cases x : isNew (says (.chain 0 (t.links d.P.text d.root))) with
  | true =>
    unfold isNew at x
    split at x <;> first | (rename_i y; have := (link_of_node y (by simp)).2; cases t <;> simp [kind] at this <;> rfl) | cases x
  | false => cases t <;> first | rfl | cases x

/-- §3.2.1g1 The same for `None`. -/
theorem none_of (c : Ctx) {e : Syntax.Expr} (s : Judge.covered e) {t : Expr} (h : Of f d e t) : (Judge.term f c e).none = true ↔ none' t := by
  rw [(term_says f c e s _ h).2]
  constructor
  · intro x
    unfold isNone at x
    split at x <;> first | (rename_i y; have := (link_of_node y (by simp)).2; cases t <;> simp [kind] at this <;> subst this <;> trivial) | cases x
  · intro x
    unfold none' at x
    split at x <;> first | exact x.elim | rfl

theorem row_only (S : Sight f c d) {id : UInt32} {first : Syntax.Expr} (s0 : Judge.covered first) (g0 : Fixed f c d first) (n : Nat) :
    ∀ (rest : List (BinaryOp × Syntax.Expr)) (t : Expr) (want : Option Ty) (b : Bool) (ps : List Node), rest.length = n → rest.length < 2 ^ 32 → rest ≠ [] →
      (∀ x ∈ rest, Judge.covered x.2 ∧ Fixed f c d x.2) → Node.chain 0 (t.links d.P.text d.root) = .mk id b (.binary (rest.map (·.1))) ps →
      Sames (exprNode f.text first :: operandNodes f.text rest) ps → Clear (t.check d want) →
      Holds (fun u => u = t ∧ t.tests = false) (Judge.operators c id 0 (Judge.term f c first) (Judge.operandTerms f c rest)) := by
  induction n with
  | zero => intro rest _ _ _ _ h _ n; exact absurd (List.eq_nil_of_length_eq_zero h) n
  | succ n ih =>
    intro rest t want b ps len short ne good h s k
    obtain ⟨init, ⟨op, r⟩, rfl⟩ := (List.eq_nil_or_concat rest).resolve_left ne
    simp only [List.concat_eq_append] at *
    have ⟨sr, gr⟩ := good (op, r) (by simp)
    rw [operand_nodes, List.map_append, ← List.cons_append] at s
    obtain ⟨_, op', l, r', j, ⟨p, loc, place⟩, kl, kr, nl, nr, shape⟩ := row_inv h k
    have loc : t.loc = .operator (id - d.root) (.ofNat init.length) := by
      rw [loc]; congr 1
      apply UInt32.toNat_inj.mp
      simp only [List.length_append, List.length_singleton, List.length_map] at place short
      rw [show (UInt32.ofNat init.length).toNat = init.length by simp; omega]
      omega
    rw [operand_terms, List.map_append]
    rcases shape with ⟨o, rfl⟩ | ⟨ops, ps', e, o, rfl⟩
    · have len : init.length = 0 := by have := congrArg List.length o; simpa using this
      obtain rfl := List.eq_nil_of_length_eq_zero len
      simp only [List.map_nil, List.nil_append, List.map_cons, List.cons.injEq, and_true] at o ⊢
      subst o
      obtain ⟨s1, s2, _⟩ := s
      exact operands_only S (new_of c s0 s1) (new_of c sr s2) (none_of c s0 s1) (none_of c sr s2)
        (fun m e => g0.build _ _ l s1 (kl m fun x => (e x).elim) (.inl rfl)) (fun m e z u => gr.build _ _ r' s2 (kr m e z u) (.inl rfl)) j loc nl nr
    · simp only [List.map_append, List.map_cons, List.map_nil] at o ⊢
      obtain ⟨o1, o2⟩ := List.append_inj' o rfl
      subst o1
      simp only [List.cons.injEq, and_true] at o2
      subst o2
      obtain ⟨s1, s2⟩ := sames_snoc s
      -- What is a row is no `None`, and nothing that its place builds.
      have is := (link_of_node (t := l) (s := .binary (init.map (·.1))) (by rw [e]; rfl) (by simp)).2
      have row : ¬ none' l := by
        intro n
        unfold none' at n; split at n <;> first | exact n | simp [kind] at is
      have fl : fresh l = false := by cases l <;> first | rfl | simp [kind] at is
      have kl : Clear (l.check d none) := by simpa [beside, fl] using kl row fun _ => fl
      have ne : init ≠ [] := by
        rintro rfl
        obtain ⟨_, _, _, _, _, _, _, _, _, _, x⟩ := row_inv e kl
        rcases x with ⟨x, _⟩ | ⟨_, _, _, x, _⟩ <;> simp at x
      rw [show (0 : UInt32) = .ofNat 0 from rfl, operators_snoc _ _ _ (by simpa using ne)]
      have := ih init l none true ps' (by simpa using len) (by simp at short; omega) ne (fun x m => good x (by simp [m])) e (by rw [operand_nodes]; exact s1) kl
      rw [operand_terms] at this
      refine holds_bind this fun v ⟨fv, tv⟩ => ?_
      subst fv
      exact operands_only S fl.symm (new_of c sr s2) ⟨nofun, fun n => absurd n row⟩ (none_of c sr s2) (fun _ _ => ⟨rfl, tv⟩)
        (fun m e z u => gr.build _ _ r' s2 (kr m e z u) (.inl rfl)) j (by rw [loc]; simp) nl nr

theorem fixed_binary (S : Sight f c d) {l : Syntax.Loc} {e : Syntax.Expr} {es : List (BinaryOp × Syntax.Expr)} (len : es.length < 2 ^ 32) (s0 : Judge.covered e) (g0 : Fixed f c d e)
    (g : ∀ x ∈ es, Judge.covered x.2 ∧ Fixed f c d x.2) : Fixed f c d (.binary l e es) := by
  refine fixed_valued (b := fun _ => Judge.operators c l.id 0 (Judge.term f c e) (Judge.operandTerms f c es)) (by rw [Judge.term]; rfl) (fun _ => by rw [Judge.term]; rfl)
    (fun want t s k => ?_) (no_place (by rw [links]) (by simp) (by simp) (by simp) (by simp))
  obtain ⟨_, s⟩ := form (by rw [links]) s (by simp)
  cases x : Node.chain 0 (t.links d.P.text d.root) with | mk i b o ps =>
  rw [x] at s
  obtain ⟨_, rfl, i', s⟩ := s
  obtain ⟨rfl, _, _, _, _, _, _, _, _, _, y⟩ := row_inv x k
  obtain rfl := i' rfl rfl
  have ne : es ≠ [] := by
    rintro rfl
    rcases y with ⟨y, _⟩ | ⟨_, _, _, y, _⟩ <;> simp at y
  exact row_only S s0 g0 _ es t want true ps rfl len ne g x s k

end Meaning.Proof
