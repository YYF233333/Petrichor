/-
Where the function for an expression answers, every reading that the verifier takes has the same type, and where it refuses, there is
none: for literals, parentheses, operators and calls of a function of the class by its bare name.

`c` is what the function sees and `d` what the code sees in some reading, which can number names and classes in its own way.
-/
import Meaning.Judge.Body
import Meaning.Proof.Plain
import Meaning.Proof.Same

namespace Meaning.Proof
open Types (Ty NameId DeclId)
open SyntaxKinds (BinaryOp UnaryOp)

/-! ## Answers -/

/-- No refusal, and an answer only with `Q`. -/
def Holds {α : Type} (Q : α → Prop) : J α → Prop
  | .is a => Q a
  | .refused .. => False
  | .unsettled .. => True

section
variable {α β : Type} {P : α → Prop} {Q : β → Prop}

theorem holds_bind {j : J α} {f : α → J β} (h : Holds P j) (k : ∀ a, P a → Holds Q (f a)) : Holds Q (j.bind f) := by
  cases j <;> first | exact k _ h | exact h

theorem holds_map {j : J α} {f : α → β} (h : Holds P j) (k : ∀ a, P a → Q (f a)) : Holds Q (j.map f) := by
  cases j <;> first | exact k _ h | exact h

theorem holds_both {a : J α} {b : J β} (h : Holds P a) (k : Holds Q b) : Holds (fun x => P x.1 ∧ Q x.2) (a.both b) := by
  cases a <;> cases b <;> first | exact h.elim | exact k.elim | exact ⟨h, k⟩ | trivial

end

@[simp] theorem need_nil {c : Ctx} {r : String} {l : At} {b : Bool} : c.need r l b = [] ↔ b = true := by cases b <;> simp [Ctx.need]
@[simp] theorem left_out {c : Ctx} {l : At} : c.leftOut l ≠ [] := by simp [Ctx.leftOut]

/-! ## What is proved -/

mutual

/-- The forms that the theorem is about. -/
def Small : Syntax.Expr → Prop
  | .literal .. => True
  | .paren _ e | .unary _ _ e => Small e
  | .binary _ e es => Small e ∧ SmallOps es
  | .postfix _ (.name ..) [.call _ args] => SmallArgs args
  | _ => False

def SmallOps : List (BinaryOp × Syntax.Expr) → Prop
  | [] => True
  | (_, e) :: es => Small e ∧ SmallOps es

def SmallArgs : List Syntax.Arg → Prop
  | [] => True
  | .value e :: es | .named _ _ e :: es => Small e ∧ SmallArgs es

end

/-- What the list of the engine's names has to say. No proof reads `engine.txt`: the `#guard` below does. -/
def Listed : Prop := isPreset "print" ∧ isPreset "str"

#guard isPreset "print" && isPreset "str"

/-- What the two know of the program alike. -/
structure Agree (f : Fill) (c d : Ctx) : Prop where
  listed : Listed
  said : f.said = none
  /-- A function that the bare name means for the function is meant by it in the reading too, with the same types. -/
  call : ∀ n of g, c.bare (f.name n) = .member of (.func g) → c.P.text (f.name n) = f.text n → isName (f.text n) → ∀ m, d.P.text m = f.text n →
    d.locals.any (·.1 == m) ∨ ∃ of' g', d.bare m = .member of' (.func g') ∧ (d.P.class? of').bind (·.member? m) = some (.func g')
      ∧ g'.params.map (·.ty) = g.params.map (·.ty) ∧ g'.ret = g.ret ∧ (∀ p ∈ g.params, plain p.ty) ∧ plain g.ret

/-- §3.2.1g1 -/
def none' : Expr → Prop
  | .lit _ .none _ | .lit _ .null _ => True
  | _ => False

/-- The answer has the type of the tree, which is no type of the program. -/
def Fits (t : Expr) (u : Expr) : Prop := u.ty = t.ty ∧ plain t.ty

/-- Every tree of `e` that the verifier takes fits what the function gives. A place that asks for a type says something to `None` alone. -/
def Good (f : Fill) (c d : Ctx) (e : Syntax.Expr) : Prop :=
  ∀ want want' t, want.all plain → Same (exprNode f.text e) (.chain 0 (t.links d.P.text d.root)) → t.check d want = [] → (want' = want ∨ ¬ none' t) →
    Holds (Fits t) ((Judge.term f c e).build want')

variable {f : Fill} {c d : Ctx}

/-- A form that is one node of its own stands for a tree of that form. -/
theorem form {e : Syntax.Expr} {l : Syntax.Loc} {s : Says} {ps : List Node} {t : Expr} (o : links f.text e = [made l s ps])
    (h : Same (exprNode f.text e) (.chain 0 (t.links d.P.text d.root))) (n : s ≠ .chain) :
    kind t s ∧ Same (.mk l.id true s ps) (.chain 0 (t.links d.P.text d.root)) := by
  simp only [exprNode, o, Node.chain] at h
  rw [same_made h] at h
  exact ⟨(one_link h n).2, h⟩

/-! ## Literals -/

theorem good_literal (l : Syntax.Loc) (v : Syntax.Literal) : Good f c d (.literal l v) := by
  intro want want' t hw s k w
  obtain ⟨h, _⟩ := form (by rw [links]) s (by simp)
  cases t <;> simp only [kind, reduceCtorEq, exists_const, or_self, Says.literal.injEq] at h
  subst h
  rename_i loc ty
  show Holds _ (Judge.literal c l.id v want')
  cases v <;> simp only [Expr.check, need_nil, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.false_eq_true] at k <;>
    simp only [Judge.literal]
  case none | null =>
    obtain rfl : want' = want := w.resolve_right (by simp [none'])
    obtain ⟨rfl, k⟩ := k
    simp only [k, ite_true]
    exact ⟨rfl, hw⟩
  case int => exact ⟨k.1.symm, by rw [Expr.ty, k.1]; rfl⟩
  all_goals exact ⟨k.symm, by rw [Expr.ty, k]; rfl⟩

/-! ## Parentheses -/

theorem same_paren {l : Syntax.Loc} {e : Syntax.Expr} {t : Node} (h : Same (exprNode f.text (.paren l e)) t) :
    Same (exprNode f.text e) t ∧ ∀ k, e ≠ .literal k .twoTo63 := by
  have one {l : Syntax.Loc} {i : UInt32} : ¬ Same (.chain i [broken l]) t := by simpa [Node.chain] using not_broken
  unfold exprNode at h ⊢
  rw [chainId] at h
  by_cases b : ∃ k, e = .literal k .twoTo63
  · obtain ⟨k, rfl⟩ := b
    exact absurd h (by simpa [links] using one)
  · have b' : ∀ k, e ≠ .literal k .twoTo63 := fun k x => b ⟨k, x⟩
    rw [links] at h
    · split at h
      · exact absurd h one
      · refine ⟨?_, b'⟩
        simp only [Unread.drops, held] at h
        split at h
        · exact h
        · exfalso
          cases x : links f.text e with
          | nil => rw [x] at h; exact one h
          | cons y ys => rw [x] at h; cases t with | mk _ _ _ ps => cases ps with
            | nil => exact h.2.2.2
            | cons p ps => exact not_broken h.2.2.2.1
    · exact fun loc x => b' loc x

theorem good_paren {l : Syntax.Loc} {e : Syntax.Expr} (g : Good f c d e) : Good f c d (.paren l e) :=
  fun want want' t hw s k w => by rw [Judge.term]; exact g want want' t hw (same_paren s).1 k w

/-- `2^63` stands for itself alone, without parentheses. -/
theorem two_to_63 : ∀ (e : Syntax.Expr), Small e → ∀ {l t}, Same (exprNode f.text e) (.chain 0 ((Expr.lit l .twoTo63 t).links d.P.text d.root)) →
    ∃ k, e = .literal k .twoTo63
  | .literal l v, _, _, _, h => by
    have h := (form (by rw [links]) h (by simp)).1
    simp only [kind, Says.literal.injEq] at h
    exact ⟨l, by rw [h]⟩
  | .paren l e, s, _, _, h => by
    obtain ⟨h, n⟩ := same_paren h
    obtain ⟨k, rfl⟩ := two_to_63 e s h
    exact absurd rfl (n k)
  | .unary .., _, _, _, h => by
    have h := (form (by rw [links]) h (by simp)).1
    simp only [kind, reduceCtorEq] at h
  | .binary .., _, _, _, h => by
    have h := (form (by rw [links]) h (by simp)).1
    simp only [kind, reduceCtorEq] at h
  | .postfix l (.name k n) [.call i as], _, _, _, h => by
    have := h.says.2
    simp only [exprNode, links, held, linkNodes, List.cons_append, List.nil_append] at this
    split at this <;> simp [Node.chain, says, Expr.links, Node.of, Unread.drops] at this

/-! ## Unary operators -/

/-- What stands for an operand, checked where nothing but its own type can be asked for. -/
theorem into_check {e : Expr} {k : Types.ConvKind} {to : Ty} {want : Option Ty} : (Into.mk e k to).checkFor d want = [] ↔
    e.check d want = [] ∧ Types.conv d.H [] {} e.ty to = some k := by simp [Into.checkFor]

theorem not_none {want : Option Ty} {t : Expr} (k : t.check d want = []) (h : t.ty ≠ .variant ∧ t.ty.peel.1 = 0) : ¬ none' t := by
  intro n
  unfold none' at n; split at n <;> simp_all [Expr.check, Expr.ty]

/-- §3.5.1a §3.5.1d -/
def unaryTakes (op : UnaryOp) (t : Ty) : Bool :=
  match op with
  | .negate | .plus => t.isNumber
  | .bitNot => t == .builtin .int
  | .not => t == .builtin .bool

theorem unary_takes {op : UnaryOp} {t : Ty} (h : unaryTakes op t) : plain t ∧ t ≠ .variant ∧ t.peel.1 = 0 := by
  cases op <;> cases t <;> simp_all [unaryTakes, plain, Types.Ty.isNumber, Types.TyN.peel]

theorem good_unary {l : Syntax.Loc} {op : UnaryOp} {e : Syntax.Expr} (small : Small e) (g : Good f c d e) : Good f c d (.unary l op e) := by
  intro want want' t _ s k w
  clear w
  obtain ⟨h, s'⟩ := form (by rw [links]) s (by simp)
  clear s
  cases t <;> simp only [kind, reduceCtorEq, exists_const, or_self, Says.unary.injEq] at h
  subst h
  rename_i loc e' ty
  obtain ⟨u, kd, to⟩ := e'
  have s : Same (exprNode f.text e) (.chain 0 (u.links d.P.text d.root)) := s'.2.2.2.1
  have own : (∀ l t, op = .negate → u ≠ .lit l .twoTo63 t) →
      u.check d (some to) = [] ∧ unaryTakes op u.ty
        ∧ to = u.ty ∧ ty = u.ty := by
    intro no
    rw [Expr.check.eq_def] at k
    simp only [List.append_eq_nil_iff, need_nil, Bool.and_eq_true, beq_iff_eq] at k
    obtain ⟨k, ⟨a, b⟩, e⟩ := k
    refine ⟨?_, by cases op <;> exact a, b, e⟩
    split at k
    · rename_i x; cases x; exact absurd rfl (no _ _ rfl)
    · simp only [Into.check, List.append_eq_nil_iff] at k; exact k.1
  show Holds _ ((Judge.unaryTerm c l.id op e (Judge.term f c e)).build want')
  simp only [Judge.unaryTerm, Term.valued]
  split
  · obtain ⟨h, _⟩ := form (by rw [links]) s (by simp)
    cases u <;> simp only [kind, reduceCtorEq, exists_const, or_self, Says.literal.injEq] at h
    subst h
    simp only [Expr.check, List.append_eq_nil_iff, need_nil, Bool.and_eq_true, beq_iff_eq] at k
    obtain ⟨⟨rfl, _⟩, _, e⟩ := k
    exact ⟨e.symm, by rw [Expr.ty, e]; rfl⟩
  · rename_i no
    obtain ⟨k', n, rfl, rfl⟩ := own fun l t o x => by
      subst x o
      obtain ⟨k, rfl⟩ := two_to_63 e small s
      exact no _ rfl rfl
    have p := unary_takes n
    refine holds_bind (g (some u.ty) none u p.1 s k' (.inr (not_none k' p.2))) fun v ⟨e, _⟩ => ?_
    have n : unaryTakes op v.ty = true := e ▸ n
    rw [show Judge.unary c l.id op v = .is (.unary (Judge.at_ c l.id) op (.mk v .same v.ty) v.ty) by cases op <;> exact ite_eq_left n]
    exact ⟨e, p.1⟩

/-! ## Two operands -/

/-- What the verifier has taken of two operands. -/
def Joined (d : Ctx) (op : BinaryOp) (l r t : Expr) : Prop :=
  (∃ loc j s k u ty, t = .binary loc op (.mk l j s) (.mk r k u) ty ∧ Types.conv d.H [] {} l.ty s = some j ∧ Types.conv d.H [] {} r.ty u = some k
    ∧ row d.H op l.ty r.ty = some (s, u, ty))
  ∨ ∃ loc isOr, t = .logic loc isOr l r ∧ op = (if isOr then .or else .and) ∧ l.ty = .builtin .bool ∧ r.ty = .builtin .bool

theorem binary_fits {id i : UInt32} {op : BinaryOp} {l r t a b : Expr} (j : Joined d op l r t) (ha : Fits l a) (hb : Fits r b) :
    Holds (Fits t) (Judge.binary c id i op a b) := by
  obtain ⟨ha, pa⟩ := ha
  obtain ⟨hb, pb⟩ := hb
  unfold Judge.binary
  simp only [ha, hb]
  split
  · trivial
  · trivial
  iterate 2
    rcases j with ⟨loc, j, s, k, u, ty, rfl, hj, hk, hr⟩ | ⟨_, _, rfl, _, x, y⟩
    · simp [row] at hr
    · simp only [x, y]; exact ⟨rfl, rfl⟩
  · rename_i n1 n2 n3 n4
    rcases j with ⟨loc, j, s, k, u, ty, rfl, hj, hk, hr⟩ | ⟨_, _, rfl, o, _⟩
    · split
      · trivial
      · obtain ⟨e, p⟩ := row_plain d.H c.H op pa pb
        obtain ⟨ps, pu, pt⟩ := p _ _ _ hr
        rw [← e, hr]
        simp only [conv_plain c.H d.H {} _ _ pa ps, conv_plain c.H d.H {} _ _ pb pu, hj, hk]
        exact ⟨rfl, pt⟩
    · subst o; split at n3 <;> simp_all

theorem operands_fit {id i : UInt32} {op : BinaryOp} {L R : Term} {l r t : Expr} (nl : L.new = false) (nr : R.new = false)
    (gl : Holds (Fits l) (L.build none)) (gr : Holds (Fits r) (R.build none)) (j : Joined d op l r t) :
    Holds (Fits t) (Judge.operands c id i op L R) := by
  have two : Holds (Fits t) (((L.build none).both (R.build none)).bind fun (a, b) => Judge.binary c id i op a b) :=
    holds_bind (holds_both gl gr) fun ⟨a, b⟩ ⟨x, y⟩ => binary_fits j x y
  unfold Judge.operands
  simp only [nl, nr, Bool.false_and, Bool.false_eq_true, ite_false]
  repeat' split
  all_goals first | trivial | exact two

/-! ## A row of operators -/

theorem binary_node {root : UInt32} {loc : At} {op : BinaryOp} {l r : Node} {i : UInt32} {n : Bool} {ops : List BinaryOp} {ps : List Node}
    (h : binaryNode root loc op l r = .mk i n (.binary ops) ps) :
    (ops = [op] ∧ ps = [l, r]) ∨ ∃ ops' ps', l = .mk i true (.binary ops') ps' ∧ ops = ops' ++ [op] ∧ ps = ps' ++ [r] := by
  unfold binaryNode at h
  split at h
  · split at h
    · split at h
      · simp only [Node.of, Node.mk.injEq, Says.binary.injEq] at h
        obtain ⟨rfl, _, rfl, rfl⟩ := h
        exact .inr ⟨_, _, rfl, rfl, rfl⟩
      · simp [Node.of] at h
    · split at h
      · simp only [Node.of, Node.mk.injEq, Says.binary.injEq] at h
        exact .inl ⟨h.2.2.1.symm, h.2.2.2.symm⟩
      · simp [Node.of] at h
  · simp only [Node.of, Node.mk.injEq, Says.binary.injEq] at h
    exact .inl ⟨h.2.2.1.symm, h.2.2.2.symm⟩
  · simp [Node.of] at h

/-- A tree that is a row of operators, by its last one. -/
theorem row_inv {t : Expr} {i : UInt32} {n : Bool} {ops : List BinaryOp} {ps : List Node}
    {want : Option Ty}
    (h : Node.chain 0 (t.links d.P.text d.root) = .mk i n (.binary ops) ps) (new : ∀ p ∈ ps, says p ≠ .array ∧ says p ≠ .dict) (k : t.check d want = []) :
    ∃ op l r, l.check d none = [] ∧ r.check d none = [] ∧ Joined d op l r t ∧
      ((ops = [op] ∧ ps = [.chain 0 (l.links d.P.text d.root), .chain 0 (r.links d.P.text d.root)]) ∨
        ∃ ops' ps', Node.chain 0 (l.links d.P.text d.root) = .mk i true (.binary ops') ps' ∧ ops = ops' ++ [op] ∧ ps = ps' ++ [.chain 0 (r.links d.P.text d.root)]) := by
  obtain ⟨o, h'⟩ := link_of_node (t := t) (s := .binary ops) (by rw [h]; rfl) (by simp)
  rw [h] at o
  cases t <;> simp only [kind, reduceCtorEq, exists_const, or_self] at h'
  case logic loc isOr l r =>
    simp only [Expr.links, List.cons.injEq, and_true] at o
    simp only [Expr.check, List.append_eq_nil_iff, need_nil, Bool.and_eq_true, beq_iff_eq] at k
    exact ⟨_, l, r, k.1.1, k.1.2, .inr ⟨loc, isOr, rfl, rfl, k.2⟩, binary_node o⟩
  case binary loc op l r ty =>
    obtain ⟨l, j, s⟩ := l
    obtain ⟨r, j', s'⟩ := r
    simp only [Expr.links, Into.node, List.cons.injEq, and_true] at o
    have b := binary_node o
    have notNew (e : Expr) (j : Types.ConvKind) (s : Ty) (h : says (.chain 0 (e.links d.P.text d.root)) ≠ .array ∧ says (.chain 0 (e.links d.P.text d.root)) ≠ .dict) :
        (Into.mk e j s).isNew = false := by
      cases e <;> first | rfl | exact absurd rfl h.1 | exact absurd rfl h.2
    have nr := notNew r j' s' (by rcases b with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> exact new _ (by simp))
    have nl := notNew l j s (by
      rcases b with ⟨_, rfl⟩ | ⟨_, _, e, _, _⟩
      · exact new _ (by simp)
      · rw [e]; simp [says])
    simp only [Expr.check, List.append_eq_nil_iff, need_nil, nl, nr, Bool.false_and, Bool.false_eq_true, ite_false, into_check, beq_iff_eq] at k
    obtain ⟨⟨⟨a, a'⟩, b1, b2⟩, k⟩ := k
    exact ⟨op, l, r, a, b1, .inl ⟨loc, j, s, j', s', ty, rfl, a', b2, k⟩, b⟩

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

/-- None of the forms is an array or a dictionary. -/
theorem small_old : ∀ (e : Syntax.Expr), Small e → (Judge.term f c e).new = false ∧ ∀ t, Same (exprNode f.text e) t → says t ≠ .array ∧ says t ≠ .dict
  | .literal .., _ => ⟨rfl, fun t h => by
    have := h.says.2; simp only [exprNode, links, Node.chain] at h this; rw [same_made h] at this; rw [this]; exact ⟨nofun, nofun⟩⟩
  | .unary .., _ => ⟨rfl, fun t h => by
    have := h.says.2; simp only [exprNode, links, Node.chain] at h this; rw [same_made h] at this; rw [this]; exact ⟨nofun, nofun⟩⟩
  | .binary .., _ => ⟨rfl, fun t h => by
    have := h.says.2; simp only [exprNode, links, Node.chain] at h this; rw [same_made h] at this; rw [this]; exact ⟨nofun, nofun⟩⟩
  | .paren l e, s => ⟨by rw [Judge.term]; exact (small_old e s).1, fun t h => (small_old e s).2 t (same_paren h).1⟩
  | .postfix l (.name k n) [.call i as], _ => ⟨by
      simp only [Judge.term, Judge.chain]; split <;> rfl, fun t h => by
    have := h.says.2
    simp only [exprNode, links, held, linkNodes, List.cons_append, List.nil_append] at this
    split at this <;> rw [this] <;> exact ⟨nofun, nofun⟩⟩

theorem parts_old (c : Ctx) {first : Syntax.Expr} {rest : List (BinaryOp × Syntax.Expr)} {ps : List Node} (s0 : Small first) (small : ∀ x ∈ rest, Small x.2)
    (s : Sames (exprNode f.text first :: operandNodes f.text rest) ps) : ∀ p ∈ ps, says p ≠ .array ∧ says p ≠ .dict := by
  have all : ∀ (xs : List Syntax.Expr) (ps : List Node), (∀ x ∈ xs, Small x) → Sames (xs.map (exprNode f.text)) ps → ∀ p ∈ ps, says p ≠ .array ∧ says p ≠ .dict := by
    intro xs
    induction xs with
    | nil => intro ps _ s p m; cases ps with
      | nil => cases m
      | cons => exact s.elim
    | cons x xs ih => intro ps a s p m; cases ps with
      | nil => cases m
      | cons q qs => rcases List.mem_cons.mp m with rfl | m
                     · exact (small_old (c := c) x (a x (by simp))).2 _ s.1
                     · exact ih qs (fun y m => a y (by simp [m])) s.2 p m
  refine all (first :: rest.map (·.2)) ps (fun x m => ?_) (by simpa [Function.comp_def, operand_nodes] using s)
  rcases List.mem_cons.mp m with rfl | m
  · exact s0
  · obtain ⟨y, m', rfl⟩ := List.mem_map.mp m; exact small y m'

theorem row_fits {id : UInt32} {first : Syntax.Expr} (s0 : Small first) (g0 : Good f c d first) (n : Nat) :
    ∀ (rest : List (BinaryOp × Syntax.Expr)) (t : Expr) (want : Option Ty) (i : UInt32) (b : Bool) (ps : List Node), rest.length = n → rest ≠ [] →
      (∀ x ∈ rest, Small x.2 ∧ Good f c d x.2) → Node.chain 0 (t.links d.P.text d.root) = .mk i b (.binary (rest.map (·.1))) ps →
      Sames (exprNode f.text first :: operandNodes f.text rest) ps → t.check d want = [] →
      Holds (Fits t) (Judge.operators c id 0 (Judge.term f c first) (Judge.operandTerms f c rest)) := by
  induction n with
  | zero => intro rest _ _ _ _ _ h n; exact absurd (List.eq_nil_of_length_eq_zero h) n
  | succ n ih =>
    intro rest t want i b ps len ne good h s k
    obtain ⟨init, ⟨op, r⟩, rfl⟩ := (List.eq_nil_or_concat rest).resolve_left ne
    simp only [List.concat_eq_append] at *
    have new := parts_old c s0 (fun x m => (good x m).1) s
    rw [operand_nodes, List.map_append, ← List.cons_append] at s
    have ⟨sr, gr⟩ := good (op, r) (by simp)
    obtain ⟨op', l, r', kl, kr, j, shape⟩ := row_inv h new k
    rw [operand_terms, List.map_append]
    rcases shape with ⟨o, rfl⟩ | ⟨ops, ps', e, o, rfl⟩
    · have len : init.length = 0 := by have := congrArg List.length o; simpa using this
      obtain rfl := List.eq_nil_of_length_eq_zero len
      simp only [List.map_nil, List.nil_append, List.map_cons, List.cons.injEq, and_true] at o ⊢
      subst o
      obtain ⟨s1, s2, _⟩ := s
      exact operands_fit (small_old first s0).1 (small_old r sr).1 (g0 none none l rfl s1 kl (.inl rfl)) (gr none none r' rfl s2 kr (.inl rfl)) j
    · simp only [List.map_append, List.map_cons, List.map_nil] at o ⊢
      obtain ⟨o1, o2⟩ := List.append_inj' o rfl
      subst o1
      simp only [List.cons.injEq, and_true] at o2
      subst o2
      obtain ⟨s1, s2⟩ := sames_snoc s
      have ne : init ≠ [] := by
        rintro rfl
        cases ps' with
        | nil => exact s1.elim
        | cons p ps => cases ps with
          | nil =>
            obtain ⟨o', k'⟩ := link_of_node (t := l) (s := .binary []) (by rw [e]; rfl) (by simp)
            obtain ⟨_, _, _, _, _, _, x⟩ := row_inv e (by have := s1.1; intro q m; simp only [List.mem_singleton] at m; subst m; exact (small_old (c := c) first s0).2 _ s1.1) kl
            rcases x with ⟨x, _⟩ | ⟨_, _, _, x, _⟩ <;> simp at x
          | cons => exact s1.2.elim
      rw [show (0 : UInt32) = .ofNat 0 from rfl, operators_snoc _ _ _ (by simpa using ne)]
      have := ih init l none i true ps' (by simpa using len) ne (fun x m => good x (by simp [m])) e (by rw [operand_nodes]; exact s1) kl
      rw [operand_terms] at this
      exact holds_bind this fun v fv => operands_fit rfl (small_old r sr).1 fv (gr none none r' rfl s2 kr (.inl rfl)) j

theorem good_binary {l : Syntax.Loc} {e : Syntax.Expr} {es : List (BinaryOp × Syntax.Expr)} (s0 : Small e) (g0 : Good f c d e)
    (g : ∀ x ∈ es, Small x.2 ∧ Good f c d x.2) : Good f c d (.binary l e es) := by
  intro want want' t _ s k _
  obtain ⟨h, s⟩ := form (by rw [links]) s (by simp)
  cases x : Node.chain 0 (t.links d.P.text d.root) with | mk i b o ps =>
  rw [x] at s
  obtain ⟨_, rfl, _, s⟩ := s
  by_cases ne : es = []
  · subst ne
    exfalso
    cases ps with
    | nil => exact s.elim
    | cons p ps => cases ps with
      | nil =>
        obtain ⟨_, _, _, _, _, _, y⟩ := row_inv x (by intro q m; simp only [List.mem_singleton] at m; subst m; exact (small_old (c := c) e s0).2 _ s.1) k
        rcases y with ⟨y, _⟩ | ⟨_, _, _, y, _⟩ <;> simp at y
      | cons => exact s.2.elim
  · rw [Judge.term]
    exact row_fits s0 g0 _ es t want i b ps rfl ne g x s k

end Meaning.Proof
