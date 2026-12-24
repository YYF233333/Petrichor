/-
What the function for an expression answers is a tree of the source, and the verifier takes it.

This needs of the source what chapter 1 gives it: no part breaks off, names are spelled as names, and the numbers of nodes tell a row of
operators from one in its first operand.
-/
import Meaning.Proof.Call

namespace Meaning.Proof
open Types (Ty NameId DeclId)
open SyntaxKinds (BinaryOp UnaryOp)

/-- An answer only with `Q`. -/
def Gives {α : Type} (Q : α → Prop) (j : J α) : Prop := ∀ a, j = .is a → Q a

section
variable {α β : Type} {P : α → Prop} {Q : β → Prop}

theorem gives_is {a : α} (h : P a) : Gives P (.is a) := fun _ e => by cases e; exact h
theorem gives_refused {r n} : Gives P (.refused r n) := nofun
theorem gives_unsettled {w n} : Gives P (.unsettled w n) := nofun

theorem gives_bind {j : J α} {f : α → J β} (h : Gives P j) (k : ∀ a, P a → Gives Q (f a)) : Gives Q (j.bind f) := by
  cases j <;> first | exact k _ (h _ rfl) | nofun

theorem gives_map {j : J α} {f : α → β} (h : Gives P j) (k : ∀ a, P a → Q (f a)) : Gives Q (j.map f) := by
  cases j <;> first | exact gives_is (k _ (h _ rfl)) | nofun

theorem gives_both {a : J α} {b : J β} (h : Gives P a) (k : Gives Q b) : Gives (fun x => P x.1 ∧ Q x.2) (a.both b) := by
  cases a <;> cases b <;> first | exact gives_is ⟨h _ rfl, k _ rfl⟩ | nofun

end

mutual

/-- What chapter 1 says of every expression that it reads. -/
def Clean (text : NameId → String) : Syntax.Expr → Prop
  | .literal l v => l.damaged = false ∧ ∀ n, v = .int n → 0 ≤ n
  | .paren l e | .unary l _ e => l.damaged = false ∧ Clean text e
  | .binary l e es => l.damaged = false ∧ Judge.exprId e ≠ l.id ∧ es ≠ [] ∧ es.length < 2 ^ 32 ∧ Clean text e ∧ CleanOps text es
  | .postfix l (.name k n) [.call i as] => l.damaged = false ∧ k.damaged = false ∧ i.damaged = false ∧ isName (text n) ∧ CleanArgs text as
  | _ => True

def CleanOps (text : NameId → String) : List (BinaryOp × Syntax.Expr) → Prop
  | [] => True
  | (_, e) :: es => Clean text e ∧ CleanOps text es

def CleanArgs (text : NameId → String) : List Syntax.Arg → Prop
  | [] => True
  | .value e :: es => Clean text e ∧ CleanArgs text es
  | .named .. :: _ => True

end

/-- A tree of the source `s` that the verifier takes wherever the place asks for `want`, or for anything if it is no `None`. -/
def Taken' (c : Ctx) (want : Option Ty) (s : Node) (u : Expr) : Prop :=
  Same s (.chain 0 (u.links c.P.text c.root)) ∧ ∀ want', (want' = want ∨ ¬ none' u) → u.check c want' = []

/-- The functions that bare names mean are those of the class. -/
def Own (c : Ctx) : Prop := ∀ n of g, c.bare n = .member of (.func g) → (c.P.class? c.cls.id).bind (·.member? g.head.name) = some (.func g)

variable {f : Fill} {c : Ctx}

/-- §1.4.2 -/
theorem placed_at (id : UInt32) : placed c.root (Judge.at_ c id) = id := by
  simp only [placed, Judge.at_]; rw [UInt32.add_comm, UInt32.sub_add_cancel]

theorem made_whole {l : Syntax.Loc} {s : Says} {ps : List Node} (h : l.damaged = false) : made l s ps = .mk l.id true s ps := by
  obtain ⟨id, a, b, d⟩ := l; cases h; rfl

/-- The function gives a tree of `e` that the verifier takes. -/
def Legal (f : Fill) (c : Ctx) (e : Syntax.Expr) : Prop := ∀ want, Gives (Taken' c want (exprNode f.text e)) ((Judge.term f c e).build want)

theorem legal_literal {l : Syntax.Loc} {v : Syntax.Literal} (h : Clean f.text (.literal l v)) : Legal f c (.literal l v) := by
  intro want
  have s (ty : Ty) : Same (exprNode f.text (.literal l v)) (.chain 0 ((Expr.lit (Judge.at_ c l.id) v ty).links c.P.text c.root)) := by
    simp only [exprNode, links, made_whole h.1, Node.chain, Expr.links, placed_at]
    exact ⟨rfl, rfl, fun _ _ => rfl, trivial⟩
  show Gives _ (Judge.literal c l.id v want)
  cases v <;> simp only [Judge.literal]
  case twoTo63 => nofun
  case none | null =>
    cases want with
    | none => nofun
    | some t =>
      simp only
      split
      · rename_i k
        refine gives_is ⟨s _, fun w h => ?_⟩
        rw [h.resolve_right (by simp [none'])]
        simpa [Expr.check] using k
      · nofun
  case int n => exact gives_is ⟨s _, fun _ _ => by simp [Expr.check, h.2 n rfl]⟩
  all_goals exact gives_is ⟨s _, fun _ _ => by simp [Expr.check]⟩

theorem super_alone : ∀ e : Syntax.Expr, Small e → superAlone (links f.text e) = false
  | .literal l _, _ | .unary l .., _ | .binary l .., _ => by simp only [links, made]; split <;> rfl
  | .paren _ (.literal _ .twoTo63), _ => rfl
  | .paren l e, s => by
    by_cases b : ∃ k, e = .literal k .twoTo63
    · obtain ⟨k, rfl⟩ := b; rfl
    · rw [links]
      · simp only [super_alone e s, Bool.false_eq_true, ite_false, Unread.drops, held]
        split
        · exact super_alone e s
        · cases links f.text e with
          | nil => rfl
          | cons a as => cases as <;> rfl
      · exact fun k x => b ⟨k, x⟩
  | .postfix l (.name k n) [.call i as], _ => by
    simp only [links, linkNodes, List.cons_append, List.nil_append, held]
    split <;> simp only [made] <;> split <;> split <;> rfl

theorem node_paren {l : Syntax.Loc} {e : Syntax.Expr} (small : Small e) (h : l.damaged = false) (b : ∀ k, e ≠ .literal k .twoTo63) :
    exprNode f.text (.paren l e) = exprNode f.text e := by
  unfold exprNode
  rw [chainId, links]
  · simp only [super_alone e small, Bool.false_eq_true, ite_false, Unread.drops, held]
    obtain ⟨id, x, y, d⟩ := l; cases h; rfl
  · exact b

theorem legal_paren {l : Syntax.Loc} {e : Syntax.Expr} (small : Small e) (h : l.damaged = false) (g : Legal f c e) : Legal f c (.paren l e) := by
  intro want
  rw [Judge.term]
  by_cases b : ∃ k, e = .literal k .twoTo63
  · obtain ⟨k, rfl⟩ := b; exact gives_refused
  · rw [node_paren small h fun k x => b ⟨k, x⟩]; exact g want

theorem conv_same (H : Types.Hier) (b : Types.Builtin) : Types.conv H [] {} (.builtin b) (.builtin b) = some .same := by
  rw [Types.conv] <;> simp [Types.Conv.atom]

/-- `None` has a type only where one is asked for. -/
theorem no_none {s : Node} {u : Expr} (h : Taken' c none s u) (want : Option Ty) : u.check c want = [] :=
  h.2 want <| .inr fun n => by
    have k := h.2 none (.inl rfl)
    unfold none' at n; split at n <;> simp_all [Expr.check]

theorem legal_unary {l : Syntax.Loc} {op : UnaryOp} {e : Syntax.Expr} (h : l.damaged = false) (clean : Clean f.text e) (g : Legal f c e) : Legal f c (.unary l op e) := by
  intro want
  have s (u : Expr) (k) (to ty : Ty) (s : Same (exprNode f.text e) (.chain 0 (u.links c.P.text c.root))) :
      Same (exprNode f.text (.unary l op e)) (.chain 0 ((Expr.unary (Judge.at_ c l.id) op (.mk u k to) ty).links c.P.text c.root)) := by
    simp only [exprNode, links, made_whole h, Expr.links, placed_at]
    exact ⟨rfl, rfl, fun _ _ => rfl, s, trivial⟩
  show Gives _ ((Judge.unaryTerm c l.id op e (Judge.term f c e)).build want)
  simp only [Judge.unaryTerm, Term.valued]
  split
  · rename_i k
    refine gives_is ⟨s _ _ _ _ ?_, fun _ _ => by simp [Expr.check, Ty.isNumber, Into.to, Into.from_, Expr.ty, Types.Ty.isNumber]⟩
    simp only [exprNode, links, made_whole clean.1, Node.chain, Expr.links, placed_at]
    exact ⟨rfl, rfl, fun _ _ => rfl, trivial⟩
  · rename_i no
    refine gives_bind (g none) fun u t => ?_
    have both : Gives (fun v => unaryTakes op u.ty ∧ v = .unary (Judge.at_ c l.id) op (.mk u .same u.ty) u.ty) (Judge.unary c l.id op u) := by
      cases op <;> simp only [Judge.unary] <;> split <;> first | (rename_i k; exact gives_is ⟨k, rfl⟩) | exact gives_refused
    refine fun v e => ?_
    obtain ⟨k, rfl⟩ := both v e
    refine ⟨s _ _ _ _ t.1, fun want' free => ?_⟩
    clear free
    have co : Types.conv c.H [] {} u.ty u.ty = some .same := by
      cases op <;> simp only [unaryTakes, beq_iff_eq] at k <;> first | (rw [k]; exact conv_same ..) | (cases x : u.ty <;> rw [x] at k <;> simp [Types.Ty.isNumber] at k <;> exact conv_same ..)
    rw [Expr.check.eq_def]
    simp only [List.append_eq_nil_iff, need_nil, Bool.and_eq_true, beq_iff_eq, Into.to, Into.from_, and_true]
    refine ⟨?_, by cases op <;> exact k⟩
    split
    · rename_i x
      simp only [Into.mk.injEq] at x
      have := no_none t none
      rw [x.1] at this; simp [Expr.check] at this
    · simp only [Into.check, List.append_eq_nil_iff, need_nil, beq_iff_eq, co, and_true]; exact no_none t _

/-! ## A row of operators -/

/-- A tree of two operands, of trees that the verifier takes, is one that it takes. -/
theorem joined_taken {id i : UInt32} {op : BinaryOp} {l r : Expr} {sl sr : Node} (tl : Taken' c none sl l) (tr : Taken' c none sr r)
    (nl : says sl ≠ .array ∧ says sl ≠ .dict) (nr : says sr ≠ .array ∧ says sr ≠ .dict) :
    Gives (fun t => t.links c.P.text c.root = [binaryNode c.root (.operator (id - c.root) i) op (.chain 0 (l.links c.P.text c.root)) (.chain 0 (r.links c.P.text c.root))]
      ∧ ∀ want, t.check c want = []) (Judge.binary c id i op l r) := by
  have notNew {s : Node} {e : Expr} (t : Taken' c none s e) (n : says s ≠ .array ∧ says s ≠ .dict) (j to) : (Into.mk e j to).isNew = false := by
    rw [← t.1.says.2] at n
    cases e <;> first | rfl | exact absurd rfl n.1 | exact absurd rfl n.2
  unfold Judge.binary
  simp only
  split
  · nofun
  · nofun
  iterate 2
    split
    · rename_i k
      simp only [Bool.and_eq_true, beq_iff_eq] at k
      exact gives_is ⟨rfl, fun _ => by simp [Expr.check, no_none tl, no_none tr, k]⟩
    · exact gives_refused
  · split
    · nofun
    · split
      · nofun
      · rename_i row
        split
        · rename_i hj hk
          exact gives_is ⟨rfl, fun _ => by
            simp only [Expr.check, notNew tl nl, notNew tr nr, Bool.false_and, Bool.false_eq_true, ite_false, List.append_eq_nil_iff, into_check, need_nil, beq_iff_eq,
              no_none tl, no_none tr, hj, hk, Into.to, Into.from_, row, and_self]⟩
        · nofun

/-- The operators so far: nothing but the first operand, or the row up to here. -/
def Row (c : Ctx) (id : UInt32) (i : Nat) (srcs : List Node) (ops : List BinaryOp) (u : Expr) : Prop :=
  (∀ want, u.check c want = []) ∧ ops.length = i ∧
    ((ops = [] ∧ ∃ s, srcs = [s] ∧ (says s ≠ .array ∧ says s ≠ .dict) ∧ Same s (.chain 0 (u.links c.P.text c.root)) ∧ ∀ ops ps, Node.chain 0 (u.links c.P.text c.root) ≠ .mk id true (.binary ops) ps)
      ∨ ∃ ps, Node.chain 0 (u.links c.P.text c.root) = .mk id true (.binary ops) ps ∧ Sames srcs ps)

theorem sames_push {x y : Node} : ∀ {xs ys : List Node}, Sames xs ys → Same x y → Sames (xs ++ [x]) (ys ++ [y])
  | [], [], _, h => ⟨h, trivial⟩
  | _ :: _, _ :: _, h, k => ⟨h.1, sames_push h.2 k⟩

theorem row_node {id : UInt32} {i : Nat} {srcs : List Node} {ops : List BinaryOp} {u : Expr} (len : i < 2 ^ 32) (h : Row c id i srcs ops u) (op : BinaryOp) (r : Node) :
    ∃ ps, binaryNode c.root (.operator (id - c.root) (.ofNat i)) op (.chain 0 (u.links c.P.text c.root)) r = .mk id true (.binary (ops ++ [op])) ps ∧
      ∀ x, Same x r → Sames (srcs ++ [x]) ps := by
  have back : c.root + (id - c.root) = id := by rw [UInt32.add_comm, UInt32.sub_add_cancel]
  obtain ⟨_, rfl, ⟨rfl, s, rfl, _, same, other⟩ | ⟨ps, e, same⟩⟩ := h
  · refine ⟨[.chain 0 (u.links c.P.text c.root), r], ?_, fun x h => ⟨same, h, trivial⟩⟩
    unfold binaryNode
    split
    · rename_i id' i' b ops ps x1 x2
      cases x1
      rw [back]
      split
      · rename_i k
        simp only [beq_iff_eq] at k
        exact absurd (k ▸ x2) (other _ _)
      · rfl
    · rename_i x1 _; cases x1; rw [back]; rfl
    · rename_i no _; exact absurd rfl (no _)
  · refine ⟨ps ++ [r], ?_, fun x h => sames_push same h⟩
    rw [e]
    have : (UInt32.ofNat ops.length).toNat = ops.length := by simp [Nat.mod_eq_of_lt len]
    simp only [binaryNode, back, this, beq_self_eq_true, ite_true]
    rfl

theorem row_taken {id : UInt32} {i : Nat} {srcs : List Node} {ops : List BinaryOp} {u : Expr} (h : Row c id i srcs ops u) :
    ∃ s, (says s ≠ .array ∧ says s ≠ .dict) ∧ Taken' c none s u := by
  obtain ⟨k, _, ⟨_, s, _, n, same, _⟩ | ⟨ps, e, same⟩⟩ := h
  · exact ⟨s, n, same, fun w _ => k w⟩
  · exact ⟨.mk id true (.binary ops) srcs, ⟨nofun, nofun⟩, by rw [e]; exact ⟨rfl, rfl, fun _ _ => rfl, same⟩, fun w _ => k w⟩

theorem operators_cons {id i : UInt32} {op : BinaryOp} {L R : Term} {rest : List (BinaryOp × Term)} :
    Judge.operators c id i L ((op, R) :: rest) = (Judge.operands c id i op L R).bind fun e => Judge.operators c id (i + 1) (.settled e) rest := by
  cases rest with
  | nil => simp only [Judge.operators]; cases Judge.operands c id i op L R <;> rfl
  | cons => rfl

theorem operators_take {id : UInt32} : ∀ (rest : List (BinaryOp × Syntax.Expr)) (i : Nat) (L : Term) (srcs : List Node) (ops : List BinaryOp), i + rest.length < 2 ^ 32 →
    L.new = false → Gives (Row c id i srcs ops) (L.build none) → (∀ x ∈ rest, Small x.2 ∧ Legal f c x.2) →
    Gives (fun u => ∃ i', Row c id i' (srcs ++ rest.map (exprNode f.text ·.2)) (ops ++ rest.map (·.1)) u)
      (Judge.operators c id (.ofNat i) L (rest.map fun e => (e.1, Judge.term f c e.2)))
  | [], i, L, srcs, ops, _, _, h, _ => by
    simp only [List.map_nil, List.append_nil, Judge.operators]
    exact fun u e => ⟨i, h u e⟩
  | (op, e) :: rest, i, L, srcs, ops, len, new, h, g => by
    simp only [List.length_cons] at len
    obtain ⟨se, ge⟩ := g (op, e) (by simp)
    simp only [List.map_cons]
    rw [operators_cons]
    have one : Gives (Row c id (i + 1) (srcs ++ [exprNode f.text e]) (ops ++ [op])) (Judge.operands c id (.ofNat i) op L (Judge.term f c e)) := by
      have both : Gives (Row c id (i + 1) (srcs ++ [exprNode f.text e]) (ops ++ [op]))
          (((L.build none).both ((Judge.term f c e).build none)).bind fun (a, b) => Judge.binary c id (.ofNat i) op a b) :=
        gives_bind (gives_both h (ge none)) fun ⟨l, r⟩ ⟨hl, hr⟩ => by
          obtain ⟨s, n, tl⟩ := row_taken hl
          intro t e'
          have n' := (small_old (f := f) (c := c) e se).2 _ hr.1
          rw [hr.1.says.2] at n'
          obtain ⟨li, k⟩ := joined_taken tl hr n n' t e'
          obtain ⟨ps, e2, more⟩ := row_node (show i < 2 ^ 32 by omega) hl op (.chain 0 (r.links c.P.text c.root))
          exact ⟨k, by simp [hl.2.1], .inr ⟨ps, by rw [li]; exact e2, more _ hr.1⟩⟩
      unfold Judge.operands
      simp only [new, (small_old e se).1, Bool.false_and, Bool.false_eq_true, ite_false]
      repeat' split
      all_goals first | exact both | nofun
    refine gives_bind one fun u hu => ?_
    have := operators_take rest (i + 1) (.settled u) _ _ (by omega) rfl (gives_is hu) (fun x m => g x (by simp [m]))
    simpa [UInt32.ofNat_add] using this

theorem row_id {i : UInt32} {ops : List BinaryOp} {ps : List Node} : ∀ e : Syntax.Expr, Small e → Same (exprNode f.text e) (.mk i true (.binary ops) ps) → Judge.exprId e = i
  | .literal .., _, h | .unary .., _, h => by
    simp only [exprNode, links, Node.chain] at h
    rw [same_made h] at h; exact nomatch h.2.1
  | .binary .., _, h => by
    simp only [exprNode, links, Node.chain] at h
    rw [same_made h] at h; exact h.2.2.1 rfl rfl
  | .paren _ e, s, h => row_id e s (same_paren h).1
  | .postfix l (.name k n) [.call i as], _, h => by
    simp only [exprNode, links, held, linkNodes, List.cons_append, List.nil_append] at h
    split at h <;> exact nomatch h.2.1

theorem legal_binary {l : Syntax.Loc} {e : Syntax.Expr} {es : List (BinaryOp × Syntax.Expr)} (small : Small e) (h : l.damaged = false) (id : Judge.exprId e ≠ l.id)
    (ne : es ≠ []) (len : es.length < 2 ^ 32) (g : Legal f c e) (gs : ∀ x ∈ es, Small x.2 ∧ Legal f c x.2) : Legal f c (.binary l e es) := by
  intro want
  show Gives _ (Judge.operators c l.id 0 (Judge.term f c e) (Judge.operandTerms f c es))
  rw [operand_terms]
  have start : Gives (Row c l.id 0 [exprNode f.text e] []) ((Judge.term f c e).build none) := fun u hu => by
    have t := g none u hu
    have n := (small_old (f := f) (c := c) e small).2 _ t.1
    rw [t.1.says.2] at n
    refine ⟨no_none t, rfl, .inl ⟨rfl, _, rfl, n, t.1, fun ops ps x => id (row_id (f := f) e small (by rw [← x]; exact t.1))⟩⟩
  refine fun u hu => ?_
  obtain ⟨i, k, _, ⟨x, _⟩ | ⟨ps, x, s⟩⟩ := operators_take es 0 _ _ _ (by omega) (small_old e small).1 start gs u hu
  · cases es <;> simp at x ne
  · refine ⟨?_, fun w _ => k w⟩
    have : exprNode f.text (.binary l e es) = .mk l.id true (.binary (es.map (·.1))) (exprNode f.text e :: es.map (exprNode f.text ·.2)) := by
      simp only [exprNode, links, made_whole h, Node.chain, operand_nodes]
    rw [this, x]
    exact ⟨rfl, rfl, fun _ _ => rfl, s⟩

/-! ## A call -/

theorem holds_gives {α : Type} {Q : α → Prop} {j : J α} (h : Holds Q j) : Gives Q j := fun _ e => by rw [e] at h; exact h

theorem arguments_take {id : UInt32} : ∀ (ts : List Ty) (es : List Syntax.Expr), (∀ e ∈ es, Legal f c e) →
    Gives (fun us => Sames (es.map (exprNode f.text)) (Into.nodes c.P.text c.root us) ∧ Into.checkAll c us = [] ∧ Into.areTo ts us)
      (Judge.arguments c id ts (es.map fun e => (Judge.exprId e, Judge.term f c e)))
  | [], [], _ => gives_is ⟨trivial, rfl, rfl⟩
  | [], _ :: _, _ | _ :: _, [], _ => gives_refused
  | t :: ts, e :: es, g => by
    refine gives_map (gives_both (P := fun u => Same (exprNode f.text e) (u.node c.P.text c.root) ∧ u.check c = [] ∧ u.to = t)
      (gives_bind (g e (by simp) (some t)) fun u h => ?_) (arguments_take ts es fun e m => g e (by simp [m]))) ?_
    · unfold Judge.into
      split
      · rename_i k
        exact gives_is ⟨h.1, by simp [Into.check, h.2 (some t) (.inl rfl), k], rfl⟩
      · exact gives_refused
    · rintro ⟨⟨u, k, to⟩, us⟩ ⟨⟨a, b, rfl⟩, a', b', e'⟩
      exact ⟨⟨a, a'⟩, by simp only [Into.checkAll, b, b', List.append_nil], by simp only [Into.areTo, Into.to, beq_self_eq_true, Bool.true_and]; exact e'⟩

theorem shown_take : ∀ es : List Syntax.Expr, (∀ e ∈ es, Legal f c e) → Gives (fun us => Sames (es.map (exprNode f.text)) (Expr.nodes c.P.text c.root us) ∧ Expr.checkAll c us = [])
    (J.all ((es.map fun e => (Judge.exprId e, Judge.term f c e)).map fun (at_, p) => Judge.shown at_ p))
  | [], _ => gives_is ⟨trivial, rfl⟩
  | e :: es, g => by
    refine gives_map (gives_both (P := fun u => Same (exprNode f.text e) (.chain 0 (u.links c.P.text c.root)) ∧ u.check c none = [] ∧ u.ty ≠ .void)
      (gives_bind (g e (by simp) none) fun u h => ?_) (shown_take es fun e m => g e (by simp [m]))) ?_
    · split
      · exact gives_refused
      · rename_i v; exact gives_is ⟨h.1, h.2 none (.inl rfl), by simpa using v⟩
    · rintro ⟨u, us⟩ ⟨⟨a, b, v⟩, a', b'⟩
      exact ⟨⟨a, a'⟩, by simp only [Expr.checkAll, b, b', List.append_eq_nil_iff, need_nil, bne_iff_ne]; exact ⟨⟨trivial, v⟩, trivial⟩⟩

theorem legal_call {l k i : Syntax.Loc} {n : NameId} {as : List Syntax.Arg} (known : f.said = none) (own : Own c) (h : Clean f.text (.postfix l (.name k n) [.call i as]))
    (g : ∀ es : List Syntax.Expr, as = es.map .value → ∀ e ∈ es, Legal f c e) : Legal f c (.postfix l (.name k n) [.call i as]) := by
  intro want
  obtain ⟨h1, h2, h3, nm, _⟩ := h
  -- A call is the bare name and its arguments.
  have node {t : Expr} {es : List Syntax.Expr} {ps : List Node} (e : as = es.map .value) (x : c.P.text (f.name n) = f.text n)
      (s : Sames (es.map (exprNode f.text)) ps)
      (o : t.links c.P.text c.root = [.of k.id (.name (c.P.text (f.name n))), .of i.id .call ps]) :
      Same (exprNode f.text (.postfix l (.name k n) [.call i as])) (.chain 0 (t.links c.P.text c.root)) := by
    have : exprNode f.text (.postfix l (.name k n) [.call i as]) = .mk l.id false .chain [.mk k.id true (.name (f.text n)) [], .mk i.id true .call (es.map (exprNode f.text))] := by
      obtain ⟨id, a, b, d⟩ := l; cases h1
      simp only [exprNode, links, held, number, Unread.drops, linkNodes, made_whole h2, made_whole h3, List.cons_append, List.nil_append, Node.chain, chainId, e, arg_nodes, Bool.false_eq_true, ite_false]
    rw [this, o]
    exact ⟨rfl, rfl, nofun, ⟨nm, by rw [x], fun _ _ => rfl, trivial⟩, ⟨rfl, rfl, fun _ _ => rfl, s⟩, trivial⟩
  rw [Judge.term]
  simp only [Judge.chain, known, Judge.linkTerms, Term.valued, Judge.bareCall]
  split
  · nofun
  rename_i x
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at x
  split
  · rename_i pr
    simp only [beq_iff_eq] at pr
    refine gives_bind (holds_gives (values_hold as)) fun ps ⟨es, a, b⟩ => ?_
    subst b
    refine gives_map (shown_take es (g es a)) fun us ⟨s, k'⟩ => ⟨node a x s ?_, fun _ _ => ?_⟩
    · simp only [Expr.links, placed_at]
    · simp only [Expr.check, k', List.nil_append, need_nil, x, pr, beq_self_eq_true]
  · split
    · rename_i of g' b
      refine gives_bind (holds_gives (values_hold as)) fun ps ⟨es, a, b'⟩ => ?_
      subst b'
      have name := bare_name b
      have own := own _ _ _ b
      have whole (of : Callee) (fo : of.func = ⟨c.cls.id, g'.head.name⟩) (lo : of.links c.P.text c.root = [.of k.id (.name (c.P.text (f.name n)))])
          (ok : of.check c = []) : Gives (Taken' c want (exprNode f.text (.postfix l (.name k n) [.call i as])))
          ((Judge.arguments c i.id (g'.params.map (·.ty)) (es.map fun e => (Judge.exprId e, Judge.term f c e))).map fun us => .call (Judge.at_ c i.id) of us g'.ret) :=
        gives_map (arguments_take _ es (g es a)) fun us ⟨s, k', t⟩ => ⟨node a x s (by simp only [Expr.links, lo, placed_at, List.cons_append, List.nil_append]),
          fun _ _ => by simp only [Expr.check, ok, k', fo, own, List.nil_append, need_nil, t, beq_self_eq_true, Bool.and_self]⟩
      unfold Judge.ownCall
      cases g'.static <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> split
      · nofun
      · rename_i ok
        exact whole _ rfl (by simp only [Callee.links, Expr.links, dotted, placed_at, name]) (by simpa using ok)
      · nofun
      · rename_i ok
        exact whole _ rfl (by simp only [Callee.links, Owner.links, placed_at, name]) (by simpa using ok)
    · nofun

mutual

/-- Every answer for a small expression is a tree of it that the verifier takes. -/
theorem legal (known : f.said = none) (own : Own c) : ∀ e : Syntax.Expr, Small e → Clean f.text e → Legal f c e
  | .literal .., _, h => legal_literal h
  | .paren _ e, s, h => legal_paren s h.1 (legal known own e s h.2)
  | .unary _ _ e, s, h => legal_unary h.1 h.2 (legal known own e s h.2)
  | .binary _ e es, s, ⟨a, b, n, l, h, hs⟩ => legal_binary s.1 a b n l (legal known own e s.1 h) (legals known own es s.2 hs)
  | .postfix _ (.name ..) [.call _ as], s, h => legal_call known own h (legal_args known own as s h.2.2.2.2)

theorem legals (known : f.said = none) (own : Own c) : ∀ es : List (BinaryOp × Syntax.Expr), SmallOps es → CleanOps f.text es → ∀ x ∈ es, Small x.2 ∧ Legal f c x.2
  | (_, e) :: es, s, h, x, m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨s.1, legal known own e s.1 h.1⟩
    · exact legals known own es s.2 h.2 x m

theorem legal_args (known : f.said = none) (own : Own c) : ∀ as : List Syntax.Arg, SmallArgs as → CleanArgs f.text as →
    ∀ es : List Syntax.Expr, as = es.map .value → ∀ e ∈ es, Legal f c e
  | [], _, _, [], _, _, m => nomatch m
  | [], _, _, _ :: _, h, _, _ => nomatch h
  | .value e' :: as, s, c', e'' :: es, h, e, m => by
    simp only [List.map_cons, List.cons.injEq, Syntax.Arg.value.injEq] at h
    rcases List.mem_cons.mp m with rfl | m
    · rw [← h.1]; exact legal known own e' s.1 c'.1
    · exact legal_args known own as s.2 c'.2 es h.2 e m
  | .value _ :: _, _, _, [], h, _, _ => nomatch h
  | .named .. :: _, _, _, [], h, _, _ | .named .. :: _, _, _, _ :: _, h, _, _ => nomatch h

end

end Meaning.Proof
