/-
Any tree of the source that the verifier takes is the one that the function for an expression gives, to the last place and conversion.

`Meaning.Proof.Expr` says as much of the type alone, but for a reading that numbers names and classes in its own way. Here both see the
same program.
-/
import Meaning.Proof.Legal
import Meaning.Proof.Names

namespace Meaning.Proof
open Types (Ty NameId DeclId)
open SyntaxKinds (BinaryOp UnaryOp)

mutual

/-- The last number that there is stands for no node (`placed`), so none has it. No file has as many. -/
def Numbered : Syntax.Expr → Prop
  | .literal l _ => l.id ≠ 0xFFFFFFFF
  | .paren _ e => Numbered e
  | .unary l _ e => l.id ≠ 0xFFFFFFFF ∧ Numbered e
  | .binary _ e es => es.length < 2 ^ 32 ∧ Numbered e ∧ NumberedOps es
  | .postfix _ (.name k _) [.call i as] => k.id ≠ 0xFFFFFFFF ∧ i.id ≠ 0xFFFFFFFF ∧ NumberedArgs as
  | _ => True

def NumberedOps : List (BinaryOp × Syntax.Expr) → Prop
  | [] => True
  | (_, e) :: es => Numbered e ∧ NumberedOps es

def NumberedArgs : List Syntax.Arg → Prop
  | [] => True
  | .value e :: es | .named _ _ e :: es => Numbered e ∧ NumberedArgs es

end

variable {f : Fill} {c : Ctx}

/-- §1.4.2 -/
theorem placed_only {root id : UInt32} {l : At} (h : placed root l = id) (n : id ≠ 0xFFFFFFFF) : l = .node (id - root) := by
  cases l with
  | node i => simp only [placed] at h; subst h; rw [UInt32.add_comm, UInt32.add_sub_cancel]
  | _ => exact absurd h.symm n

/-- Every tree of `e` that the verifier takes is the one that the function gives. -/
def Only (f : Fill) (c : Ctx) (e : Syntax.Expr) : Prop :=
  ∀ want want' t, Same (exprNode f.text e) (.chain 0 (t.links c.P.text c.root)) → t.check c want = [] → (want' = want ∨ ¬ none' t) →
    Gives (· = t) ((Judge.term f c e).build want')

theorem only_literal {l : Syntax.Loc} {v : Syntax.Literal} (n : l.id ≠ 0xFFFFFFFF) : Only f c (.literal l v) := by
  intro want want' t s k w
  obtain ⟨h, s⟩ := form (by rw [links]) s (by simp)
  cases t <;> simp only [kind, reduceCtorEq, exists_const, or_self, Says.literal.injEq] at h
  subst h
  rename_i loc ty
  obtain rfl := placed_only (s.2.2.1 rfl rfl).symm n
  show Gives _ (Judge.literal c l.id v want')
  cases v <;> simp only [Expr.check, need_nil, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.false_eq_true] at k <;>
    simp only [Judge.literal]
  case none | null =>
    obtain rfl : want' = want := w.resolve_right (by simp [none'])
    obtain ⟨rfl, k⟩ := k
    simp only [k, ite_true]
    exact gives_is rfl
  case int => exact gives_is (by rw [k.1]; rfl)
  all_goals exact gives_is (by rw [k]; rfl)

theorem unary_builtin {op : UnaryOp} {t : Ty} (h : unaryTakes op t) : ∃ b, t = .builtin b := by
  cases op <;> cases t <;> simp [unaryTakes, Types.Ty.isNumber] at h <;> exact ⟨_, rfl⟩

theorem unary_answer {id : UInt32} {op : UnaryOp} {v : Expr} (h : unaryTakes op v.ty) :
    Judge.unary c id op v = .is (.unary (Judge.at_ c id) op (.mk v .same v.ty) v.ty) := by cases op <;> exact ite_eq_left h

theorem only_unary {l : Syntax.Loc} {op : UnaryOp} {e : Syntax.Expr} (n : l.id ≠ 0xFFFFFFFF) (ne : Numbered e) (small : Small e) (g : Only f c e) : Only f c (.unary l op e) := by
  intro want want' t s k w
  clear w
  obtain ⟨h, s'⟩ := form (by rw [links]) s (by simp)
  clear s
  cases t <;> simp only [kind, reduceCtorEq, exists_const, or_self, Says.unary.injEq] at h
  subst h
  rename_i loc e' ty
  obtain ⟨u, kd, to⟩ := e'
  obtain rfl := placed_only (s'.2.2.1 rfl rfl).symm n
  have s : Same (exprNode f.text e) (.chain 0 (u.links c.P.text c.root)) := s'.2.2.2.1
  rw [Expr.check.eq_def] at k
  simp only [List.append_eq_nil_iff, need_nil, Bool.and_eq_true, beq_iff_eq, Into.to, Into.from_] at k
  obtain ⟨k, ⟨a, rfl⟩, rfl⟩ := k
  show Gives _ ((Judge.unaryTerm c l.id op e (Judge.term f c e)).build want')
  simp only [Judge.unaryTerm, Term.valued]
  split
  · rename_i lk
    obtain ⟨h, s⟩ := form (by rw [links]) s (by simp)
    cases u <;> simp only [kind, reduceCtorEq, exists_const, or_self, Says.literal.injEq] at h
    subst h
    simp only [need_nil, Bool.and_eq_true, beq_iff_eq] at k
    obtain ⟨rfl, rfl⟩ := k
    obtain rfl := placed_only (s.2.2.1 rfl rfl).symm ne
    exact gives_is rfl
  · rename_i no
    have takes : unaryTakes op u.ty = true := by cases op <;> exact a
    split at k
    · rename_i x
      simp only [Into.mk.injEq] at x
      rw [x.1] at s
      obtain ⟨k, rfl⟩ := two_to_63 e small s
      exact absurd rfl (no k rfl)
    · simp only [Into.check, List.append_eq_nil_iff, need_nil, beq_iff_eq] at k
      refine gives_bind (g (some u.ty) none u s k.1 (.inr (not_none k.1 (unary_takes takes).2))) fun v e => ?_
      subst e
      have same : kd = .same := by
        obtain ⟨b, p⟩ := unary_builtin takes
        rw [p, conv_same] at k
        exact (Option.some.inj k.2).symm
      subst same
      rw [unary_answer takes]
      exact gives_is rfl

/-! ## A row of operators -/

theorem binary_loc {root : UInt32} {loc : At} {op : BinaryOp} {l r : Node} {i : UInt32} {n : Bool} {ops : List BinaryOp} {ps : List Node}
    (h : binaryNode root loc op l r = .mk i n (.binary ops) ps) : ∃ j : UInt32, loc = .operator (i - root) j ∧ j.toNat + 1 = ops.length := by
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
        obtain ⟨rfl, _, rfl, rfl⟩ := h
        exact ⟨_, by rw [a, back], by simp [b]⟩
      · simp [Node.of] at h
    · split at h
      · rename_i b
        simp only [beq_iff_eq] at b
        simp only [Node.of, Node.mk.injEq, Says.binary.injEq] at h
        obtain ⟨rfl, _, rfl, rfl⟩ := h
        exact ⟨0, by rw [b, back], rfl⟩
      · simp [Node.of] at h
  · simp only [Node.of, Node.mk.injEq, Says.binary.injEq] at h
    obtain ⟨rfl, _, rfl, rfl⟩ := h
    exact ⟨0, by rw [back], rfl⟩
  · simp [Node.of] at h

theorem joined_loc {op : BinaryOp} {l r t : Expr} {i : UInt32} {n : Bool} {ops : List BinaryOp} {ps : List Node} (j : Joined c op l r t)
    (h : Node.chain 0 (t.links c.P.text c.root) = .mk i n (.binary ops) ps) : ∃ j : UInt32, t.loc = .operator (i - c.root) j ∧ j.toNat + 1 = ops.length := by
  rcases j with ⟨loc, j, s, k, u, ty, rfl, _⟩ | ⟨loc, isOr, rfl, _⟩ <;> exact binary_loc (by simpa [Expr.links, Node.chain, Expr.loc] using h)

theorem binary_only {id i : UInt32} {op : BinaryOp} {l r t : Expr} (j : Joined c op l r t) (o : t.loc = .operator (id - c.root) i) :
    Gives (· = t) (Judge.binary c id i op l r) := by
  unfold Judge.binary
  simp only
  split
  · nofun
  · nofun
  iterate 2
    rcases j with ⟨loc, j, s, k, u, ty, rfl, hj, hk, hr⟩ | ⟨loc, isOr, rfl, e, x, y⟩
    · simp [row] at hr
    · simp only [Expr.loc] at o
      subst o
      simp only [x, y]
      cases isOr <;> simp at e <;> exact gives_is rfl
  · rename_i n1 n2 n3 n4
    rcases j with ⟨loc, j, s, k, u, ty, rfl, hj, hk, hr⟩ | ⟨_, _, rfl, e, _⟩
    · simp only [Expr.loc] at o
      subst o
      split
      · nofun
      · rw [hr]; simp only [hj, hk]; exact gives_is rfl
    · subst e; split at n3 <;> simp_all

theorem operands_only {id i : UInt32} {op : BinaryOp} {L R : Term} {l r t : Expr} (nl : L.new = false) (nr : R.new = false)
    (gl : Gives (· = l) (L.build none)) (gr : Gives (· = r) (R.build none)) (j : Joined c op l r t) (o : t.loc = .operator (id - c.root) i) :
    Gives (· = t) (Judge.operands c id i op L R) := by
  have two : Gives (· = t) (((L.build none).both (R.build none)).bind fun (a, b) => Judge.binary c id i op a b) :=
    gives_bind (gives_both gl gr) fun ⟨a, b⟩ ⟨x, y⟩ => by simp only at x y; subst x y; exact binary_only j o
  unfold Judge.operands
  simp only [nl, nr, Bool.false_and, Bool.false_eq_true, ite_false]
  repeat' split
  all_goals first | exact two | nofun

theorem row_numbered {t : Expr} {i : UInt32} {b : Bool} {ops : List BinaryOp} {ps : List Node}
    (h : Node.chain 0 (t.links c.P.text c.root) = .mk i b (.binary ops) ps) : b = true := by
  have numbered (loc op l r) : ∃ i s ps, binaryNode c.root loc op l r = .mk i true s ps := by
    unfold binaryNode; repeat' split
    all_goals exact ⟨_, _, _, rfl⟩
  have k := (link_of_node (t := t) (s := .binary ops) (by rw [h]; rfl) (by simp)).2
  cases t <;> simp only [kind, reduceCtorEq, exists_const, or_self] at k
  case binary loc op l r _ =>
    obtain ⟨_, _, _, e⟩ := numbered loc op (l.node c.P.text c.root) (r.node c.P.text c.root)
    exact (Node.mk.inj (e.symm.trans h)).2.1.symm
  case logic loc o l r =>
    obtain ⟨_, _, _, e⟩ := numbered loc (if o then .or else .and) (.chain 0 (l.links c.P.text c.root)) (.chain 0 (r.links c.P.text c.root))
    exact (Node.mk.inj (e.symm.trans h)).2.1.symm

theorem row_only {id : UInt32} {first : Syntax.Expr} (s0 : Small first) (g0 : Only f c first) (n : Nat) :
    ∀ (rest : List (BinaryOp × Syntax.Expr)) (t : Expr) (want : Option Ty) (b : Bool) (ps : List Node), rest.length = n → rest.length < 2 ^ 32 → rest ≠ [] →
      (∀ x ∈ rest, Small x.2 ∧ Only f c x.2) → Node.chain 0 (t.links c.P.text c.root) = .mk id b (.binary (rest.map (·.1))) ps →
      Sames (exprNode f.text first :: operandNodes f.text rest) ps → t.check c want = [] →
      Gives (· = t) (Judge.operators c id 0 (Judge.term f c first) (Judge.operandTerms f c rest)) := by
  induction n with
  | zero => intro rest _ _ _ _ h _ n; exact absurd (List.eq_nil_of_length_eq_zero h) n
  | succ n ih =>
    intro rest t want b ps len short ne good h s k
    obtain ⟨init, ⟨op, r⟩, rfl⟩ := (List.eq_nil_or_concat rest).resolve_left ne
    simp only [List.concat_eq_append] at *
    have ⟨sr, gr⟩ := good (op, r) (by simp)
    have new := parts_old c s0 (fun x m => (good x m).1) s
    rw [operand_nodes, List.map_append, ← List.cons_append] at s
    obtain ⟨op', l, r', kl, kr, j, shape⟩ := row_inv h new k
    obtain ⟨p, loc, place⟩ := joined_loc j h
    have loc : t.loc = .operator (id - c.root) (.ofNat init.length) := by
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
      exact operands_only (small_old first s0).1 (small_old r sr).1 (g0 none none l s1 kl (.inl rfl)) (gr none none r' s2 kr (.inl rfl)) j loc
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
            obtain ⟨_, _, _, _, _, _, x⟩ := row_inv e (by intro q m; simp only [List.mem_singleton] at m; subst m; exact (small_old (c := c) first s0).2 _ s1.1) kl
            rcases x with ⟨x, _⟩ | ⟨_, _, _, x, _⟩ <;> simp at x
          | cons => exact s1.2.elim
      rw [show (0 : UInt32) = .ofNat 0 from rfl, operators_snoc _ _ _ (by simpa using ne)]
      have := ih init l none true ps' (by simpa using len) (by simp at short; omega) ne (fun x m => good x (by simp [m])) e (by rw [operand_nodes]; exact s1) kl
      rw [operand_terms] at this
      refine gives_bind this fun v fv => ?_
      subst fv
      exact operands_only rfl (small_old r sr).1 (gives_is rfl) (gr none none r' s2 kr (.inl rfl)) j (by rw [loc]; simp)

/-! ## A call -/

theorem call_ids {l k i : Syntax.Loc} {n : NameId} {as : List Syntax.Arg} {a b : UInt32} {s1 s2 : Says} {p1 p2 : List Node}
    (h : Same (exprNode f.text (.postfix l (.name k n) [.call i as])) (.mk 0 false .chain [.of a s1 p1, .of b s2 p2])) : k.id = a ∧ i.id = b := by
  simp only [exprNode, links, held, linkNodes, List.cons_append, List.nil_append] at h
  split at h
  · obtain ⟨_, _, _, x, y, _⟩ := h
    rw [same_made x] at x
    rw [same_made y] at y
    exact ⟨x.2.2.1 rfl rfl, y.2.2.1 rfl rfl⟩
  · exact absurd h.2.2.2.1 not_broken

theorem arguments_only {id : UInt32} : ∀ (ts : List Ty) (es : List Syntax.Expr) (args : List Into), (∀ e ∈ es, Only f c e) →
    Sames (es.map (exprNode f.text)) (Into.nodes c.P.text c.root args) → Into.checkAll c args = [] → Into.areTo ts args →
    Gives (· = args) (Judge.arguments c id ts (es.map fun e => (Judge.exprId e, Judge.term f c e)))
  | [], [], [], _, _, _, _ => gives_is rfl
  | _, [], _ :: _, _, s, _, _ => s.elim
  | _, _ :: _, [], _, s, _, _ => s.elim
  | [], _, _ :: _, _, _, _, a => by simp [Into.areTo] at a
  | _ :: _, _, [], _, _, _, a => by simp [Into.areTo] at a
  | t :: ts, e :: es, .mk u k to :: args, g, s, h, a => by
    simp only [Into.areTo, Bool.and_eq_true, beq_iff_eq] at a
    obtain ⟨rfl, a⟩ := a
    simp only [Into.checkAll, Into.check, List.append_eq_nil_iff, need_nil, beq_iff_eq] at h
    refine gives_map (gives_both (P := (· = .mk u k to)) (gives_bind (g e (by simp) (some to) (some to) u s.1 h.1.1 (.inl rfl)) fun v e => ?_)
      (arguments_only ts es args (fun e m => g e (by simp [m])) s.2 h.2 a)) ?_
    · subst e; simp only [Judge.into, h.1.2]; exact gives_is rfl
    · rintro ⟨_, _⟩ ⟨x, y⟩; simp only at x y; rw [x, y]

theorem shown_only : ∀ (es : List Syntax.Expr) (args : List Expr), (∀ e ∈ es, Only f c e) → Sames (es.map (exprNode f.text)) (Expr.nodes c.P.text c.root args) →
    Expr.checkAll c args = [] → Gives (· = args) (J.all ((es.map fun e => (Judge.exprId e, Judge.term f c e)).map fun (at_, p) => Judge.shown at_ p))
  | [], [], _, _, _ => gives_is rfl
  | [], _ :: _, _, s, _ => s.elim
  | _ :: _, [], _, s, _ => s.elim
  | e :: es, u :: args, g, s, h => by
    simp only [Expr.checkAll, List.append_eq_nil_iff, need_nil, bne_iff_ne] at h
    refine gives_map (gives_both (P := (· = u)) (gives_bind (g e (by simp) none none u s.1 h.1.1 (.inl rfl)) fun v e => ?_)
      (shown_only es args (fun e m => g e (by simp [m])) s.2 h.2)) ?_
    · subst e; simp only [beq_iff_eq, h.1.2, ite_false]; exact gives_is rfl
    · rintro ⟨_, _⟩ ⟨x, y⟩; simp only at x y; rw [x, y]

theorem found_member {loc : At} {m : Member} {of : DeclId} {w : Declared} {o : Bool} (h : c.found loc m (.member of w) o = []) : of = m.of ∧ w.onClass = o := by
  simp only [Ctx.found, List.append_eq_nil_iff, need_nil, Bool.and_eq_true, beq_iff_eq] at h; exact h.1

/-- The function has no answer for a name of the language. -/
theorem own_quiet {Q : Expr → Prop} {id name : UInt32} {g : Func} {ps : List (UInt32 × Term)} (h : isPreset (c.P.text g.head.name) = true) :
    Gives Q (Judge.ownCall c id name g ps) := by
  unfold Judge.ownCall
  cases g.static <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> split
  · nofun
  · rename_i p
    simp only [Bool.not_eq_true', Bool.not_eq_false, List.isEmpty_iff, Callee.check, List.append_eq_nil_iff, need_nil, h, Bool.true_eq_false] at p
    exact p.1.2.2.elim
  · nofun
  · rename_i p
    simp only [Bool.not_eq_true', Bool.not_eq_false, List.isEmpty_iff, Callee.check, Owner.check, List.append_eq_nil_iff, need_nil, Bool.true_and, h, Bool.true_eq_false] at p
    exact p.1.2.elim

theorem only_call {l k i : Syntax.Loc} {n : NameId} {as : List Syntax.Arg} (known : f.said = none) (whole : c.P.isWhole) (own : Own c) (listed : Listed)
    (nk : k.id ≠ 0xFFFFFFFF) (ni : i.id ≠ 0xFFFFFFFF) (g : ∀ es : List Syntax.Expr, as = es.map .value → ∀ e ∈ es, Only f c e) :
    Only f c (.postfix l (.name k n) [.call i as]) := by
  intro want want' t s0 h _
  obtain ⟨isN, ps, t', s⟩ := call_links s0
  rw [Judge.term]
  simp only [Judge.chain, known, Judge.linkTerms, Term.valued, Judge.bareCall]
  split
  · nofun
  rename_i x
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at x
  have one {m : NameId} (e : c.P.text m = f.text n) : m = f.name n := text_inj whole isN e x
  split
  · rename_i pr
    simp only [beq_iff_eq] at pr
    refine gives_bind (holds_gives (values_hold as)) fun _ ⟨es, a, b⟩ => ?_
    subst a b
    rw [arg_nodes] at s
    cases t' with
    | static e _ => have := (callee_bare (.inl rfl) h).1; rw [e, pr, listed.1] at this; cases this
    | method e _ => have := (callee_bare (.inr ⟨_, rfl⟩) h).1; rw [e, pr, listed.1] at this; cases this
    | container => exact (no_container h).elim
    | make e =>
      simp only [Expr.check, List.append_eq_nil_iff, need_nil, e, pr, listed.1] at h
      exact absurd h.1.1.2 (by simp)
    | text e => simp only [Expr.check, List.append_eq_nil_iff, need_nil, e, pr, beq_iff_eq] at h; split at h <;> simp at h
    | packed e =>
      simp only [Expr.check, List.append_eq_nil_iff, e, pr, show packedNames.lookup "print" = none from rfl, need_nil, Bool.false_eq_true, and_false] at h
    | @print loc n' args e e' =>
      subst e'
      obtain ⟨a, b⟩ := call_ids s0
      obtain ⟨at_, m⟩ := n'
      obtain rfl := one e
      obtain rfl := placed_only a.symm nk
      obtain rfl := placed_only b.symm ni
      simp only [Expr.check, List.append_eq_nil_iff] at h
      exact gives_map (shown_only es _ (g es rfl) s h.1) fun _ e => by rw [e]; rfl
  · rename_i pr
    simp only [beq_iff_eq] at pr
    split
    · rename_i of g' b
      refine gives_bind (holds_gives (values_hold as)) fun _ ⟨es, a, b'⟩ => ?_
      subst a b'
      rw [arg_nodes] at s
      have name := bare_name b
      have mine := own _ _ _ b
      rw [name] at mine
      -- The tree that calls it, and what the function makes of it.
      have same {loc p : At} {u : Callee} {m : Member} {args : List Into} {ty : Ty} (h : (Expr.call loc u args ty).check c want = [])
          (e : u = .static p .bare m ∨ ∃ v, u = .method p (.here v) m) (e' : c.P.text m.name = f.text n)
          (s0 : Same (exprNode f.text (.postfix l (.name k n) [.call i (es.map .value)])) (.chain 0 ((Expr.call loc u args ty).links c.P.text c.root)))
          (s : Sames (es.map (exprNode f.text)) (Into.nodes c.P.text c.root args)) :
          Gives (· = .call loc u args ty) (Judge.ownCall c i.id k.id g' (es.map fun e => (Judge.exprId e, Judge.term f c e))) := by
        obtain ⟨_, ⟨what, w⟩, a, r⟩ := callee_bare e h
        obtain ⟨o, x⟩ := m
        obtain rfl := one e'
        rw [b] at w
        simp only [Found.member.injEq] at w
        obtain ⟨rfl, rfl⟩ := w
        have places : k.id = placed c.root p ∧ i.id = placed c.root loc := by
          rcases e with rfl | ⟨v, rfl⟩ <;> exact call_ids s0
        obtain rfl := placed_only places.1.symm nk
        obtain rfl := placed_only places.2.symm ni
        have run : u = if g'.static then .static (.node (k.id - c.root)) .bare ⟨of, f.name n⟩ else .method (.node (k.id - c.root)) (.here (.cls (.script c.cls.id) [])) ⟨of, f.name n⟩ := by
          simp only [Expr.check, List.append_eq_nil_iff] at h
          rcases e with rfl | ⟨v, rfl⟩
          · have h := h.1.1
            simp only [Callee.check, Owner.check, List.append_eq_nil_iff, b] at h
            have := (found_member h.1.1).2
            simp only [Declared.onClass] at this
            simp [this]
          · have h := h.1.1
            simp only [Callee.check, Expr.check, List.append_eq_nil_iff, b, need_nil, Bool.and_eq_true, beq_iff_eq] at h
            have := (found_member h.1.2.1).2
            simp only [Declared.onClass] at this
            simp [this, h.1.1.2]
        have whole (u' : Callee) (e : u' = u) (ok : of = c.cls.id) : Gives (· = Expr.call (.node (i.id - c.root)) u args ty)
            ((Judge.arguments c i.id (g'.params.map (·.ty)) (es.map fun e => (Judge.exprId e, Judge.term f c e))).map fun us => Expr.call (Judge.at_ c i.id) u' us g'.ret) := by
          obtain ⟨t1, rfl⟩ := r g' (by rw [ok]; exact mine)
          subst e
          exact gives_map (arguments_only _ es args (g es rfl) s a t1) fun _ e => by rw [e]; rfl
        unfold Judge.ownCall
        cases st : g'.static <;> rw [st] at run <;> simp only [Bool.false_eq_true, ite_true, ite_false] at run ⊢ <;> split
        · nofun
        · rename_i ok
          simp only [Bool.not_eq_true', Bool.not_eq_false, List.isEmpty_iff, Callee.check, List.append_eq_nil_iff, name, b] at ok
          have ok := (found_member ok.1.2.1).1
          exact whole _ (by rw [run, ok, name]; rfl) ok
        · nofun
        · rename_i ok
          simp only [Bool.not_eq_true', Bool.not_eq_false, List.isEmpty_iff, Callee.check, Owner.check, List.append_eq_nil_iff, name, b] at ok
          have ok := (found_member ok.1.1).1
          exact whole _ (by rw [run, ok, name]; rfl) ok
      have shut {loc : At} {n' : Name} {r : String} {means : TypeName} (h : c.isPath r loc [n'] means = []) (e : c.P.text n'.id = f.text n) : False := by
        obtain ⟨_, _, no⟩ := path_one h
        exact no _ _ (one e ▸ b)
      cases t' with
      | static e e' => subst e'; exact same h (.inl rfl) e s0 s
      | method e e' => subst e'; exact same h (.inr ⟨_, rfl⟩) e s0 s
      | container => exact (no_container h).elim
      | make e => simp only [Expr.check, List.append_eq_nil_iff] at h; exact (shut h.1.1.1.1.2 e).elim
      | print e => simp only [Expr.check, List.append_eq_nil_iff, need_nil, e, beq_iff_eq] at h; exact absurd h.2 pr
      | text e =>
        simp only [Expr.check, List.append_eq_nil_iff, need_nil, e, beq_iff_eq] at h
        have h := h.1.2
        refine own_quiet ?_
        rw [name, x]
        split at h
        · rw [h, isPreset, Bool.or_eq_true_iff]; exact .inr (by decide)
        · rw [h]; exact listed.2
      | packed e =>
        simp only [Expr.check, List.append_eq_nil_iff] at h
        have h := h.2
        split at h
        · simp only [List.append_eq_nil_iff] at h; exact (shut h.1 e).elim
        · simp at h
    · nofun

mutual

/-- A tree of a small expression that the verifier takes is the one that the function gives, if it gives any. -/
theorem only (known : f.said = none) (whole : c.P.isWhole) (own : Own c) (listed : Listed) : ∀ e : Syntax.Expr, Small e → Numbered e → Only f c e
  | .literal .., _, n => only_literal n
  | .paren _ e, s, n => fun want want' t s' k w => by rw [Judge.term]; exact only known whole own listed e s n want want' t (same_paren s').1 k w
  | .unary _ _ e, s, n => only_unary n.1 n.2 s (only known whole own listed e s n.2)
  | .binary l e es, s, n => by
    intro want want' t s' k _
    obtain ⟨_, s'⟩ := form (by rw [links]) s' (by simp)
    cases x : Node.chain 0 (t.links c.P.text c.root) with | mk i b o ps =>
    rw [x] at s'
    obtain ⟨_, rfl, i', s'⟩ := s'
    obtain rfl := i' rfl (row_numbered x)
    rw [Judge.term]
    by_cases ne : es = []
    · subst ne
      cases ps with
      | nil => exact s'.elim
      | cons p ps => cases ps with
        | nil =>
          obtain ⟨_, _, _, _, _, _, y⟩ := row_inv x (parts_old c s.1 (by simp) s') k
          rcases y with ⟨y, _⟩ | ⟨_, _, _, y, _⟩ <;> simp at y
        | cons => exact s'.2.elim
    · exact row_only s.1 (only known whole own listed e s.1 n.2.1) _ es t want b ps rfl n.1 ne (onlys known whole own listed es s.2 n.2.2) x s' k
  | .postfix _ (.name ..) [.call _ as], s, n => only_call known whole own listed n.1 n.2.1 (only_args known whole own listed as s n.2.2)

theorem onlys (known : f.said = none) (whole : c.P.isWhole) (own : Own c) (listed : Listed) : ∀ es : List (BinaryOp × Syntax.Expr), SmallOps es → NumberedOps es →
    ∀ x ∈ es, Small x.2 ∧ Only f c x.2
  | (_, e) :: es, s, h, x, m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨s.1, only known whole own listed e s.1 h.1⟩
    · exact onlys known whole own listed es s.2 h.2 x m

theorem only_args (known : f.said = none) (whole : c.P.isWhole) (own : Own c) (listed : Listed) : ∀ as : List Syntax.Arg, SmallArgs as → NumberedArgs as →
    ∀ es : List Syntax.Expr, as = es.map .value → ∀ e ∈ es, Only f c e
  | [], _, _, [], _, _, m => nomatch m
  | [], _, _, _ :: _, h, _, _ => nomatch h
  | .value e' :: as, s, c', e'' :: es, h, e, m => by
    simp only [List.map_cons, List.cons.injEq, Syntax.Arg.value.injEq] at h
    rcases List.mem_cons.mp m with rfl | m
    · rw [← h.1]; exact only known whole own listed e' s.1 c'.1
    · exact only_args known whole own listed as s.2 c'.2 es h.2 e m
  | .value _ :: _, _, _, [], h, _, _ => nomatch h
  | .named .. :: _, _, _, [], h, _, _ | .named .. :: _, _, _, _ :: _, h, _, _ => nomatch h

end

end Meaning.Proof
