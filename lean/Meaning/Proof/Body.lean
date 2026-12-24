/-
The same for a function: its head, and a body of expressions and `return`.
-/
import Meaning.Proof.Types

namespace Meaning.Proof
open Types (Ty NameId DeclId)

variable {f : Fill} {c d : Ctx}

/-! ## Statements -/

/-- What a function is to give is seen alike as well. -/
structure Inside (f : Fill) (c d : Ctx) : Prop extends Sight f c d where
  ret : c.ret = d.ret
  tells : c.said = d.said

/-- The statement is the only one, and the next one sees what it leaves alike. -/
theorem statement_only (I : Inside f c d) : ∀ (s : Syntax.Stmt) (t : Stmt), Judge.coveredStmt s → Same (stmtNode f.text s) (t.node d.P.text d.root) → Clear (t.check d).1 →
    Holds (fun x => x.1 = t ∧ Inside f x.2 (t.check d).2) (Judge.statement f c s)
  | .pass l, t, q, s, _ => by
    rw [stmtNode] at s; rw [same_made s] at s
    cases t <;> first | (have := s.2.1; simp only [reduceCtorEq] at this; done) | skip
    obtain rfl := placed_only (s.2.2.1 rfl rfl).symm (by simpa [Judge.coveredStmt, Judge.numberedNode] using q)
    exact ⟨by rw [at_same I.toSight], I⟩
  | .expr l e, t, q, s, k => by
    simp only [Judge.coveredStmt, Bool.and_eq_true] at q
    rw [stmtNode] at s; rw [same_made s] at s
    cases t <;> first | (have := s.2.1; simp only [reduceCtorEq] at this; done) | skip
    obtain rfl := placed_only (s.2.2.1 rfl rfl).symm (by simpa [Judge.numberedNode] using q.1)
    exact holds_map (fixed I.toSight e q.2 none none _ s.2.2.2.1 k (.inl rfl)) fun _ ⟨e, _⟩ => ⟨by simp only at e ⊢; rw [e, at_same I.toSight], I⟩
  | .return_ l none, t, q, s, k => by
    rw [stmtNode] at s; rw [same_made s] at s
    cases t <;> first | (have := s.2.1; simp only [reduceCtorEq] at this; done) | skip
    rename_i u
    obtain rfl := placed_only (s.2.2.1 rfl rfl).symm (by simpa [Judge.coveredStmt, Judge.numberedNode] using q)
    cases u with
    | some => exact s.2.2.2.elim
    | none =>
      simp only [Stmt.check, ne_eq, String.reduceEq, not_false_eq_true, clear_need] at k
      simp only [Judge.statement, Option.map_none, Judge.give, I.ret, k, ite_true]
      exact ⟨by rw [at_same I.toSight], I⟩
  | .return_ l (some e), t, q, s, k => by
    simp only [Judge.coveredStmt, Bool.and_eq_true] at q
    rw [stmtNode] at s; rw [same_made s] at s
    cases t <;> first | (have := s.2.1; simp only [reduceCtorEq] at this; done) | skip
    rename_i u
    obtain rfl := placed_only (s.2.2.1 rfl rfl).symm (by simpa [Judge.numberedNode] using q.1)
    cases u with
    | none => exact s.2.2.2.elim
    | some u =>
      obtain ⟨u, kd, to⟩ := u
      have s' : Same (exprNode f.text e) (.chain 0 (u.links d.P.text d.root)) := s.2.2.2.1
      clear s
      have g := fixed I.toSight e q.2
      refine holds_map (P := (· = .ret (.node (l.id - d.root)) (some (.mk u kd to)))) ?_ fun _ e => ⟨e, I⟩
      simp only [Option.map_some, Judge.give, Judge.numbered, I.ret, I.tells]
      simp only [Stmt.check] at k
      split at k
      · rename_i v
        simp only [v, ite_true]
        simp only [clear_append] at k
        obtain ⟨k, k'⟩ := k
        refine holds_bind (g none none u s' k (.inl rfl)) fun w ⟨e, _⟩ => ?_
        subst e
        split at k'
        · rename_i x
          simp only [ne_eq, String.reduceEq, not_false_eq_true, clear_need, Bool.and_eq_true, beq_iff_eq] at k' x
          obtain ⟨⟨y, rfl⟩, rfl⟩ := k'
          simp only [x, y, bne_self_eq_false, Bool.false_eq_true, ite_false, ite_true, at_same I.toSight]
          exact rfl
        · simp at k'
      · rename_i v
        simp only [v]
        simp only [Into.check, clear_append, ne_eq, String.reduceEq, not_false_eq_true, clear_need, beq_iff_eq, Into.to] at k
        obtain ⟨⟨a, b⟩, rfl⟩ := k
        refine holds_map (P := (· = .mk u kd d.ret)) (holds_bind (g (some d.ret) (some d.ret) u s' a (.inl rfl)) fun w ⟨e, _⟩ => ?_)
          fun _ e => by rw [e, at_same I.toSight]
        subst e
        simp only [Judge.into, I.hier, b]
        exact rfl

theorem check_place (d : Ctx) (t : Stmt) : (t.check d).2.P = d.P ∧ (t.check d).2.root = d.root := by
  cases t <;> try exact ⟨rfl, rfl⟩
  case ret v => cases v <;> exact ⟨rfl, rfl⟩
  case assign p _ => obtain ⟨s, _, steps⟩ := p; cases s <;> cases steps <;> exact ⟨rfl, rfl⟩

theorem body_only : ∀ (ss : List Syntax.Stmt) (ts : List Stmt) {c d : Ctx}, Inside f c d → ss.all Judge.coveredStmt →
    Sames (ss.map (stmtNode f.text)) (ts.map (Stmt.node d.P.text d.root)) → Clear (checkBody d ts) → Holds (· = ts) (Judge.body f c ss)
  | [], [], _, _, _, _, _, _ => rfl
  | [], _ :: _, _, _, _, _, s, _ => s.elim
  | _ :: _, [], _, _, _, _, s, _ => s.elim
  | s :: ss, t :: ts, c, d, I, q, m, k => by
    simp only [List.all_cons, Bool.and_eq_true] at q
    simp only [checkBody, clear_append] at k
    refine holds_bind (statement_only I s t q.1 m.1 k.1) fun ⟨u, c'⟩ ⟨a, I'⟩ => ?_
    simp only at a I' ⊢
    subst a
    obtain ⟨p, r⟩ := check_place d u
    exact holds_map (body_only ss ts I' q.2 (by rw [p, r]; exact m.2) k.2) fun _ e => by rw [e]

/-! ## Heads -/

theorem sames_append {b b' : List Node} : ∀ {a a' : List Node}, Sames (a ++ b) (a' ++ b') → a.length = a'.length → Sames a a' ∧ Sames b b'
  | [], [], h, _ => ⟨trivial, h⟩
  | _ :: _, _ :: _, h, e => ⟨⟨h.1, (sames_append h.2 (Nat.succ.inj e)).1⟩, (sames_append h.2 (Nat.succ.inj e)).2⟩

theorem same_held {l : Syntax.Loc} {xs ys zs : List Node} (h : Sames (held l xs ++ ys) zs) : held l xs = xs := by
  unfold held at h ⊢
  split at h
  · rfl
  · cases zs with
    | nil => exact h.elim
    | cons => exact absurd h.1 not_broken

theorem zero_place (id : UInt32) : id - 0 = id := by
  apply UInt32.toNat_inj.mp; simp

/-- A name that the program has a number for. -/
def Known (f : Fill) (c : Ctx) (has : NameId → Bool) : Prop := ∀ x, has x → c.P.text (f.name x) = f.text x

theorem covered_param {has : NameId → Bool} {p : Syntax.Param} (h : Judge.coveredParam has p) :
    ∃ loc x type, p = .mk loc false (some x) type false false none ∧ Judge.numberedNode loc ∧ has x.name ∧ type.all Judge.coveredType := by
  unfold Judge.coveredParam at h
  split at h
  · simp only [Bool.and_eq_true] at h; exact ⟨_, _, _, rfl, h.1.1, h.1.2, h.2⟩
  · cases h

/-- The parameters of a function whose types are written. Without a type there is no answer, and the verifier takes none either (`needs`). -/
theorem params_only (O : Outer f c d) (r : d.root = 0) {has : NameId → Bool} (K : Known f c has) : ∀ (ps : List Syntax.Param) (qs : List Param), ps.all (Judge.coveredParam has) →
    Sames (ps.map (paramNode f.text)) (qs.map fun p => .of (placed 0 p.loc) (.param (d.P.text p.name) p.type.isSome) (p.type.map (Written.node d.P.text 0)).toList) →
    (∀ q ∈ qs, Clear (d.typed q.type q.ty) ∧ q.type.isSome) → Holds (· = qs) (J.all (ps.map (Judge.param f c)))
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, s, _ => s.elim
  | _ :: _, [], _, s, _ => s.elim
  | p :: ps, q :: qs, a, s, k => by
    simp only [List.all_cons, Bool.and_eq_true] at a
    have this : Holds (· = q) (Judge.param f c p) := by
      obtain ⟨loc, x, type, rfl, a1, a2, a3⟩ := covered_param a.1
      obtain ⟨k1, k2⟩ := k q (by simp)
      have s : Same (paramNode f.text (.mk loc false (some x) type false false none)) (.of (placed 0 q.loc) (.param (d.P.text q.name) q.type.isSome)
        (q.type.map (Written.node d.P.text 0)).toList) := s.1
      simp only [paramNode, Option.isSome_none, Bool.or_false, Bool.false_eq_true, ite_false] at s
      rw [same_made s] at s
      obtain ⟨nx, e, i, s⟩ := s
      simp only [Says.param.injEq, k2] at e
      obtain ⟨at_, name, type', ty⟩ := q
      obtain rfl := placed_only (i rfl rfl).symm (by simpa [Judge.numberedNode] using a1)
      obtain rfl : name = f.name x.name := text_inj O.whole nx e.1.symm (by rw [← O.text]; exact K _ a2)
      cases type with
      | none => simp at e
      | some t => cases type' with
        | none => cases k2
        | some w =>
          exact holds_map (typed_only O (by simpa using a3) (by rw [r]; exact s.1) k1) fun _ e => by simp only at e; rw [e, zero_place]
    exact holds_map (holds_both this (params_only O r K ps qs a.2 s.2 fun q m => k q (by simp [m]))) fun ⟨v, vs⟩ ⟨a, b⟩ => by simp only at a b; rw [a, b]

/-- What the verifier has seen of a function that overrides none and that the engine does not call. -/
structure Taken (d : Ctx) (g : Func) : Prop where
  params : ∀ q ∈ g.params, Clear (d.typed q.type q.ty) ∧ q.type.isSome
  ret : Clear (d.typed g.type g.ret)
  none : g.type.isSome ∨ g.ret = .void
  body : Clear (checkBody { d with root := g.root, self := !g.static, ret := g.ret, func := some g.head.name, said := g.type.isSome
                                   locals := g.params.map fun p => (p.name, p.ty, true) } g.body)
  returns : (g.ret == .void || g.body.any fun | .ret .. => true | _ => false) = true

theorem taken {g : Func} (o : d.overridden g = .none) (e : d.engineCalls (d.P.text g.head.name) = false) (b : d.P.isBeyond d.cls.id = false) (k : Clear (d.function g)) : Taken d g := by
  unfold Ctx.function at k
  simp only [o, ite_self, e, b, Option.bind_none, Option.map_none, Option.isSome_none, Bool.or_false, Bool.false_eq_true, ite_false, clear_append, ne_eq, String.reduceEq,
    not_false_eq_true, clear_need, clear_unless, clear_flat, or_false] at k
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, p⟩, t⟩, -⟩, r⟩, n⟩, -⟩, -⟩, -⟩, b⟩, ret⟩ := k
  simp only [Bool.or_eq_true, beq_iff_eq] at n
  refine ⟨fun q m => ⟨(p q m).1, ?_⟩, r, by simpa using n, b, ret⟩
  obtain ⟨i, e⟩ : ∃ i, (q, i) ∈ g.params.zipIdx := by simpa [List.mem_zipIdx_iff_getElem?] using List.mem_iff_getElem?.mp m
  simpa using List.all_eq_true.mp t _ e

/-- The parts of the source of a function. -/
theorem func_parts {loc : Syntax.Loc} {pub static : Bool} {x : Syntax.Ident} {ps : List Syntax.Param} {l b : Syntax.Loc} {ret : Option Syntax.TypeExpr}
    {ss : List Syntax.Stmt} {g : Func}
    (h : Sames (itemNode f.text (.func loc none pub static false (some x) none (.present l ps) ret (some (.present b ss)))) [g.node d.P.text]) :
    d.P.text g.head.name = f.text x.name ∧ isName (f.text x.name) ∧ pub = g.head.pub ∧ static = g.static ∧ g.head.annotations = [] ∧ loc.id = placed 0 g.head.loc ∧
      b.id = g.root ∧ ret.isSome = g.type.isSome ∧
      Sames (ps.map (paramNode f.text)) (g.params.map fun p => .of (placed 0 p.loc) (.param (d.P.text p.name) p.type.isSome) (p.type.map (Written.node d.P.text 0)).toList) ∧
      Sames (typeNode? f.text ret) (g.type.map (Written.node d.P.text 0)).toList ∧ Sames (ss.map (stmtNode f.text)) (g.body.map (Stmt.node d.P.text g.root)) := by
  obtain ⟨h, _⟩ := h
  simp only [annotationNodes, Bool.false_or, Option.isSome_none, Bool.false_eq_true, ite_false, List.append_nil, List.nil_append, List.length_nil] at h
  rw [same_made h] at h
  obtain ⟨sound, e, i, s⟩ := h
  simp only [Says.func.injEq] at e
  obtain ⟨n, pb, st, a, len, ty⟩ := e
  have a : g.head.annotations = [] := List.eq_nil_of_length_eq_zero a.symm
  simp only [a, notes, List.map_nil, List.nil_append, List.append_assoc] at s
  rw [same_held s] at s
  obtain ⟨s1, s⟩ := sames_append s (by simpa using len)
  obtain ⟨s2, s3⟩ := sames_append s (by revert ty; cases ret <;> cases g.type <;> simp [typeNode?])
  have s3 := s3.1
  rw [blockNode] at s3
  rw [same_made s3] at s3
  exact ⟨n.symm, by simpa [Says.sound, spelled, Unread.drops] using sound, pb, st, a, i rfl rfl, s3.2.2.1 rfl rfl, ty, s1, s2, s3.2.2.2⟩

/-- The head of a function is the only one, and the statements of its body are those of the source. -/
theorem header_only (O : Outer f c d) (r : d.root = 0) (open_ : f.open_ = false) {has : NameId → Bool} (K : Known f c has) (calls : ∀ x, c.engineCalls x = d.engineCalls x) {item : Syntax.Item}
    (q : Judge.coveredItem has item) {g : Func} (s : Sames (itemNode f.text item) [g.node d.P.text]) (piece : g.piece = d.P.text g.head.name)
    (k : d.engineCalls (d.P.text g.head.name) = false → Taken d g) :
    ∃ h ss, Judge.declared f c [] item = some h ∧ Holds (fun i => i = .func { g with body := [] } ss ∧ ss.all Judge.coveredStmt ∧ Taken d g ∧
      Sames (ss.map (stmtNode f.text)) (g.body.map (Stmt.node d.P.text g.root))) h := by
  unfold Judge.coveredItem at q
  split at q
  · rename_i loc pub static x lp ps ret lb ss
    simp only [Bool.and_eq_true] at q
    obtain ⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩ := q
    obtain ⟨n, nx, pb, st, an, i, i', ty, s1, s2, s3⟩ := func_parts s
    by_cases no : c.engineCalls (f.text x.name) = true
    · exact ⟨.unsettled s!"the engine calls {f.text x.name}" loc.id, ss, by
        simp only [Judge.declared, Judge.header, no, Bool.false_eq_true, ite_false, ite_true]; rfl, trivial⟩
    refine ⟨_, ss, by
      simp only [Judge.declared, Judge.header, no, Bool.false_eq_true, ite_false, Option.map_some]; rfl, ?_⟩
    rw [calls, ← n] at no
    have k := k (by simpa using no)
    have res : Holds (· = (g.type, g.ret)) (Judge.result f c x loc.id ret) := by
      cases ret with
      | none =>
        have w : g.type = none := by simpa using ty.symm
        simp only [Judge.result, O.said, open_, Bool.false_eq_true, ite_false]
        show _ = _
        rw [w, k.none.resolve_left (by simp [w])]
      | some t => cases w : g.type with
        | none => rw [w] at ty; cases ty
        | some w' =>
          have kr := k.ret
          rw [w] at s2 kr
          exact holds_map (typed_only O (by simpa using q4) (by rw [r]; exact s2.1) kr) fun _ e => by subst e; rfl
    refine holds_map (holds_map (holds_both (P := (· = [])) rfl (holds_both (params_only O r K ps g.params q3 s1 k.params) res)) (Q := (· = { g with body := [] })) fun ⟨_, vs, v⟩ ⟨a, b, e⟩ => ?_)
      fun _ e => ⟨by subst e; rfl, q5, k, s3⟩
    simp only at a b e
    subst a b e
    obtain ⟨⟨at_, name, pub', an'⟩, piece', static', params, type, ret', root, body⟩ := g
    simp only at n pb st an i i' piece
    subst pb st an i' piece
    obtain rfl := placed_only i.symm (by simpa [Judge.numberedNode] using q1)
    obtain rfl : name = f.name x.name := text_inj O.whole nx n (by rw [← O.text]; exact K _ q2)
    rw [zero_place, n]
    simp
  · cases q

/-- The body is the only one, and where the function refuses it no program has it without a breach. -/
theorem filled_only {g : Func} {ss : List Syntax.Stmt} (o : c.overridden { g with body := [] } = .none) (q : ss.all Judge.coveredStmt) (k : Taken d g)
    (s : Sames (ss.map (stmtNode f.text)) (g.body.map (Stmt.node d.P.text g.root)))
    (S : Sight f { c with root := g.root, self := !g.static, ret := g.ret, func := some g.head.name, said := g.type.isSome
                          locals := g.params.map fun p => (p.name, p.ty, true) }
      { d with root := g.root, self := !g.static, ret := g.ret, func := some g.head.name, said := g.type.isSome
               locals := g.params.map fun p => (p.name, p.ty, true) }) :
    Holds (· = g) (Judge.filledBody f c { g with body := [] } ss) := by
  simp only [Judge.filledBody, o, Bool.or_false]
  refine holds_bind (body_only ss g.body ⟨S, rfl, rfl⟩ q s k.body) fun us e => ?_
  subst e
  split
  · exact rfl
  · rename_i no; exact no k.returns

end Meaning.Proof
