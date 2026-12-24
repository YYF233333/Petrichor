/-
The same for a function: its head, and a body of expressions and `return`.
-/
import Meaning.Judge.File
import Meaning.Proof.Call
import Meaning.Proof.Types

namespace Meaning.Proof
open Types (Ty NameId DeclId)

variable {f : Fill} {c d : Ctx}

/-! ## Statements -/

/-- The statements that the theorem is about. -/
def SmallStmt : Syntax.Stmt → Prop
  | .expr _ e | .return_ _ (some e) => Small e
  | .return_ _ none | .pass _ => True
  | _ => False

/-- §3.2.2f -/
def returns : Stmt → Bool
  | .ret .. => true
  | _ => false

/-- What a function is to give is known alike. -/
structure AgreeBody (f : Fill) (c d : Ctx) : Prop extends Agree f c d where
  ret : c.ret = d.ret
  known : c.said = d.said
  whole : plain d.ret

theorem statement_fit (A : AgreeBody f c d) : ∀ (s : Syntax.Stmt) (t : Stmt), SmallStmt s → Same (stmtNode f.text s) (t.node d.P.text d.root) → (t.check d).1 = [] →
    (t.check d).2 = d ∧ Holds (fun x => x.2 = c ∧ returns x.1 = returns t) (Judge.statement f c s)
  | .pass l, t, _, s, _ => by
    have := s.says.2
    rw [stmtNode] at s
    have m := same_made s
    simp only [stmtNode, m, says] at this
    cases t <;> simp only [Stmt.node, Node.of, reduceCtorEq] at this
    exact ⟨rfl, rfl, rfl⟩
  | .expr l e, t, small, s, k => by
    have := s.says.2
    rw [stmtNode] at s
    have m := same_made s
    rw [m] at s
    simp only [stmtNode, m, says] at this
    cases t <;> simp only [Stmt.node, Node.of, reduceCtorEq] at this
    rename_i loc u
    exact ⟨rfl, holds_map (good A.toAgree e small none none u rfl s.2.2.2.1 k (.inl rfl)) fun _ _ => ⟨rfl, rfl⟩⟩
  | .return_ l e, t, small, s, k => by
    have := s.says.2
    rw [stmtNode] at s
    have m := same_made s
    rw [m] at s
    simp only [stmtNode, m, says] at this
    cases t <;> simp only [Stmt.node, Node.of, reduceCtorEq] at this
    rename_i loc u
    have s := s.2.2.2
    refine ⟨by cases u <;> rfl, holds_map (P := fun x => returns x = true) ?_ fun _ h => ⟨rfl, h⟩⟩
    cases e with
    | none => cases u with
      | some => exact s.elim
      | none =>
        simp only [Stmt.check, need_nil, beq_iff_eq] at k
        simp only [Option.map_none, Judge.give, A.ret, k]
        exact rfl
    | some e => cases u with
      | none => exact s.elim
      | some u =>
        obtain ⟨u, kind, to⟩ := u
        have s' : Same (exprNode f.text e) (.chain 0 (u.links d.P.text d.root)) := s.1
        clear s
        have g := good A.toAgree e small
        simp only [Option.map_some, Judge.give, Judge.numbered, A.ret, A.known]
        simp only [Stmt.check] at k
        split at k
        · rename_i v
          simp only [v, ite_true]
          simp only [List.append_eq_nil_iff, need_nil, Bool.and_eq_true] at k
          refine holds_bind (g none none u rfl s' k.1 (.inl rfl)) fun w ⟨a, _⟩ => ?_
          rw [a, k.2.1.1.1, k.2.1.1.2]
          exact rfl
        · rename_i v
          simp only [v]
          simp only [Into.check, List.append_eq_nil_iff, need_nil, beq_iff_eq] at k
          obtain ⟨⟨a, b⟩, e⟩ := k
          simp only [Into.to] at e
          subst e
          refine holds_map (holds_bind (P := Fits u) (g (some d.ret) (some d.ret) u A.whole s' a (.inl rfl)) fun w ⟨x, y⟩ => ?_) (P := fun _ => True) fun _ _ => rfl
          simp only [Judge.into, x, conv_plain c.H d.H {} _ _ y A.whole, b]
          trivial

theorem body_fit (A : AgreeBody f c d) : ∀ (ss : List Syntax.Stmt) (ts : List Stmt), (∀ s ∈ ss, SmallStmt s) → Sames (ss.map (stmtNode f.text)) (ts.map (Stmt.node d.P.text d.root)) →
    checkBody d ts = [] → Holds (fun us => us.any returns = ts.any returns) (Judge.body f c ss)
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, s, _ => s.elim
  | _ :: _, [], _, s, _ => s.elim
  | s :: ss, t :: ts, small, m, k => by
    simp only [checkBody, List.append_eq_nil_iff] at k
    obtain ⟨e, h⟩ := statement_fit A s t (small s (by simp)) m.1 k.1
    rw [e] at k
    refine holds_bind h fun ⟨u, c'⟩ ⟨a, b⟩ => ?_
    simp only at a b
    rw [a]
    exact holds_map (body_fit A ss ts (fun s m => small s (by simp [m])) m.2 k.2) fun us h => by simp only [List.any_cons, h, b]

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

/-- What is known alike of a parameter. -/
theorem params_fit (T : AgreeTypes f c d) : ∀ (ps : List Syntax.Param) (qs : List Param),
    Sames (ps.map (paramNode f.text)) (qs.map fun p => .of (placed 0 p.loc) (.param (d.P.text p.name) p.type.isSome) (p.type.map (Written.node d.P.text 0)).toList) →
    (∀ q ∈ qs, d.typed q.type q.ty = [] ∧ q.type.isSome) → Holds (fun vs => vs.map (·.ty) = qs.map (·.ty) ∧ ∀ v ∈ vs, plain v.ty) (J.all (ps.map (Judge.param f c)))
  | [], [], _, _ => ⟨rfl, by simp⟩
  | [], _ :: _, s, _ => s.elim
  | _ :: _, [], s, _ => s.elim
  | p :: ps, q :: qs, s, k => by
    have this : Holds (fun v => v.ty = q.ty ∧ plain v.ty) (Judge.param f c p) := by
      obtain ⟨loc, rest, x, type, inferred, elided, default⟩ := p
      have ⟨k1, k2⟩ := k q (by simp)
      unfold Judge.param
      split
      · rename_i e
        simp only [Syntax.Param.mk.injEq] at e
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
        have s := s.1
        simp only [paramNode, Option.isSome_none, Bool.or_false, Bool.false_eq_true, ite_false] at s
        rw [same_made s] at s
        obtain ⟨_, e, _, s⟩ := s
        simp only [Says.param.injEq, k2] at e
        cases type with
        | none => simp at e
        | some t => cases w : q.type with
          | none => rw [w] at k2; cases k2
          | some w' =>
            rw [w] at s k1
            exact holds_map (typed_fit T s.1 k1) fun v ⟨a, b⟩ => ⟨a, by show plain v.2; rw [a]; exact b⟩
      · trivial
    exact holds_map (holds_both this (params_fit T ps qs s.2 fun q m => k q (by simp [m]))) fun ⟨v, vs⟩ ⟨⟨a, b⟩, a', b'⟩ =>
      ⟨by simp only at a a'; simp only [List.map_cons, a, a'], fun u m => (List.mem_cons.mp m).elim (· ▸ b) (b' u)⟩

/-- What the head of a function says alike. -/
structure Alike' (f : Fill) (d : Ctx) (x : Syntax.Ident) (g g' : Func) : Prop where
  name : g.head.name = f.name x.name
  text : d.P.text g'.head.name = f.text x.name
  static : g.static = g'.static
  params : g'.params.map (·.ty) = g.params.map (·.ty)
  plain : ∀ p ∈ g.params, plain p.ty
  ret : g'.ret = g.ret
  known : g.type.isSome = g'.type.isSome
  whole : Proof.plain g.ret

/-- What the verifier has seen of a function that overrides none. -/
structure Taken (d : Ctx) (g : Func) : Prop where
  params : ∀ q ∈ g.params, d.typed q.type q.ty = [] ∧ q.type.isSome
  ret : d.typed g.type g.ret = []
  none : g.type.isSome ∨ g.ret = .void
  body : checkBody { d with root := g.root, self := !g.static, ret := g.ret, func := some g.head.name, said := g.type.isSome
                            locals := g.params.map fun p => (p.name, p.ty, true) } g.body = []
  returns : g.ret = .void ∨ g.body.any returns

theorem taken {g : Func} (o : d.overridden g = .none) (k : d.function g = []) : Taken d g := by
  unfold Ctx.function at k
  simp only [o, ite_self, Option.bind_none, Option.map_none, Option.isSome_none, Bool.or_false, List.append_eq_nil_iff, need_nil] at k
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, p⟩, t⟩, -⟩, r⟩, n⟩, -⟩, -⟩, -⟩, b⟩, ret⟩ := k
  simp only [List.flatMap_eq_nil_iff, List.append_eq_nil_iff] at p
  simp only [Bool.or_eq_true, beq_iff_eq] at n ret
  refine ⟨fun q m => ⟨(p q m).1, ?_⟩, r, by simpa using n, b, ret.imp_right fun h => ?_⟩
  · obtain ⟨i, e⟩ : ∃ i, (q, i) ∈ g.params.zipIdx := by simpa [List.mem_zipIdx_iff_getElem?] using List.mem_iff_getElem?.mp m
    simpa using List.all_eq_true.mp t _ e
  · exact h

/-- The parts of the source of a function. -/
theorem func_parts {loc : Syntax.Loc} {pub static : Bool} {x : Syntax.Ident} {ps : List Syntax.Param} {l b : Syntax.Loc} {ret : Option Syntax.TypeExpr}
    {ss : List Syntax.Stmt} {g : Func}
    (h : Sames (itemNode f.text (.func loc none pub static false (some x) none (.present l ps) ret (some (.present b ss)))) [g.node d.P.text]) :
    d.P.text g.head.name = f.text x.name ∧ isName (f.text x.name) ∧ static = g.static ∧ ret.isSome = g.type.isSome ∧
      Sames (ps.map (paramNode f.text)) (g.params.map fun p => .of (placed 0 p.loc) (.param (d.P.text p.name) p.type.isSome) (p.type.map (Written.node d.P.text 0)).toList) ∧
      Sames (typeNode? f.text ret) (g.type.map (Written.node d.P.text 0)).toList ∧ Sames (ss.map (stmtNode f.text)) (g.body.map (Stmt.node d.P.text g.root)) := by
  obtain ⟨h, _⟩ := h
  simp only [annotationNodes, Bool.false_or, Option.isSome_none, Bool.false_eq_true, ite_false, List.append_nil, List.nil_append, List.length_nil] at h
  rw [same_made h] at h
  obtain ⟨sound, e, _, s⟩ := h
  simp only [Says.func.injEq] at e
  obtain ⟨n, _, st, a, len, ty⟩ := e
  have a : g.head.annotations = [] := List.eq_nil_of_length_eq_zero a.symm
  simp only [a, notes, List.map_nil, List.nil_append, List.append_assoc] at s
  rw [same_held s] at s
  obtain ⟨s1, s⟩ := sames_append s (by simpa using len)
  obtain ⟨s2, s3⟩ := sames_append s (by revert ty; cases ret <;> cases g.type <;> simp [typeNode?])
  refine ⟨n.symm, by simpa [Says.sound, spelled, Unread.drops] using sound, st, ty, s1, s2, ?_⟩
  have s3 := s3.1
  rw [blockNode] at s3
  rw [same_made s3] at s3
  exact s3.2.2.2

/-- The functions that the theorem is about. The annotations of the slice are left out, as they say nothing of a body. -/
def SmallItem : Syntax.Item → Prop
  | .func _ none _ _ _ _ _ _ _ body => ∀ l ss, body = some (.present l ss) → ∀ s ∈ ss, SmallStmt s
  | _ => False

/-- Where the function gives an answer for the head, it says the same as the reading's, and the bodies are the same source. -/
theorem header_fit (T : AgreeTypes f c d) (known : f.open_ = false) {way : List String} {item : Syntax.Item} (small : SmallItem item) {g' : Func}
    (s : Sames (itemNode f.text item) [g'.node d.P.text]) (k : Taken d g') :
    ∃ h ss x, Judge.declared f c way item = some h ∧ (∀ s ∈ ss, SmallStmt s) ∧
      Holds (fun i => ∃ g, i = .func g ss ∧ Alike' f d x g g' ∧ isName (f.text x.name) ∧ Sames (ss.map (stmtNode f.text)) (g'.body.map (Stmt.node d.P.text g'.root))) h := by
  cases item <;> try exact small.elim
  rename_i loc notes pub static async name tps params ret body
  cases notes with
  | some => exact small.elim
  | none =>
  -- Any other form has no answer.
  have none' {w n} (h : Judge.header f c way (.func loc none pub static async name tps params ret body) = some (.unsettled w n)) :
      ∃ h ss x, Judge.declared f c way (.func loc none pub static async name tps params ret body) = some h ∧ (∀ s ∈ ss, SmallStmt s) ∧
        Holds (fun i => ∃ g, i = .func g ss ∧ Alike' f d x g g' ∧ isName (f.text x.name) ∧ Sames (ss.map (stmtNode f.text)) (g'.body.map (Stmt.node d.P.text g'.root))) h := by
    refine ⟨.unsettled w n, [], ⟨0, 0⟩, ?_, by simp, trivial⟩
    rcases body with _ | _ | _ <;> (simp only [Judge.declared, h]; rfl)
  cases name with
  | none => exact none' rfl
  | some x => cases tps with
  | some => exact none' rfl
  | none => cases params with
  | missing => exact none' rfl
  | present l ps => cases body with
  | none => exact none' rfl
  | some b => cases b with
  | missing => exact none' rfl
  | present b ss => cases async with
  | true => exact none' rfl
  | false =>
    obtain ⟨n, nm, st, ty, s1, s2, s3⟩ := func_parts s
    refine ⟨_, ss, x, rfl, small b ss rfl, ?_⟩
    have res : Holds (fun v => v.2 = g'.ret ∧ plain v.2 ∧ v.1.isSome = g'.type.isSome) (Judge.result f c x loc.id ret) := by
      cases ret with
      | none =>
        have w : g'.type = none := by simpa using ty.symm
        simp only [Judge.result, T.said, known, Bool.false_eq_true, ite_false]
        exact ⟨(k.none.resolve_left (by simp [w])).symm, rfl, by simp [w]⟩
      | some t => cases w : g'.type with
        | none => rw [w] at ty; cases ty
        | some w' =>
          have kr := k.ret
          rw [w] at s2 kr
          exact holds_map (typed_fit T s2.1 kr) fun v ⟨a, b⟩ => ⟨a, by show plain v.2; rw [a]; exact b, rfl⟩
    refine holds_map (P := fun g => Alike' f d x g g') ?_ fun g a => ⟨g, rfl, a, nm, s3⟩
    refine holds_map (holds_both (P := fun a => a = []) rfl (holds_both (params_fit T ps g'.params s1 k.params) res)) fun ⟨_, vs, v⟩ ⟨_, ⟨a, b⟩, a', b', c'⟩ => ?_
    exact ⟨rfl, n, st, a.symm, b, a'.symm, c', b'⟩

/-- A body is refused by the function only where the verifier takes no reading of it. -/
theorem filled_fit {x : Syntax.Ident} {g g' : Func} {ss : List Syntax.Stmt} (a : Alike' f d x g g') (o : c.overridden g = .none) (small : ∀ s ∈ ss, SmallStmt s)
    (s : Sames (ss.map (stmtNode f.text)) (g'.body.map (Stmt.node d.P.text g'.root))) (k : Taken d g')
    (A : Agree f { c with root := g.root, self := !g.static, ret := g.ret, func := some g.head.name, said := g.type.isSome
                          locals := g.params.map fun p => (p.name, p.ty, true) }
      { d with root := g'.root, self := !g'.static, ret := g'.ret, func := some g'.head.name, said := g'.type.isSome
               locals := g'.params.map fun p => (p.name, p.ty, true) }) :
    Holds (fun _ => True) (Judge.filledBody f c g ss) := by
  unfold Judge.filledBody
  simp only [o, Bool.or_false]
  refine holds_bind (body_fit ⟨A, a.ret.symm, a.known, by show plain g'.ret; rw [a.ret]; exact a.whole⟩ ss g'.body small s k.body) fun us e => ?_
  split
  · trivial
  · rename_i no
    apply no
    rw [← a.ret, Bool.or_eq_true, beq_iff_eq]
    refine k.returns.imp_right fun h => ?_
    rw [← e] at h
    exact h

end Meaning.Proof
