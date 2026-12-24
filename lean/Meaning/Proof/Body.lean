/-
The same for a function: its head, and a body of variables, assignments, expressions and `return`.
-/
import Meaning.Proof.Types

namespace Meaning.Proof
open Types (Ty NameId DeclId)

variable {f : Fill} {c d : Ctx}

/-! ## Statements -/

/-- A name that the program has a number for. -/
def Known (f : Fill) (c : Ctx) (has : NameId → Bool) : Prop := ∀ x, has x → c.P.text (f.name x) = f.text x

/-- What a function is to give is seen alike as well, and all that its types and the names of its variables rest on. -/
structure Inside (f : Fill) (has : NameId → Bool) (c d : Ctx) : Prop extends Sight f c d where
  ret : c.ret = d.ret
  tells : c.said = d.said
  outer : Outer f c d
  known : Known f c has

variable {has : NameId → Bool}

theorem Inside.put (I : Inside f has c d) (ls : List (NameId × Ty × Bool)) : Inside f has { c with locals := ls } { d with locals := ls } :=
  { I.toSight.put ls with ret := I.ret, tells := I.tells, outer := { I.outer with types := I.outer.types }, known := I.known }

/-- §3.2.2a A first value, with a type that is written or without one. -/
theorem first_only (S : Sight f c d) {e : Syntax.Expr} (q : Judge.covered e) {u : Expr} {kd : Types.ConvKind} {to ty : Ty} {id : UInt32} {v : Option (Written × Ty)} {typed : Bool}
    (b : typed = v.isSome) (et : ∀ p, v = some p → p.2 = ty) (s : Same (exprNode f.text e) (.chain 0 (u.links d.P.text d.root))) (k : Clear (d.first typed ty (.mk u kd to))) :
    Holds (· = .mk u kd to) (Judge.first c id (v.map (·.2)) (Judge.term f c e)) ∧ to = ty := by
  simp only [Ctx.first, clear_append, ne_eq, String.reduceEq, not_false_eq_true, clear_need, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at k
  obtain ⟨⟨rfl, nv⟩, k⟩ := k
  refine ⟨?_, rfl⟩
  cases v with
  | some p =>
    obtain rfl := et p rfl
    rw [b] at k
    exact fit_only S (fixed S e q) s (by simpa using k)
  | none =>
    simp only [b, Option.isSome_none, Bool.false_eq_true, ite_false, clear_append, ne_eq, String.reduceEq, not_false_eq_true, clear_need, Bool.and_eq_true, beq_iff_eq] at k
    obtain ⟨k, rfl, rfl⟩ := k
    refine holds_bind ((fixed S e q).build none none u s k (.inl rfl)) fun w ⟨e, _⟩ => ?_
    subst e
    simp only [beq_iff_eq, nv, ite_false]
    exact rfl

/-- §2.3.2 §3.2.2a A variable, where its type and its first value are the only ones. -/
theorem declare_only (I : Inside f has c d) {id : UInt32} {x : NameId} {v : Option (Written × Ty)} {ty : Ty} {e : Option Into} {value : Option (UInt32 × Term)}
    (et : ∀ p, v = some p → p.2 = ty) (no : d.locals.any (·.1 == x) = false) (nv : ty ≠ .void)
    (first : match value, e with
      | none, none => v.isSome
      | some (at_, p), some e => Holds (· = e) (Judge.first c at_ (v.map (·.2)) p) ∧ e.to = ty
      | _, _ => False) :
    Holds (fun y => y.1 = .var (.node (id - d.root)) d.locals.length x (v.map (·.1)) ty e
      ∧ Inside f has y.2 { d with locals := d.locals ++ [(x, ty, e.isSome || Types.has d.H [] .default ty)] }) (Judge.declare c id x v value) := by
  have void : v.any (·.2 == .void) = false := by cases v with
    | none => rfl
    | some p => simpa [et p rfl] using nv
  have open_ (t : Ty) : Types.has c.H [] .default t = Types.has d.H [] .default t := by rw [I.hier]
  unfold Judge.declare
  simp only [I.locals, no, void, Bool.false_eq_true, ite_false, open_]
  match value, e, first with
  | none, none, h => cases v with
    | none => cases h
    | some p =>
      obtain rfl := et p rfl
      exact ⟨by rw [at_same I.toSight], I.put _⟩
  | some (at_, p), some e, h =>
    obtain ⟨h, rfl⟩ := h
    have : Holds (fun y => y.1 = Stmt.var (.node (id - d.root)) d.locals.length x (v.map (·.1)) e.to (some e)
        ∧ Inside f has y.2 { d with locals := d.locals ++ [(x, e.to, true || Types.has d.H [] .default e.to)] })
        ((Judge.first c at_ (v.map (·.2)) p).map fun e => ((.var (Judge.at_ c id) d.locals.length x (v.map (·.1)) e.to (some e),
          { c with locals := d.locals ++ [(x, e.to, true || Types.has d.H [] .default e.to)] }) : Stmt × Ctx)) :=
      holds_map h fun _ e' => by subst e'; exact ⟨by rw [at_same I.toSight], I.put _⟩
    cases v <;> exact this

theorem sames_append {b b' : List Node} : ∀ {a a' : List Node}, Sames (a ++ b) (a' ++ b') → a.length = a'.length → Sames a a' ∧ Sames b b'
  | [], [], h, _ => ⟨trivial, h⟩
  | _ :: _, _ :: _, h, e => ⟨⟨h.1, (sames_append h.2 (Nat.succ.inj e)).1⟩, (sames_append h.2 (Nat.succ.inj e)).2⟩

theorem one_node {ns : List Node} {i : UInt32} (h : says (.chain i ns) ≠ .chain) : ∃ y, ns = [y] := by
  match ns with
  | [] => exact absurd rfl h
  | [y] => exact ⟨y, rfl⟩
  | _ :: _ :: _ => exact absurd rfl h

/-- §3.5.5.1 What stands before `=` as a bare name is the variable of the function that has it, if one has. -/
theorem place_only (S : Sight f c d) {l : Syntax.Loc} {n : NameId} (q : Judge.numberedNode l) {p : Place} {reads : Bool}
    (s : Same (exprNode f.text (.name l n)) (.chain 0 (p.links d.P.text d.root))) (k : Clear (p.check d reads)) {i : Local} {m : NameId} {ty : Ty} {full : Bool}
    (o : Judge.local? c (f.text n) = some (i, m, ty, full)) : p = .mk (.local (.node (l.id - d.root)) i m) ty [] := by
  obtain ⟨slot, ty', steps⟩ := p
  rw [show exprNode f.text (.name l n) = made l (.name (f.text n)) [] from rfl] at s
  rw [same_made s] at s
  have nx : isName (f.text n) := s.says.1
  obtain ⟨y, one⟩ := one_node (i := 0) (by rw [s.says.2]; simp [says])
  have sy : says y = .name (f.text n) := by have := s.says.2; rw [one] at this; exact this
  simp only [Place.links] at one
  have empty : steps = [] := by
    cases steps with
    | nil => rfl
    | cons a rest =>
      exfalso
      cases a <;> simp only [Step.links] at one <;> cases x : slot.links d.P.text d.root <;> rw [x] at one <;> simp at one <;> obtain ⟨rfl, _⟩ := one <;> simp [says, Node.of] at sy
  subst empty
  simp only [Step.links, List.append_nil] at one
  simp only [Place.check, clear_append] at k
  obtain ⟨l', i', n', rfl, e, a, _⟩ := slot_only (name_of one sy) (local_known S nx o) k.1.1.1
  obtain ⟨rfl, rfl, c1⟩ := local_only S nx o e a
  have k := k.1.1.2
  simp only [Slot.ty, Ctx.slotBeyond, c1, Option.map_some, Slot.member?, Option.any_none, Bool.or_false, ne_eq, String.reduceEq, not_false_eq_true, clear_unless, Bool.false_eq_true, or_false,
    beq_iff_eq, Option.some.injEq] at k
  subst k
  obtain rfl := placed_only (s.2.2.1 rfl rfl).symm (by simpa [Judge.numberedNode] using q)
  rfl

theorem place_ty {s : Slot} {t : Ty} : (Place.mk s t []).ty = t := rfl

/-- §3.5.5.3 What the row of such an operator takes on its right is no `None`. -/
theorem row_operand {a : SyntaxKinds.AssignOp} {op : SyntaxKinds.BinaryOp} (h : operatorOf a = some op) {H : Types.Hier} {s t : Ty} {r : Ty × Ty × Ty} (x : row H op s t = some r) :
    t ≠ .variant ∧ t.peel.1 = 0 := by
  refine Classical.byContradiction fun no => ?_
  have : t = .variant ∨ ∃ u, t = .option u := by cases t <;> simp [Types.TyN.peel] at no ⊢
  rcases this with rfl | ⟨u, rfl⟩ <;> cases a <;> simp only [operatorOf, reduceCtorEq, Option.some.injEq] at h <;> subst h <;> revert x <;>
    simp [row, Types.Ty.isNumber, Ty.isText, Ty.isArrayLike] <;> try (intro h; subst h; simp)

/-- §3.5.1b A new array on its right has the type of what stands on the left. -/
theorem row_fresh {a : SyntaxKinds.AssignOp} {op : SyntaxKinds.BinaryOp} (h : operatorOf a = some op) {H : Types.Hier} {s t l r u : Ty} (x : row H op s t = some (l, r, u))
    (n : (elementOf t).isSome ∨ (entryOf t).isSome) : r = s ∧ s.peel.2 = s := by
  have t' : t.isNumber = false ∧ t.isText = false ∧ t ≠ .builtin .int ∧ t.peel.2 = t := by
    cases t <;> try (simp [elementOf, entryOf] at n; done)
    · rename_i b
      cases b <;> first | (simp [elementOf, entryOf, Types.Builtin.elem?] at n; done) | exact ⟨rfl, rfl, nofun, rfl⟩
    all_goals exact ⟨rfl, rfl, nofun, rfl⟩
  obtain ⟨t1, t2, t3, t4⟩ := t'
  cases a <;> simp only [operatorOf, reduceCtorEq, Option.some.injEq] at h <;> subst h <;> simp [row, t1, t2, t3] at x
  obtain ⟨⟨rfl, _⟩, _, rfl, _⟩ := x
  exact ⟨rfl, t4⟩

/-- The statement is the only one, and the next one sees what it leaves alike. -/
theorem statement_only (I : Inside f has c d) : ∀ (s : Syntax.Stmt) (t : Stmt), Judge.coveredStmt has s → Same (stmtNode f.text s) (t.node d.P.text d.root) → Clear (t.check d).1 →
    Holds (fun x => x.1 = t ∧ Inside f has x.2 (t.check d).2) (Judge.statement f c s)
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
    exact holds_map ((fixed I.toSight e q.2).build none none _ s.2.2.2.1 k (.inl rfl)) fun _ ⟨e, _⟩ => ⟨by simp only at e ⊢; rw [e, at_same I.toSight], I⟩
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
        refine holds_bind (g.build none none u s' k (.inl rfl)) fun w ⟨e, _⟩ => ?_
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
        simp only [clear_append, ne_eq, String.reduceEq, not_false_eq_true, clear_need, beq_iff_eq, Into.to] at k
        obtain ⟨k, rfl⟩ := k
        exact holds_map (fit_only I.toSight g s' k) fun _ e => by rw [e, at_same I.toSight]
  | .var l (some x) type inferred init, t, q, s, k => by
    simp only [Judge.coveredStmt, Bool.and_eq_true] at q
    obtain ⟨⟨⟨q1, q2⟩, q3⟩, q4⟩ := q
    rw [stmtNode] at s; simp only [Unread.drops] at s; rw [same_made s] at s
    cases t <;> first | (have := s.2.1; simp only [reduceCtorEq] at this; done) | skip
    rename_i i n w ty e
    obtain rfl := placed_only (s.2.2.1 rfl rfl).symm (by simpa [Judge.numberedNode] using q1)
    have nx : isName (f.text x.name) := by simpa [Says.sound, spelled, Unread.drops] using s.1
    have names := s.2.1
    simp only [Says.local.injEq, spelled, Unread.drops] at names
    obtain ⟨en, ew, ee⟩ := names
    obtain rfl : n = f.name x.name := text_inj I.whole nx en.symm (by rw [← I.text]; exact I.known _ q2)
    obtain ⟨sw, se⟩ := sames_append s.2.2.2 (by cases type <;> cases w <;> simp_all [typeNode?])
    simp only [Stmt.check, clear_append, ne_eq, String.reduceEq, not_false_eq_true, clear_need, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at k
    obtain ⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, rfl, k5⟩ := k
    refine holds_bind (P := fun v : Option (Written × Ty) => v.map (·.1) = w ∧ ∀ p, v = some p → p.2 = ty) ?_ fun v ⟨ev, et⟩ => ?_
    · cases type <;> cases w <;> try cases ew
      · exact ⟨rfl, nofun⟩
      · exact holds_map (typed_only I.outer (by simpa using q3) sw.1 k1) fun _ e => by subst e; exact ⟨rfl, fun _ e => by cases e; rfl⟩
    · have := declare_only I (id := l.id) (x := f.name x.name) (v := v) (e := e) (value := init.map (Judge.numbered f c)) et k5 k4 (by
        cases init <;> cases e <;> try cases ee
        · subst ev; simpa using k3
        · rename_i a e
          obtain ⟨u, kd, to⟩ := e
          exact first_only (typed := w.isSome) I.toSight (by simpa using q4) (by rw [← ev]; cases v <;> rfl) et se.1 (by simpa using k2))
      rw [ev] at this
      exact this
  | .assign l op (.name k0 n) e, t, q, s, k => by
    simp only [Judge.coveredStmt, Bool.and_eq_true] at q
    obtain ⟨⟨q1, q2⟩, q3⟩ := q
    rw [stmtNode] at s; rw [same_made s] at s
    simp only [Judge.statement, Judge.target, I.said]
    cases o : Judge.local? c (f.text n) with
    | none => trivial
    | some iv =>
      obtain ⟨i, m, ty, full⟩ := iv
      simp only [J.bind]
      cases t <;> first | (have := s.2.1; simp only [reduceCtorEq] at this; done) | skip
      case assign loc p e' =>
        obtain rfl := placed_only (s.2.2.1 rfl rfl).symm (by simpa [Judge.numberedNode] using q1)
        have op' : operatorOf op = none := by simpa using s.2.1
        obtain ⟨u, kd, to⟩ := e'
        simp only [Stmt.check, clear_append, ne_eq, String.reduceEq, not_false_eq_true, clear_need, beq_iff_eq, Into.to] at k
        obtain ⟨⟨k1, k2⟩, rfl⟩ := k
        obtain rfl := place_only I.toSight q2 s.2.2.2.1 k1 o
        simp only [op']
        exact holds_map (fit_only I.toSight (fixed I.toSight e q3) s.2.2.2.2.1 k2) fun _ e => by
          subst e; exact ⟨by rw [at_same I.toSight, at_same I.toSight], by rw [I.locals]; exact I.put _⟩
      case update loc op' p j left e' result back =>
        obtain rfl := placed_only (s.2.2.1 rfl rfl).symm (by simpa [Judge.numberedNode] using q1)
        have o' : operatorOf op = some op' := by simpa using s.2.1
        obtain ⟨u, kd, to⟩ := e'
        simp only [Stmt.check, clear_append] at k
        obtain ⟨k1, k2⟩ := k
        obtain rfl := place_only I.toSight q2 s.2.2.2.1 k1 o
        simp only [o', Judge.update, place_ty] at k2 ⊢
        by_cases no : (op' == .modulo && ty.isText) = true
        · simp only [no, ite_true]; trivial
        · simp only [no, Bool.false_eq_true, ite_false, Into.check, clear_append, ne_eq, String.reduceEq, not_false_eq_true, clear_need, beq_iff_eq, Bool.and_eq_true, Into.to, Into.from_] at k2
          obtain ⟨k2, ⟨r, k3⟩, k4⟩ := k2
          simp only [no, new_of c q3 s.2.2.2.2.1, Bool.false_eq_true, ite_false]
          refine holds_bind ((fixed I.toSight e q3).build (some to) _ u s.2.2.2.2.1 k2.1 (by
            cases h : fresh u with
            | false => exact .inr ⟨not_none k2.1 (row_operand o' r), rfl⟩
            | true => obtain ⟨rfl, h⟩ := row_fresh o' r (fresh_type k2.1 h); exact .inl (by simp [h]))) fun w ⟨e, _⟩ => ?_
          subst e
          simp only [I.hier, r, k3, k4, k2.2]
          exact ⟨by rw [at_same I.toSight, at_same I.toSight], I⟩

theorem check_place (d : Ctx) (t : Stmt) : (t.check d).2.P = d.P ∧ (t.check d).2.root = d.root := by
  cases t <;> try exact ⟨rfl, rfl⟩
  case ret v => cases v <;> exact ⟨rfl, rfl⟩
  case assign p _ => obtain ⟨s, _, steps⟩ := p; cases s <;> cases steps <;> exact ⟨rfl, rfl⟩

theorem body_only : ∀ (ss : List Syntax.Stmt) (ts : List Stmt) {c d : Ctx}, Inside f has c d → ss.all (Judge.coveredStmt has) →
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

theorem same_held {l : Syntax.Loc} {xs ys zs : List Node} (h : Sames (held l xs ++ ys) zs) : held l xs = xs := by
  unfold held at h ⊢
  split at h
  · rfl
  · cases zs with
    | nil => exact h.elim
    | cons => exact absurd h.1 not_broken

theorem zero_place (id : UInt32) : id - 0 = id := by
  apply UInt32.toNat_inj.mp; simp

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

theorem covered_note {has : NameId → Bool} {n : Syntax.Annotation} (h : Judge.coveredNote has n) : ∃ loc x, n = .mk loc (some x) false [] ∧ Judge.numberedNode loc ∧ has x.name := by
  unfold Judge.coveredNote at h
  split at h
  · simp only [Bool.and_eq_true] at h; exact ⟨_, _, rfl, h.1, h.2⟩
  · cases h

/-- §2.5 The annotations are those of the source, by their names. -/
theorem notes_only (O : Outer f c d) {has : NameId → Bool} (K : Known f c has) {ns : Option Syntax.Annotations} {ts : List Name} (q : ns.all (·.items.all (Judge.coveredNote has)))
    (s : Sames (annotationNodes f.text ns) (notes d.P.text ts)) : Holds (· = ts) (Judge.annotations f ns) := by
  have each : ∀ (is : List Syntax.Annotation) (ts : List Name), is.all (Judge.coveredNote has) → Sames (is.map (annotationNode f.text)) (notes d.P.text ts) →
      Holds (· = ts) (Judge.annotations f (some ⟨default, is⟩)) := by
    intro is
    induction is with
    | nil => intro ts _ s; cases ts with
      | nil => exact rfl
      | cons => exact s.elim
    | cons i is ih => intro ts q s; cases ts with
      | nil => exact s.elim
      | cons t ts =>
        simp only [List.all_cons, Bool.and_eq_true] at q
        obtain ⟨loc, x, rfl, n, h⟩ := covered_note q.1
        have s1 : Same (made loc (.annotation (f.text x.name)) []) (.of (placed 0 t.loc) (.annotation (d.P.text t.id))) := s.1
        rw [same_made s1] at s1
        obtain ⟨at_, m⟩ := t
        obtain rfl := placed_only (root := 0) (s1.2.2.1 rfl rfl).symm (by simpa [Judge.numberedNode] using n)
        obtain rfl : m = f.name x.name := text_inj O.whole s1.says.1 (by simpa using s1.2.1.symm) (by rw [← O.text]; exact K _ h)
        refine holds_map (holds_both (P := (· = ⟨.node (loc.id - 0), f.name x.name⟩)) ?_ (ih ts q.2 s.2)) fun ⟨_, _⟩ ⟨a, b⟩ => by simp only at a b; rw [a, b]
        simp only
        split
        · rw [zero_place]; exact rfl
        · exact trivial
  cases ns with
  | none => cases ts with
    | nil => exact rfl
    | cons => exact s.elim
  | some ns =>
    obtain ⟨l, is⟩ := ns
    rw [annotationNodes] at s
    have h := same_held (ys := []) (by simpa using s)
    rw [h] at s
    exact each is ts (by simpa using q) s

/-- The parts of the source of a function. -/
theorem func_parts {loc : Syntax.Loc} {ns : Option Syntax.Annotations} {pub static : Bool} {x : Syntax.Ident} {ps : List Syntax.Param} {l b : Syntax.Loc} {ret : Option Syntax.TypeExpr}
    {ss : List Syntax.Stmt} {g : Func}
    (h : Sames (itemNode f.text (.func loc ns pub static false (some x) none (.present l ps) ret (some (.present b ss)))) [g.node d.P.text]) :
    d.P.text g.head.name = f.text x.name ∧ isName (f.text x.name) ∧ pub = g.head.pub ∧ static = g.static ∧ Sames (annotationNodes f.text ns) (notes d.P.text g.head.annotations) ∧ loc.id = placed 0 g.head.loc ∧
      b.id = g.root ∧ ret.isSome = g.type.isSome ∧
      Sames (ps.map (paramNode f.text)) (g.params.map fun p => .of (placed 0 p.loc) (.param (d.P.text p.name) p.type.isSome) (p.type.map (Written.node d.P.text 0)).toList) ∧
      Sames (typeNode? f.text ret) (g.type.map (Written.node d.P.text 0)).toList ∧ Sames (ss.map (stmtNode f.text)) (g.body.map (Stmt.node d.P.text g.root)) := by
  obtain ⟨h, _⟩ := h
  simp only [Bool.false_or, Option.isSome_none, Bool.false_eq_true, ite_false, List.append_nil] at h
  rw [same_made h] at h
  obtain ⟨sound, e, i, s⟩ := h
  simp only [Says.func.injEq] at e
  obtain ⟨n, pb, st, a, len, ty⟩ := e
  simp only [List.append_assoc] at s
  obtain ⟨s0, s⟩ := sames_append s (by simpa [notes] using a)
  rw [same_held s] at s
  obtain ⟨s1, s⟩ := sames_append s (by simpa using len)
  obtain ⟨s2, s3⟩ := sames_append s (by revert ty; cases ret <;> cases g.type <;> simp [typeNode?])
  have s3 := s3.1
  rw [blockNode] at s3
  rw [same_made s3] at s3
  exact ⟨n.symm, by simpa [Says.sound, spelled, Unread.drops] using sound, pb, st, s0, i rfl rfl, s3.2.2.1 rfl rfl, ty, s1, s2, s3.2.2.2⟩

/-- The head of a function is the only one, and the statements of its body are those of the source. -/
theorem header_only (O : Outer f c d) (r : d.root = 0) (open_ : f.open_ = false) {has : NameId → Bool} (K : Known f c has) (calls : ∀ x, c.engineCalls x = d.engineCalls x) {item : Syntax.Item}
    (q : Judge.coveredItem has item) {g : Func} (s : Sames (itemNode f.text item) [g.node d.P.text]) (piece : g.piece = d.P.text g.head.name)
    (k : d.engineCalls (d.P.text g.head.name) = false → Taken d g) :
    ∃ h ss, Judge.declared f c [] item = some h ∧ Holds (fun i => i = .func { g with body := [] } ss ∧ ss.all (Judge.coveredStmt has) ∧ Taken d g ∧
      Sames (ss.map (stmtNode f.text)) (g.body.map (Stmt.node d.P.text g.root))) h := by
  unfold Judge.coveredItem at q
  split at q
  · rename_i loc ns pub static x lp ps ret lb ss
    simp only [Bool.and_eq_true] at q
    obtain ⟨⟨⟨⟨⟨q1, q2⟩, q6⟩, q3⟩, q4⟩, q5⟩ := q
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
    refine holds_map (holds_map (holds_both (notes_only O K q6 an) (holds_both (params_only O r K ps g.params q3 s1 k.params) res)) (Q := (· = { g with body := [] })) fun ⟨_, vs, v⟩ ⟨a, b, e⟩ => ?_)
      fun _ e => ⟨by subst e; rfl, q5, k, s3⟩
    simp only at a b e
    subst a b e
    obtain ⟨⟨at_, name, pub', an'⟩, piece', static', params, type, ret', root, body⟩ := g
    simp only at n pb st an i i' piece
    subst pb st i' piece
    obtain rfl := placed_only i.symm (by simpa [Judge.numberedNode] using q1)
    obtain rfl : name = f.name x.name := text_inj O.whole nx n (by rw [← O.text]; exact K _ q2)
    rw [zero_place, n]
    simp
  · cases q

/-- The body is the only one, and where the function refuses it no program has it without a breach. -/
theorem filled_only {g : Func} {ss : List Syntax.Stmt} (o : c.overridden { g with body := [] } = .none) (q : ss.all (Judge.coveredStmt has)) (k : Taken d g)
    (s : Sames (ss.map (stmtNode f.text)) (g.body.map (Stmt.node d.P.text g.root)))
    (S : Inside f has { c with root := g.root, self := !g.static, ret := g.ret, func := some g.head.name, said := g.type.isSome
                               locals := g.params.map fun p => (p.name, p.ty, true) }
      { d with root := g.root, self := !g.static, ret := g.ret, func := some g.head.name, said := g.type.isSome
               locals := g.params.map fun p => (p.name, p.ty, true) }) :
    Holds (· = g) (Judge.filledBody f c { g with body := [] } ss) := by
  simp only [Judge.filledBody, o, Bool.or_false]
  refine holds_bind (body_only ss g.body S q s k.body) fun us e => ?_
  subst e
  split
  · exact rfl
  · rename_i no; exact no k.returns

end Meaning.Proof
