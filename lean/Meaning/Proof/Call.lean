/-
The same as `Meaning.Proof.Expr` for a call of a bare name, and all the forms together.
-/
import Meaning.Proof.Expr

namespace Meaning.Proof
open Types (Ty NameId DeclId)

variable {f : Fill} {c d : Ctx} {text : NameId → String} {root : UInt32}

/-! ## The tree of a call -/

theorem snoc_two {α : Type} {xs : List α} {b x y : α} (h : xs ++ [b] = [x, y]) : xs = [x] ∧ b = y := by
  have := List.append_inj' (t₁ := [b]) (s₂ := [x]) (t₂ := [y]) h rfl
  exact ⟨this.1, by simpa using this.2⟩

theorem two_two {α : Type} {xs : List α} {a b x y : α} (h : xs ++ [a, b] = [x, y]) : xs = [] ∧ a = x ∧ b = y := by
  have := List.append_inj' (t₁ := [a, b]) (s₂ := []) (t₂ := [x, y]) h rfl
  exact ⟨this.1, by simpa using this.2⟩

theorem snoc_one {α : Type} {xs : List α} {b x : α} (h : xs ++ [b] = [x]) : xs = [] ∧ b = x := by
  have := List.append_inj' (t₁ := [b]) (s₂ := []) (t₂ := [x]) h rfl
  exact ⟨this.1, by simpa using this.2⟩

theorem here_of_links {e : Expr} (h : e.links text root = []) : ∃ ty, e = .here ty := by
  rcases last_link (text := text) (root := root) e with h' | ⟨a, b, e', _⟩
  · exact h'
  · rw [e'] at h; simp at h

theorem dotted_one {id : UInt32} {name s : String} {l : List Node} {x : Node} (h : dotted id name l = [x]) (n : says x = .name s) : l = [] ∧ name = s := by
  rw [dotted_last] at h
  obtain ⟨rfl, rfl⟩ := snoc_one h
  exact ⟨rfl, by simpa [says, Node.of] using n⟩

theorem path_length (path : Path) : (path.links text root).length = path.length := by
  have (ns : Path) (l : List Node) : (ns.foldl (fun before n => dotted (placed root n.loc) (text n.id) before) l).length = l.length + ns.length := by
    induction ns generalizing l with
    | nil => rfl
    | cons n ns ih => rw [List.foldl_cons, ih, dotted_last]; simp; omega
  simpa [Path.links] using this path []

/-- §2.3.3b §2.3.5a2 What a tree can be whose source is a bare name and a call. -/
inductive CallOf (text : NameId → String) (root : UInt32) (s : String) (ps : List Node) : Expr → Prop
  | static {loc l m args ty} : text m.name = s → ps = Into.nodes text root args → CallOf text root s ps (.call loc (.static l .bare m) args ty)
  | method {loc l u m args ty} : text m.name = s → ps = Into.nodes text root args → CallOf text root s ps (.call loc (.method l (.here u) m) args ty)
  | container {loc u link args ty} : CallOf text root s ps (.method loc (.here u) link args ty)
  | make {loc n of fields ty} : text n.id = s → CallOf text root s ps (.make loc [n] of fields ty)
  | print {loc n args} : text n.id = s → ps = Expr.nodes text root args → CallOf text root s ps (.print loc n args)
  | text {loc n isLen args} : text n.id = s → CallOf text root s ps (.text loc n isLen args)
  | packed {loc n e ty} : text n.id = s → CallOf text root s ps (.packed loc n e ty)

theorem call_of {t : Expr} {x y : Node} {i : UInt32} {b : Bool} {s : String} {ps : List Node} (h : t.links text root = [x, y]) (hx : says x = .name s)
    (hy : y = .mk i b .call ps) : CallOf text root s ps t := by
  subst hy
  have k : kind t .call := by
    rcases last_link (text := text) (root := root) t with ⟨_, rfl⟩ | ⟨a, l, e, k⟩
    · simp [Expr.links] at h
    · rw [h] at e; obtain ⟨_, rfl⟩ := snoc_two e.symm; exact k
  cases t <;> simp only [kind, reduceCtorEq, exists_const, or_self] at k
  case call loc g args ty =>
    obtain ⟨h, e⟩ := snoc_two h
    simp only [Node.of, Node.mk.injEq, true_and] at e
    cases g with
    | static l o m =>
      cases o with
      | bare => simp only [Callee.links, Owner.links, List.cons.injEq, and_true] at h; subst h; exact .static (by simpa [says, Node.of] using hx) e.2.2.symm
      | named path => obtain ⟨_, rfl⟩ := snoc_one h; simp [says, Node.of] at hx
      | through e => obtain ⟨_, rfl⟩ := snoc_one h; simp [says, Node.of] at hx
    | method l e' m =>
      obtain ⟨h, n⟩ := dotted_one h hx
      obtain ⟨u, rfl⟩ := here_of_links h
      exact .method n e.2.2.symm
    | super l link m => cases link <;> simp only [Callee.links, List.cons.injEq, and_true, reduceCtorEq, and_false] at h; subst h; simp [says, Node.of] at hx
  case method loc e link args ty =>
    obtain ⟨h, _⟩ := snoc_two h
    obtain ⟨u, rfl⟩ := here_of_links (dotted_one h hx).1
    exact .container
  case change => obtain ⟨_, rfl, _⟩ := two_two h; simp [says, Node.of] at hx
  case new => obtain ⟨_, rfl, _⟩ := two_two h; simp [says, Node.of] at hx
  case make loc path of fields ty =>
    obtain ⟨h, _⟩ := snoc_two h
    have := path_length (text := text) (root := root) path
    rw [h] at this
    obtain ⟨n, rfl⟩ := List.length_eq_one_iff.mp this.symm
    simp only [Path.links, List.foldl_cons, List.foldl_nil, dotted, List.cons.injEq, and_true] at h
    subst h
    exact .make (by simpa [says, Node.of] using hx)
  case print loc n args =>
    simp only [Expr.links, Node.of, List.cons.injEq, Node.mk.injEq, and_true, true_and] at h
    obtain ⟨rfl, _, _, h⟩ := h
    exact .print (by simpa [says] using hx) h.symm
  case text loc n isLen args =>
    simp only [Expr.links, Node.of, List.cons.injEq] at h
    obtain ⟨rfl, _⟩ := h
    exact .text (by simpa [says] using hx)
  case packed loc n e ty =>
    simp only [Expr.links, Node.of, List.cons.injEq] at h
    obtain ⟨rfl, _⟩ := h
    exact .packed (by simpa [says] using hx)

theorem call_links {l k i : Syntax.Loc} {n : NameId} {as : List Syntax.Arg} {t : Expr}
    (h : Same (exprNode f.text (.postfix l (.name k n) [.call i as])) (.chain 0 (t.links d.P.text d.root))) :
    isName (f.text n) ∧ ∃ ps, CallOf d.P.text d.root (f.text n) ps t ∧ Sames (argNodes f.text as) ps := by
  have whole : number l = some l.id := by
    cases e : number l with
    | none =>
      generalize Node.chain 0 (t.links d.P.text d.root) = x at h
      simp only [exprNode, links, held, e, linkNodes, List.cons_append, List.nil_append, Node.chain] at h
      cases x with | mk _ _ _ ps =>
      cases ps with
      | nil => exact h.2.2.2.elim
      | cons => exact absurd h.2.2.2.1 not_broken
    | some => obtain ⟨_, _, _, _ | _⟩ := l <;> simp_all [number, Unread.drops]
  simp only [exprNode, links, held, whole, Unread.drops, linkNodes, List.cons_append, List.nil_append, Node.chain] at h
  have two : ∃ x y, t.links d.P.text d.root = [x, y] ∧ Sames [made k (.name (f.text n)), made i .call (argNodes f.text as)] [x, y] := by
    have top := h.says.2
    match e : t.links d.P.text d.root with
    | [] => rw [e] at h; exact h.2.2.2.elim
    | [x] =>
      rw [e] at top
      rcases last_link (text := d.P.text) (root := d.root) t with ⟨_, rfl⟩ | ⟨a, b, e', k⟩
      · simp [Expr.links] at e
      · rw [e] at e'
        obtain ⟨_, rfl⟩ := snoc_one e'.symm
        rw [show says b = .chain from top] at k
        cases t <;> simp [kind] at k
    | [x, y] => rw [e] at h; exact ⟨x, y, rfl, h.2.2.2⟩
    | _ :: _ :: _ :: _ => rw [e] at h; exact h.2.2.2.2.2.elim
  obtain ⟨x, y, e, sx, sy, _⟩ := two
  rw [same_made sx] at sx
  rw [same_made sy] at sy
  cases y with | mk i' b s ps =>
  obtain ⟨_, rfl, _, sy⟩ := sy
  exact ⟨sx.says.1, ps, call_of e sx.says.2 rfl, sy⟩

/-! ## The arguments -/

theorem values_hold : ∀ as : List Syntax.Arg, Holds (fun ps => ∃ es : List Syntax.Expr, as = es.map .value ∧ ps = es.map fun e => (Judge.exprId e, Judge.term f c e))
    (Judge.values (Judge.argTerms f c as))
  | [] => ⟨[], rfl, rfl⟩
  | .value e :: as => holds_map (holds_both (Q := _) (P := fun x => x = (Judge.exprId e, Judge.term f c e)) rfl (values_hold as))
      fun ⟨_, _⟩ ⟨a, es, b, c⟩ => ⟨e :: es, by rw [b]; rfl, by simp only at a c; rw [a, c]; rfl⟩
  | .named .. :: as => by
    have := values_hold as
    simp only [Judge.values, Judge.argTerms, List.map_cons, J.all] at this ⊢
    revert this
    generalize J.all (List.map _ (Judge.argTerms f c as)) = j
    cases j <;> first | exact fun _ => trivial | exact False.elim

theorem arg_nodes (es : List Syntax.Expr) : argNodes f.text (es.map .value) = es.map (exprNode f.text) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [List.map_cons, argNodes, ih]; rfl

theorem small_args : ∀ {es : List Syntax.Expr}, SmallArgs (es.map .value) → ∀ e ∈ es, Small e
  | _ :: _, s, _, .head _ => s.1
  | _ :: _, s, _, .tail _ m => small_args s.2 _ m

theorem arguments_fit {id : UInt32} : ∀ (ts : List Ty) (es : List Syntax.Expr) (args : List Into), (∀ e ∈ es, Good f c d e) → (∀ t ∈ ts, plain t) →
    Sames (es.map (exprNode f.text)) (Into.nodes d.P.text d.root args) → Into.checkAll d args = [] → Into.areTo ts args →
    Holds (fun _ => True) (Judge.arguments c id ts (es.map fun e => (Judge.exprId e, Judge.term f c e)))
  | [], [], _, _, _, _, _, _ => trivial
  | [], _ :: _, [], _, _, s, _, _ => s.elim
  | [], _ :: _, _ :: _, _, _, _, _, a => by simp [Into.areTo] at a
  | _ :: _, _, [], _, _, _, _, a => by simp [Into.areTo] at a
  | _ :: _, [], _ :: _, _, _, s, _, _ => s.elim
  | t :: ts, e :: es, .mk u k to :: args, g, p, s, h, a => by
    simp only [Into.areTo, Bool.and_eq_true, beq_iff_eq] at a
    obtain ⟨rfl, a⟩ := a
    simp only [Into.checkAll, Into.check, List.append_eq_nil_iff, need_nil, beq_iff_eq] at h
    have pt := p to (by simp)
    refine holds_map (holds_both (P := fun _ => True) (holds_bind (g e (by simp) (some to) (some to) u pt s.1 h.1.1 (.inl rfl)) fun v ⟨tv, pv⟩ => ?_)
      (arguments_fit ts es args (fun e m => g e (by simp [m])) (fun t m => p t (by simp [m])) s.2 h.2 a)) fun _ _ => trivial
    simp only [Judge.into, tv, conv_plain c.H d.H {} _ _ pv pt, h.1.2]
    trivial

theorem shown_fit : ∀ (es : List Syntax.Expr) (args : List Expr), (∀ e ∈ es, Good f c d e) → Sames (es.map (exprNode f.text)) (Expr.nodes d.P.text d.root args) →
    Expr.checkAll d args = [] → Holds (fun _ => True) (J.all ((es.map fun e => (Judge.exprId e, Judge.term f c e)).map fun (at_, p) => Judge.shown at_ p))
  | [], _, _, _, _ => trivial
  | _ :: _, [], _, s, _ => s.elim
  | e :: es, u :: args, g, s, h => by
    simp only [Expr.checkAll, List.append_eq_nil_iff, need_nil, bne_iff_ne] at h
    refine holds_map (holds_both (P := fun _ => True) (holds_bind (g e (by simp) none none u rfl s.1 h.1.1 (.inl rfl)) fun v ⟨tv, _⟩ => ?_)
      (shown_fit es args (fun e m => g e (by simp [m])) s.2 h.2)) fun _ _ => trivial
    rw [tv]
    simp [h.1.2, Holds]

/-! ## The name -/

theorem find_name (c : Ctx) (n : NameId) : ∀ (scopes : List Class) {of : DeclId} {g : Func}, c.find scopes n = .member of (.func g) → g.head.name = n
  | [], _, _, h => by simp [Ctx.find] at h
  | k :: ks, of, g, h => by
    unfold Ctx.find at h
    split at h
    · rename_i m e
      simp only [Found.member.injEq] at h
      obtain ⟨_, rfl⟩ := h
      unfold Class.member? at e
      repeat' split at e
      all_goals simp only [Option.some.injEq, reduceCtorEq, Option.map_eq_some_iff, Declared.func.injEq] at e
      obtain ⟨g', e, rfl⟩ := e
      simpa using List.find?_some e
    · split at h
      · simp at h
      · split at h
        · simp at h
        · exact find_name c n ks h

theorem bare_name {n : NameId} {of : DeclId} {g : Func} (h : c.bare n = .member of (.func g)) : g.head.name = n := by
  unfold Ctx.bare at h
  split at h
  · simp at h
  · split at h
    · split at h
      · simp at h
      · split at h
        · rename_i e; split at h
          · simp only [Found.member.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact find_name _ _ _ e
          · simp at h
        · simp_all
    · rename_i e; split at h
      · simp only [Found.member.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact find_name _ _ _ e
      · simp at h
    all_goals simp at h

/-- §2.3.5a2 A path of one name is one of a type, which no variable of the function and no function of a class hides. -/
theorem path_one {r : String} {loc : At} {n : Name} {means : TypeName} (h : d.isPath r loc [n] means = []) :
    (∃ t, d.P.typeNamed (d.P.scopes d.cls) n.id = some t ∧ t.means = means) ∧ d.locals.any (·.1 == n.id) = false ∧ ∀ of g, d.bare n.id ≠ .member of (.func g) := by
  unfold Ctx.isPath at h
  simp only at h
  split at h
  · simp at h
  · rename_i t e
    simp only [Ctx.isPath.behind, List.append_eq_nil_iff, need_nil, beq_iff_eq, Bool.not_eq_true', Bool.or_eq_false_iff] at h
    refine ⟨⟨t, e, h.2⟩, h.1.1.1, fun of g b => ?_⟩
    rw [b] at h; simp at h

/-- A call that the verifier takes calls what its bare name means, and no function of the language. -/
theorem callee_bare {loc l : At} {m : Member} {g : Callee} {args : List Into} {ty : Ty} {want : Option Ty}
    (e : g = .static l .bare m ∨ ∃ u, g = .method l (.here u) m) (h : (Expr.call loc g args ty).check d want = []) :
    isPreset (d.P.text m.name) = false ∧ (∃ what, d.bare m.name = .member m.of what) ∧ Into.checkAll d args = [] ∧
      ∀ g', (d.P.class? m.of).bind (·.member? m.name) = some (.func g') → Into.areTo (g'.params.map (·.ty)) args ∧ ty = g'.ret := by
  have found {loc : At} {o : Bool} (h : d.found loc m (d.bare m.name) o = []) : ∃ what, d.bare m.name = .member m.of what := by
    unfold Ctx.found at h
    split at h <;> simp only [left_out, need_nil, Bool.false_eq_true, List.append_eq_nil_iff, Bool.and_eq_true, beq_iff_eq] at h
    rename_i of what e
    exact ⟨what, by rw [e, h.1.1]⟩
  have func : g.func = m := by rcases e with rfl | ⟨_, rfl⟩ <;> rfl
  simp only [Expr.check, List.append_eq_nil_iff, func] at h
  obtain ⟨⟨c, a⟩, h⟩ := h
  have : isPreset (d.P.text m.name) = false ∧ ∃ what, d.bare m.name = .member m.of what := by
    rcases e with rfl | ⟨u, rfl⟩
    · simp only [Callee.check, Owner.check, List.append_eq_nil_iff, need_nil, Bool.true_and, Bool.not_eq_true'] at c
      exact ⟨c.1.2, found c.1.1⟩
    · simp only [Callee.check, List.append_eq_nil_iff, need_nil, Bool.not_eq_true'] at c
      exact ⟨c.1.2.2, found c.1.2.1⟩
  refine ⟨this.1, this.2, a, fun g' e => ?_⟩
  rw [e] at h
  simpa using h

/-- The function answers a call only for a name that is none of the language. -/
theorem own_call {R : Expr → Prop} {id name : UInt32} {g : Func} {ps : List (UInt32 × Term)}
    (h : isPreset (c.P.text g.head.name) = false → Holds (fun _ => True) (Judge.arguments c id (g.params.map (·.ty)) ps) ∧ ∀ loc of es, R (.call loc of es g.ret)) : Holds R (Judge.ownCall c id name g ps) := by
  unfold Judge.ownCall
  cases g.static <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> split
  · trivial
  · rename_i p
    simp only [Bool.not_eq_true', Bool.not_eq_false, List.isEmpty_iff, Callee.check, List.append_eq_nil_iff, need_nil] at p
    exact holds_map (h p.1.2.2).1 fun _ _ => (h p.1.2.2).2 _ _ _
  · trivial
  · rename_i p
    simp only [Bool.not_eq_true', Bool.not_eq_false, List.isEmpty_iff, Callee.check, Owner.check, List.append_eq_nil_iff, need_nil, Bool.true_and] at p
    exact holds_map (h p.1.2).1 fun _ _ => (h p.1.2).2 _ _ _

/-- §3.5.2.2 An object has no method of a container. -/
theorem no_container {want : Option Ty} {loc : At} {u : Ty} {link : Name} {args : List Into} {ty : Ty} (h : (Expr.method loc (.here u) link args ty).check d want = []) : False := by
  simp only [Expr.check, List.append_eq_nil_iff, need_nil, Bool.and_eq_true, beq_iff_eq] at h
  rw [show methodOf d.H (Expr.here u).ty _ _ = none by rw [Expr.ty, h.1.1.2]; rfl] at h
  simp at h

theorem good_call {l k i : Syntax.Loc} {n : NameId} {as : List Syntax.Arg} (A : Agree f c d) (g : ∀ es : List Syntax.Expr, as = es.map .value → ∀ e ∈ es, Good f c d e) :
    Good f c d (.postfix l (.name k n) [.call i as]) := by
  intro want want' t _ s h _
  obtain ⟨isN, ps, t', s⟩ := call_links s
  rw [Judge.term]
  simp only [Judge.chain, A.said, Judge.linkTerms, Term.valued, Judge.bareCall]
  split
  · trivial
  rename_i x
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at x
  split
  · rename_i pr
    simp only [beq_iff_eq] at pr
    rw [pr] at t'
    cases t' with
    | static e _ => have := (callee_bare (.inl rfl) h).1; rw [e, A.listed.1] at this; cases this
    | method e _ => have := (callee_bare (.inr ⟨_, rfl⟩) h).1; rw [e, A.listed.1] at this; cases this
    | container => exact (no_container h).elim
    | make e =>
      simp only [Expr.check, List.append_eq_nil_iff, need_nil, e, A.listed.1] at h
      exact absurd h.1.1.2 (by simp)
    | text e => simp only [Expr.check, List.append_eq_nil_iff, need_nil, e, beq_iff_eq] at h; split at h <;> simp at h
    | packed e =>
      simp only [Expr.check, List.append_eq_nil_iff, e, show packedNames.lookup "print" = none from rfl, need_nil, Bool.false_eq_true, and_false] at h
    | print e e' =>
      subst e'
      simp only [Expr.check, List.append_eq_nil_iff] at h
      refine holds_bind (values_hold as) fun ps ⟨es, a, b⟩ => ?_
      subst a b
      rw [arg_nodes] at s
      exact holds_map (shown_fit es _ (g es rfl) s h.1) fun _ _ => ⟨rfl, rfl⟩
  · rename_i pr
    simp only [beq_iff_eq] at pr
    split
    · rename_i of g' b
      refine holds_bind (values_hold as) fun ps ⟨es, a, b'⟩ => ?_
      subst a b'
      rw [arg_nodes] at s
      have mine := A.call n of g' b x isN
      have fits {loc args ty} {m : Member} {u : Callee} (h : (Expr.call loc u args ty).check d want = []) (e : ∃ l, u = .static l .bare m ∨ ∃ v, u = .method l (.here v) m)
          (e' : d.P.text m.name = f.text n) (s : Sames (es.map (exprNode f.text)) (Into.nodes d.P.text d.root args)) :
          Holds (Fits (.call loc u args ty)) (Judge.ownCall c i.id k.id g' (es.map fun e => (Judge.exprId e, Judge.term f c e))) := by
        obtain ⟨l, e⟩ := e
        obtain ⟨_, ⟨what, w⟩, a, r⟩ := callee_bare e h
        rcases mine m.name e' with loc | ⟨of', g2, b2, look, types, ret, pp, pr⟩
        · rw [Ctx.bare, ite_eq_left loc] at w; cases w
        · rw [w] at b2
          simp only [Found.member.injEq] at b2
          obtain ⟨rfl, rfl⟩ := b2
          obtain ⟨r1, r2⟩ := r g2 look
          rw [types] at r1
          exact own_call fun _ => ⟨arguments_fit _ es args (g es rfl) (by simpa using pp) s a r1,
            fun _ _ _ => ⟨by rw [Expr.ty, Expr.ty, r2, ret], by rw [Expr.ty, r2, ret]; exact pr⟩⟩
      have none {loc : At} {n' : Name} {r : String} {means : TypeName} (h : d.isPath r loc [n'] means = []) (e : d.P.text n'.id = f.text n) : False := by
        obtain ⟨_, a, b⟩ := path_one h
        rcases mine n'.id e with l | ⟨_, _, b2, _⟩
        · rw [a] at l; cases l
        · exact b _ _ b2
      cases t' with
      | static e e' => subst e'; exact fits h ⟨_, .inl rfl⟩ e s
      | method e e' => subst e'; exact fits h ⟨_, .inr ⟨_, rfl⟩⟩ e s
      | container => exact (no_container h).elim
      | make e => simp only [Expr.check, List.append_eq_nil_iff] at h; exact (none h.1.1.1.1.2 e).elim
      | print e => simp only [Expr.check, List.append_eq_nil_iff, need_nil, e, beq_iff_eq] at h; exact absurd h.2 pr
      | text e =>
        simp only [Expr.check, List.append_eq_nil_iff, need_nil, e, beq_iff_eq] at h
        have h := h.1.2
        refine own_call fun preset => ?_
        rw [bare_name b, x] at preset
        split at h
        · rw [h, isPreset, Bool.or_eq_false_iff] at preset; exact absurd preset.2 (by decide)
        · rw [h, A.listed.2] at preset; cases preset
      | packed e =>
        simp only [Expr.check, List.append_eq_nil_iff] at h
        have h := h.2
        split at h
        · simp only [List.append_eq_nil_iff] at h; exact (none h.1 e).elim
        · simp at h
    · trivial

/-! ## All forms -/

mutual

/-- Every reading of a small expression that the verifier takes has the type that the function gives, and the function refuses none
that has one. -/
theorem good (A : Agree f c d) : ∀ e : Syntax.Expr, Small e → Good f c d e
  | .literal l v, _ => good_literal l v
  | .paren _ e, s => good_paren (good A e s)
  | .unary _ _ e, s => good_unary s (good A e s)
  | .binary _ e es, s => good_binary s.1 (good A e s.1) (goods A es s.2)
  | .postfix _ (.name ..) [.call _ as], s => good_call A (good_args A as s)

theorem goods (A : Agree f c d) : ∀ es : List (SyntaxKinds.BinaryOp × Syntax.Expr), SmallOps es → ∀ x ∈ es, Small x.2 ∧ Good f c d x.2
  | (_, e) :: es, s, x, m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨s.1, good A e s.1⟩
    · exact goods A es s.2 x m

theorem good_args (A : Agree f c d) : ∀ as : List Syntax.Arg, SmallArgs as → ∀ es : List Syntax.Expr, as = es.map .value → ∀ e ∈ es, Good f c d e
  | [], _, [], _, _, m => nomatch m
  | [], _, _ :: _, h, _, _ => nomatch h
  | .value e' :: as, s, e'' :: es, h, e, m => by
    simp only [List.map_cons, List.cons.injEq, Syntax.Arg.value.injEq] at h
    rcases List.mem_cons.mp m with rfl | m
    · rw [← h.1]; exact good A e' s.1
    · exact good_args A as s.2 es h.2 e m
  | .value _ :: _, _, [], h, _, _ => nomatch h
  | .named .. :: _, _, [], h, _, _ | .named .. :: _, _, _ :: _, h, _, _ => nomatch h

end

end Meaning.Proof
