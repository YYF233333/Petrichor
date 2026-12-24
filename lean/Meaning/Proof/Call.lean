/-
The same as `Meaning.Proof.Expr` for a call of a bare name, and all the forms together.
-/
import Meaning.Proof.Row
import Meaning.Proof.New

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

theorem call_ids {l k i : Syntax.Loc} {n : NameId} {as : List Syntax.Arg} {a b : UInt32} {s1 s2 : Says} {p1 p2 : List Node}
    (h : Same (exprNode f.text (.postfix l (.name k n) [.call i as])) (.mk 0 false .chain [.of a s1 p1, .of b s2 p2])) : k.id = a ∧ i.id = b := by
  simp only [exprNode, links, held, linkNodes, List.cons_append, List.nil_append] at h
  split at h
  · obtain ⟨_, _, _, x, y, _⟩ := h
    rw [same_made x] at x
    rw [same_made y] at y
    exact ⟨x.2.2.1 rfl rfl, y.2.2.1 rfl rfl⟩
  · exact absurd h.2.2.2.1 not_broken

theorem arguments_only (S : Sight f c d) {id : UInt32} : ∀ (ts : List Ty) (es : List Syntax.Expr) (args : List Into), (∀ e ∈ es, Fixed f c d e) →
    Sames (es.map (exprNode f.text)) (Into.nodes d.P.text d.root args) → Clear (Into.checkAll d args) → Into.areTo ts args →
    Holds (· = args) (Judge.arguments c id ts (es.map fun e => (Judge.exprId e, Judge.term f c e)))
  | [], [], [], _, _, _, _ => rfl
  | _, [], _ :: _, _, s, _, _ => s.elim
  | _, _ :: _, [], _, s, _, _ => s.elim
  | [], _, _ :: _, _, _, _, a => by simp [Into.areTo] at a
  | _ :: _, _, [], _, _, _, a => by simp [Into.areTo] at a
  | t :: ts, e :: es, .mk u k to :: args, g, s, h, a => by
    simp only [Into.areTo, Bool.and_eq_true, beq_iff_eq] at a
    obtain ⟨rfl, a⟩ := a
    simp only [Into.checkAll, clear_append] at h
    exact holds_map (holds_both (fit_only S (g e (by simp)) s.1 h.1) (arguments_only S ts es args (fun e m => g e (by simp [m])) s.2 h.2 a)) fun ⟨_, _⟩ ⟨x, y⟩ => by simp only at x y; rw [x, y]

theorem shown_only : ∀ (es : List Syntax.Expr) (args : List Expr), (∀ e ∈ es, Fixed f c d e) → Sames (es.map (exprNode f.text)) (Expr.nodes d.P.text d.root args) →
    Clear (Expr.checkAll d args) → Holds (· = args) (J.all ((es.map fun e => (Judge.exprId e, Judge.term f c e)).map fun (at_, p) => Judge.shown at_ p))
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, s, _ => s.elim
  | _ :: _, [], _, s, _ => s.elim
  | e :: es, u :: args, g, s, h => by
    simp only [Expr.checkAll, clear_append, ne_eq, String.reduceEq, not_false_eq_true, clear_need, bne_iff_ne] at h
    refine holds_map (holds_both (P := (· = u)) (holds_bind ((g e (by simp)).build none none u s.1 h.1.1 (.inl rfl)) fun v ⟨e, _⟩ => ?_)
      (shown_only es args (fun e m => g e (by simp [m])) s.2 h.2)) ?_
    · subst e; simp only [beq_iff_eq, h.1.2, ite_false]; exact rfl
    · rintro ⟨_, _⟩ ⟨x, y⟩; simp only at x y; rw [x, y]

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

@[simp] theorem need_nil {r : String} {l : At} {b : Bool} : c.need r l b = [] ↔ b = true := by cases b <;> simp [Ctx.need]
@[simp] theorem unless_nil {o : Bool} {r : String} {l : At} {b : Bool} : c.needUnless o r l b = [] ↔ b = true := by
  cases b <;> cases o <;> simp [Ctx.needUnless, Ctx.leftOut]

theorem print_known : presetNames.contains "print" = true := by decide

/-- A path of one name is one of a type. No function of a class has the name, and none of the slice's own functions. -/
theorem path_one {n : Name} {of : DeclId} {g : Func} {r : String} {loc : At} (o : r ≠ "outside") (b : d.bare n.id = .member of (.func g)) :
    d.pathBeyond [n] = false ∧ ∀ means, ¬ Clear (d.isPath r loc [n] means) := by
  constructor
  · simp [Ctx.pathBeyond, b]
  · intro means
    unfold Ctx.isPath
    simp only [b]
    split <;> simp [o]

/-- §3.5.2.2 An object has no method of a container, and a bare name stands for no other method. -/
theorem no_container {want : Option Ty} {loc : At} {u : Ty} {link : Name} {args : List Into} {ty : Ty} : ¬ Clear ((Expr.method loc (.here u) link args ty).check d want) := by
  intro h
  simp only [Expr.check, clear_append, ne_eq, String.reduceEq, not_false_eq_true, clear_need, Bool.and_eq_true, beq_iff_eq] at h
  rw [show methodOf d.H (Expr.here u).ty _ _ = none by rw [Expr.ty, h.1.1.2]; rfl] at h
  simp at h

/-- What the verifier has seen of a call of a bare name, where a function of the class has that name. -/
theorem callee_only {loc p : At} {m : Member} {u : Callee} {args : List Into} {ty : Ty} {want : Option Ty} {of : DeclId} {g : Func}
    (e : u = .static p .bare m ∨ ∃ v, u = .method p (.here v) m) (b : d.bare m.name = .member of (.func g)) (look : (d.P.class? of).bind (·.member? m.name) = some (.func g))
    (h : Clear ((Expr.call loc u args ty).check d want)) :
    m.of = of ∧ u = (if g.static then .static p .bare m else .method p (.here (.cls (.script d.cls.id) [])) m) ∧ Clear (Into.checkAll d args) ∧
      Into.areTo (g.params.map (·.ty)) args ∧ ty = g.ret := by
  obtain ⟨o, x⟩ := m
  have found {l : At} {o' q : Bool} (h : Clear (d.found l ⟨o, x⟩ (d.bare x) o' q)) : o = of ∧ g.static = o' := by
    simp only at b
    simp only [b, Ctx.found, clear_append, ne_eq, String.reduceEq, not_false_eq_true, clear_need, Bool.and_eq_true, beq_iff_eq, Declared.onClass] at h
    exact ⟨h.1.1.symm, h.1.2⟩
  have rest (o' : o = of) (h : Clear (match (d.P.class? u.func.of).bind (·.member? u.func.name) with
      | some (.func g) => d.need "3.3.1a" loc (Into.areTo (g.params.map (·.ty)) args && ty == g.ret)
      | _ => if d.isPacked u args then d.need "3.3.2b" loc false else if d.calleeBeyond u then [] else d.need "3.3.1a" loc (d.isLeft u.func)))
      (fo : u.func = ⟨o, x⟩) : Into.areTo (g.params.map (·.ty)) args ∧ ty = g.ret := by
    subst o'
    simp only at look
    rw [fo] at h
    simp only [look] at h
    simpa using h
  simp only [Expr.check, clear_append] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rcases e with rfl | ⟨v, rfl⟩
  · simp only [Callee.check, Owner.check, clear_append] at h1
    obtain ⟨a, s⟩ := found h1.1.1
    obtain ⟨r1, r2⟩ := rest a h3 rfl
    exact ⟨a, by simp [s], h2, r1, r2⟩
  · simp only [Callee.check, Expr.check, clear_append, ne_eq, String.reduceEq, not_false_eq_true, clear_need, Bool.and_eq_true, beq_iff_eq] at h1
    obtain ⟨a, s⟩ := found h1.1.2.1
    obtain ⟨r1, r2⟩ := rest a h3 rfl
    exact ⟨a, by simp [s, h1.1.1.2], h2, r1, r2⟩

theorem call_only (S : Sight f c d) {l k i : Syntax.Loc} {n : NameId} {as : List Syntax.Arg} (nk : Judge.numberedNode k) (ni : Judge.numberedNode i)
    (g : ∀ es : List Syntax.Expr, as = es.map .value → ∀ e ∈ es, Fixed f c d e) (want : Option Ty) (t : Expr) (s0 : Of f d (.postfix l (.name k n) [.call i as]) t) (h : Clear (t.check d want)) :
    Holds (fun u => u = t ∧ t.tests = false) (Judge.bareCall f c i.id k.id n (Judge.argTerms f c as)) := by
  simp only [Judge.numberedNode, bne_iff_ne] at nk ni
  obtain ⟨isN, ps, t', s⟩ := call_links s0
  simp only [Judge.bareCall]
  split
  · trivial
  rename_i x
  simp only [bne_iff_ne, ne_eq, Decidable.not_not, S.text] at x
  have one {m : NameId} (e : d.P.text m = f.text n) : m = f.name n := text_inj S.whole isN e x
  split
  · rename_i pr
    simp only [beq_iff_eq] at pr
    refine holds_bind (values_hold as) fun _ ⟨es, a, b⟩ => ?_
    subst a b
    rw [arg_nodes] at s
    have shut {o : Bool} {l : At} {b : Bool} {m : NameId} (e : d.P.text m = f.text n) (h : Clear (d.needUnless (d.callBeyond m) "2.3.3a" l (!(isPreset (d.P.text m))))) : False := by
      have q : d.callBeyond m = false := by unfold Ctx.callBeyond; rw [e, pr, print_known]; rfl
      simp [q, e, pr, S.listed.1] at h
    cases t' with
    | static e _ =>
      simp only [Expr.check, Callee.check, Owner.check, Ctx.ownerBeyond, clear_append, Bool.true_and, ite_true] at h
      exact (shut (o := true) (b := true) e h.1.1.1.2).elim
    | method e _ =>
      simp only [Expr.check, Callee.check, clear_append] at h
      exact (shut (o := true) (b := true) e h.1.1.1.2.2).elim
    | container => exact (no_container h).elim
    | @make loc n' of fields ty e =>
      have q : d.pathBeyond [n'] = false := by
        cases y : d.P.typeNamed (d.P.scopes d.cls) n'.id <;> simp only [Ctx.pathBeyond, y, e, pr, print_known, Ctx.pathBeyond.behind, Bool.not_true, Bool.and_false]
      simp only [Expr.check, q, Bool.false_eq_true, ite_false, clear_append, e, pr, S.listed.1, ne_eq, String.reduceEq, not_false_eq_true, clear_need, Bool.not_true] at h
      exact h.2.1.1.2.elim
    | text e => simp only [Expr.check, clear_append, ne_eq, String.reduceEq, not_false_eq_true, clear_need, e, pr, beq_iff_eq] at h; split at h <;> simp at h
    | packed e =>
      simp only [Expr.check, clear_append, e, pr, show packedNames.lookup "print" = none from rfl, ne_eq, String.reduceEq, not_false_eq_true, clear_need, Bool.false_eq_true, and_false] at h
    | @print loc n' args e e' =>
      subst e'
      obtain ⟨a, b⟩ := call_ids s0
      obtain ⟨at_, m⟩ := n'
      obtain rfl := one e
      obtain rfl := placed_only a.symm nk
      obtain rfl := placed_only b.symm ni
      simp only [Expr.check, clear_append] at h
      exact holds_map (shown_only es _ (g es rfl) s h.1) fun _ e => ⟨by rw [e, at_same S, at_same S], rfl⟩
  · rename_i pr
    simp only [beq_iff_eq] at pr
    split
    · rename_i of g' b
      refine holds_bind (values_hold as) fun _ ⟨es, a, b'⟩ => ?_
      subst a b'
      rw [arg_nodes] at s
      have name := bare_name b
      obtain ⟨rfl, g2, b2, look, params, ret, stat⟩ := S.call b
      -- The tree that calls it, and what the function makes of it.
      have same {loc p : At} {u : Callee} {m : Member} {args : List Into} {ty : Ty} (h : Clear ((Expr.call loc u args ty).check d want))
          (e : u = .static p .bare m ∨ ∃ v, u = .method p (.here v) m) (e' : d.P.text m.name = f.text n)
          (s0 : Same (exprNode f.text (.postfix l (.name k n) [.call i (es.map .value)])) (.chain 0 ((Expr.call loc u args ty).links d.P.text d.root)))
          (s : Sames (es.map (exprNode f.text)) (Into.nodes d.P.text d.root args)) :
          Holds (fun v => v = .call loc u args ty ∧ (Expr.call loc u args ty).tests = false)
            (Judge.ownCall c i.id k.id g' (es.map fun e => (Judge.exprId e, Judge.term f c e))) := by
        obtain ⟨o, x⟩ := m
        obtain rfl := one e'
        obtain ⟨a1, a2, a3, a4, a5⟩ := callee_only e b2 look h
        simp only at a1
        subst a1 a5
        have places : k.id = placed d.root p ∧ i.id = placed d.root loc := by
          rcases e with rfl | ⟨v, rfl⟩ <;> exact call_ids s0
        obtain rfl := placed_only places.1.symm nk
        obtain rfl := placed_only places.2.symm ni
        have of : (if g'.static then Callee.static (Judge.at_ c k.id) .bare ⟨c.cls.id, g'.head.name⟩ else .method (Judge.at_ c k.id) (.here (.cls (.script c.cls.id) [])) ⟨c.cls.id, g'.head.name⟩) = u := by
          rw [a2, stat, name, S.id, at_same S]
        unfold Judge.ownCall
        simp only [of]
        split
        · trivial
        · rw [params] at a4
          exact holds_map (arguments_only S _ es args (g es rfl) s a3 a4) fun _ e => ⟨by rw [e, at_same S, ret], rfl⟩
      cases t' with
      | static e e' => subst e'; exact same h (.inl rfl) e s0 s
      | method e e' => subst e'; exact same h (.inr ⟨_, rfl⟩) e s0 s
      | container => exact (no_container h).elim
      | @make loc n' of fields ty e =>
        obtain ⟨a1, a2⟩ := path_one (d := d) (n := n') (r := "2.3.5a2") (loc := loc) (by simp) (one e ▸ b2)
        simp only [Expr.check, a1, Bool.false_eq_true, ite_false, clear_append] at h
        exact (a2 _ h.2.1.1.1.1).elim
      | print e => simp only [Expr.check, clear_append, ne_eq, String.reduceEq, not_false_eq_true, clear_need, e, beq_iff_eq] at h; exact absurd h.2 pr
      | text e =>
        simp only [Expr.check, clear_append, ne_eq, String.reduceEq, not_false_eq_true, clear_need, e, beq_iff_eq] at h
        have h := h.1.2
        have preset : isPreset (f.text n) = true := by
          split at h <;> rw [h]
          · exact S.listed.2.2
          · exact S.listed.2.1
        -- The function answers no call whose name the language has.
        have quiet (of : Callee) (o : of = .static (Judge.at_ c k.id) .bare ⟨c.cls.id, g'.head.name⟩ ∨ of = .method (Judge.at_ c k.id) (.here (.cls (.script c.cls.id) [])) ⟨c.cls.id, g'.head.name⟩) :
            of.check c ≠ [] := by
          intro q
          rcases o with rfl | rfl <;> simp [Callee.check, Owner.check, name, S.text, x, preset] at q
        have q : (!(Callee.check c (if g'.static then .static (Judge.at_ c k.id) .bare ⟨c.cls.id, g'.head.name⟩
            else .method (Judge.at_ c k.id) (.here (.cls (.script c.cls.id) [])) ⟨c.cls.id, g'.head.name⟩)).isEmpty) = true := by
          simpa using quiet _ (by cases g'.static <;> simp)
        simp only [Judge.ownCall, q, ite_true]
        trivial
      | @packed loc n' e' ty e =>
        obtain ⟨_, a2⟩ := path_one (d := d) (n := n') (r := "2.3.5a2") (loc := loc) (by simp) (one e ▸ b2)
        simp only [Expr.check, clear_append] at h
        have h := h.2
        split at h
        · simp only [clear_append] at h; exact (a2 _ h.1).elim
        · simp at h
    · trivial

theorem fixed_call (S : Sight f c d) {l k i : Syntax.Loc} {n : NameId} {as : List Syntax.Arg} (nk : Judge.numberedNode k) (ni : Judge.numberedNode i)
    (g : ∀ es : List Syntax.Expr, as = es.map .value → ∀ e ∈ es, Fixed f c d e) : Fixed f c d (.postfix l (.name k n) [.call i as]) := by
  refine fixed_valued (b := fun _ => Judge.bareCall f c i.id k.id n (Judge.argTerms f c as)) ?_ (fun _ => ?_) (call_only S nk ni g) fun t s => ?_
  · rw [Judge.term]; simp only [Judge.chain, S.said, Judge.linkTerms]; rfl
  · rw [Judge.term]; simp only [Judge.chain, S.said, Judge.linkTerms]; rfl
  · obtain ⟨_, _, t', _⟩ := call_links s
    cases t' <;> exact ⟨id, rfl⟩

/-! ## All forms -/

mutual

/-- Every tree of a covered expression without a breach is the one that the function gives, if it gives any, and it refuses none that has one. -/
theorem fixed (S : Sight f c d) : ∀ e : Syntax.Expr, Judge.covered e → Fixed f c d e
  | .literal .., s => fixed_literal S s
  | .name .., s => fixed_name S s
  | .array _ es, s => let s := Bool.and_eq_true_iff.mp s; fixed_array S s.1 (fixed_items S es s.2)
  | .dict _ es, s => let s := Bool.and_eq_true_iff.mp s; fixed_dict S s.1 (fixed_entries S es s.2)
  | .paren _ e, s => fixed_paren (fixed S e s)
  | .unary _ _ e, s => let s := Bool.and_eq_true_iff.mp s; fixed_unary S s.1 s.2 (fixed S e s.2)
  | .binary _ e es, s => by
    simp only [Judge.covered, Bool.and_eq_true, decide_eq_true_eq] at s
    exact fixed_binary S s.1.1 s.1.2 (fixed S e s.1.2) (fixeds S es s.2)
  | .postfix _ (.name ..) [.call _ as], s => by
    simp only [Judge.covered, Bool.and_eq_true] at s
    exact fixed_call S s.1.1 s.1.2 (fixed_args S as s.2)

theorem fixeds (S : Sight f c d) : ∀ es : List (SyntaxKinds.BinaryOp × Syntax.Expr), Judge.coveredOps es → ∀ x ∈ es, Judge.covered x.2 ∧ Fixed f c d x.2
  | (_, e) :: es, s, x, m => by
    simp only [Judge.coveredOps, Bool.and_eq_true] at s
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨s.1, fixed S e s.1⟩
    · exact fixeds S es s.2 x m

theorem fixed_items (S : Sight f c d) : ∀ es : List Syntax.Expr, Judge.coveredItems es → ∀ e ∈ es, Fixed f c d e
  | e' :: es, s, e, m => by
    simp only [Judge.coveredItems, Bool.and_eq_true] at s
    rcases List.mem_cons.mp m with h | m
    · rw [h]; exact fixed S e' s.1
    · exact fixed_items S es s.2 e m

theorem fixed_entries (S : Sight f c d) : ∀ es : List Syntax.DictEntry, Judge.coveredEntries es → EntriesFixed f c d es
  | [], _ => trivial
  | .entry _ k v :: es, s => by
    simp only [Judge.coveredEntries, Bool.and_eq_true] at s
    exact ⟨s.1.1.1, fixed S k s.1.1.2, fixed S v s.1.2, fixed_entries S es s.2⟩
  | .named _ _ v :: es, s => by
    simp only [Judge.coveredEntries, Bool.and_eq_true] at s
    exact ⟨s.1.1, fixed S v s.1.2, fixed_entries S es s.2⟩

theorem fixed_args (S : Sight f c d) : ∀ as : List Syntax.Arg, Judge.coveredArgs as → ∀ es : List Syntax.Expr, as = es.map .value → ∀ e ∈ es, Fixed f c d e
  | [], _, [], _, _, m => nomatch m
  | [], _, _ :: _, h, _, _ => nomatch h
  | .value e' :: as, s, e'' :: es, h, e, m => by
    simp only [Judge.coveredArgs, Bool.and_eq_true] at s
    simp only [List.map_cons, List.cons.injEq, Syntax.Arg.value.injEq] at h
    rcases List.mem_cons.mp m with rfl | m
    · rw [← h.1]; exact fixed S e' s.1
    · exact fixed_args S as s.2 es h.2 e m
  | .value _ :: _, _, [], h, _, _ => nomatch h
  | .named .. :: _, _, [], h, _, _ | .named .. :: _, _, _ :: _, h, _, _ => nomatch h

end

end Meaning.Proof
