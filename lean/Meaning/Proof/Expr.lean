/-
Every tree of an expression that has no breach is the one that the function gives, to the last place and conversion, and where the function
refuses there is none: for literals, parentheses and operators.

`c` is what the function sees and `d` what the code sees in the program that the tree is of. It has the same names and numbers, and more in it, as
the function knows no bodies.
-/
import Meaning.Judge.Covered
import Meaning.Proof.Clear
import Meaning.Proof.Names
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

/-! ## What is proved -/

/-- What the list of the engine's names has to say. No proof reads `engine.txt`: `Judge.coveredFile` does. -/
def Listed : Prop := isPreset "print" ∧ isPreset "str" ∧ isPreset "len"

/-- What the function sees is what the code sees, as far as an expression rests on it. -/
structure Sight (f : Fill) (c d : Ctx) : Prop where
  listed : Listed
  said : f.said = none
  whole : d.P.isWhole
  text : c.P.text = d.P.text
  hier : c.H = d.H
  root : c.root = d.root
  id : c.cls.id = d.cls.id
  self : c.self = d.self
  locals : c.locals = d.locals
  /-- A function that a bare name means is one of the class, with the same head, where no variable has the name. -/
  func : ∀ n of g, { c with locals := [] }.bare n = .member of (.func g) → of = d.cls.id ∧ ∃ g', { d with locals := [] }.bare n = .member of (.func g') ∧
    (d.P.class? of).bind (·.member? n) = some (.func g') ∧ g'.params.map (·.ty) = g.params.map (·.ty) ∧ g'.ret = g.ret ∧ g'.static = g.static

theorem find_locals (c : Ctx) (ls : List (NameId × Ty × Bool)) (n : NameId) : ∀ ks, { c with locals := ls }.find ks n = c.find ks n
  | [] => rfl
  | k :: ks => by unfold Ctx.find; rw [find_locals c ls n ks]

/-- §2.3.3b A variable of the function hides everything else of its name. -/
theorem bare_locals (c : Ctx) (n : NameId) : c.bare n = if c.locals.any (·.1 == n) then .none else { c with locals := [] }.bare n := by
  unfold Ctx.bare
  split
  · rfl
  · simp only [find_locals]; rfl

theorem Sight.call {f : Fill} {c d : Ctx} (S : Sight f c d) {n : NameId} {of : DeclId} {g : Func} (h : c.bare n = .member of (.func g)) :
    of = d.cls.id ∧ ∃ g', d.bare n = .member of (.func g') ∧ (d.P.class? of).bind (·.member? n) = some (.func g')
      ∧ g'.params.map (·.ty) = g.params.map (·.ty) ∧ g'.ret = g.ret ∧ g'.static = g.static := by
  rw [bare_locals] at h ⊢
  rw [← S.locals]
  split at h
  · cases h
  · rename_i no; simp only [no]; exact S.func _ _ _ h

/-- The next statement sees other variables, and all else as before. -/
theorem Sight.put {f : Fill} {c d : Ctx} (S : Sight f c d) (ls : List (NameId × Ty × Bool)) : Sight f { c with locals := ls } { d with locals := ls } :=
  { S with locals := rfl }

/-- §3.2.1g1 -/
def none' : Expr → Prop
  | .lit _ .none _ | .lit _ .null _ => True
  | _ => False

/-- Every tree of `e` without a breach is what the function gives, if it gives any. A place that asks for a type says something to `None` alone.
Nothing in the tree is compared with `None`, as the function has no answer then. -/
def Fixed (f : Fill) (c d : Ctx) (e : Syntax.Expr) : Prop :=
  ∀ want want' t, Same (exprNode f.text e) (.chain 0 (t.links d.P.text d.root)) → Clear (t.check d want) → (want' = want ∨ ¬ none' t) →
    Holds (fun u => u = t ∧ t.tests = false) ((Judge.term f c e).build want')

variable {f : Fill} {c d : Ctx}

/-- §1.4.2 -/
theorem placed_only {root id : UInt32} {l : At} (h : placed root l = id) (n : id ≠ 0xFFFFFFFF) : l = .node (id - root) := by
  cases l with
  | node i => simp only [placed] at h; subst h; rw [UInt32.add_comm, UInt32.add_sub_cancel]
  | _ => exact absurd h.symm n

theorem at_same (S : Sight f c d) (id : UInt32) : Judge.at_ c id = .node (id - d.root) := by rw [Judge.at_, S.root]

/-- A form that is one node of its own stands for a tree of that form. -/
theorem form {e : Syntax.Expr} {l : Syntax.Loc} {s : Says} {ps : List Node} {t : Expr} (o : links f.text e = [made l s ps])
    (h : Same (exprNode f.text e) (.chain 0 (t.links d.P.text d.root))) (n : s ≠ .chain) :
    kind t s ∧ Same (.mk l.id true s ps) (.chain 0 (t.links d.P.text d.root)) := by
  simp only [exprNode, o, Node.chain] at h
  rw [same_made h] at h
  exact ⟨(one_link h n).2, h⟩

/-! ## Literals -/

theorem fixed_literal (S : Sight f c d) {l : Syntax.Loc} {v : Syntax.Literal} (n : Judge.numberedNode l) : Fixed f c d (.literal l v) := by
  intro want want' t s k w
  obtain ⟨h, s⟩ := form (by rw [links]) s (by simp)
  cases t <;> simp only [kind, reduceCtorEq, exists_const, or_self, Says.literal.injEq] at h
  subst h
  rename_i loc ty
  obtain rfl := placed_only (s.2.2.1 rfl rfl).symm (by simpa [Judge.numberedNode] using n)
  show Holds _ (Judge.literal c l.id v want')
  cases v <;> simp [Expr.check] at k <;> simp only [Judge.literal, at_same S]
  case none | null =>
    obtain rfl : want' = want := w.resolve_right (by simp [none'])
    obtain ⟨rfl, k⟩ := k
    have : ∀ x : Ty, (x = .variant ∨ ¬ x.peel.1 = 0) → (x == .variant || x.peel.1 != 0) = true := by simp
    simp only [this _ k, ite_true]
    exact ⟨rfl, rfl⟩
  case int => exact ⟨by rw [k.1], rfl⟩
  all_goals exact ⟨by rw [k], rfl⟩

/-! ## Variables -/

/-- §2.3.3b The variable that the function finds: the last one whose name reads so. -/
theorem last_local {x : String} {i : Local} {v : NameId × Ty × Bool} (h : Judge.local? c x = some (i, v)) :
    c.locals[i]? = some v ∧ c.P.text v.1 = x ∧ ∀ (j : Nat) w, c.locals[j]? = some w → c.P.text w.1 = x → j ≤ i := by
  unfold Judge.local? at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨v', i'⟩, h, e⟩ := h
  cases e
  rw [List.find?_eq_some_iff_getElem] at h
  obtain ⟨p, k, l, e, before⟩ := h
  simp only [List.length_reverse, List.length_zipIdx] at l
  simp only [List.getElem_reverse, List.getElem_zipIdx, List.length_zipIdx, Prod.mk.injEq, Nat.zero_add] at e
  obtain ⟨e, rfl⟩ := e
  refine ⟨by rw [List.getElem?_eq_getElem (by omega), e], by simpa using p, fun j w a b => ?_⟩
  obtain ⟨lj, a⟩ := List.getElem?_eq_some_iff.mp a
  refine Nat.le_of_not_lt fun q => ?_
  have := before (c.locals.length - 1 - j) (by omega)
  simp only [List.getElem_reverse, List.getElem_zipIdx, List.length_zipIdx, Nat.zero_add] at this
  simp only [show c.locals.length - 1 - (c.locals.length - 1 - j) = j by omega, a, b, beq_self_eq_true, Bool.not_true, Bool.false_eq_true] at this

/-- The one that a tree without a breach has is this one. -/
theorem local_only (S : Sight f c d) {x : String} (nx : isName x) {i j : Local} {v : NameId × Ty × Bool} {n : NameId} (h : Judge.local? c x = some (i, v)) (e : d.P.text n = x)
    (k : d.isLocal j n) : j = i ∧ n = v.1 ∧ d.locals[i]? = some v := by
  obtain ⟨a, b, last⟩ := last_local h
  rw [S.text] at b last
  rw [S.locals] at a last
  obtain rfl := text_inj S.whole nx e b
  simp only [Ctx.isLocal, Bool.and_eq_true, Option.any_eq_true, List.all_eq_true, beq_iff_eq, bne_iff_ne] at k
  obtain ⟨⟨w, c1, c2⟩, c3⟩ := k
  have l := last j w c1 (by rw [c2, e])
  refine ⟨Nat.le_antisymm l (Nat.le_of_not_lt fun q => ?_), rfl, a⟩
  exact c3 v (List.mem_iff_getElem?.mpr ⟨i - (j + 1), by rw [List.getElem?_drop, Nat.add_sub_cancel' q, a]⟩) rfl

/-- §2.3.3b What a bare name can be that is read or written. -/
inductive NameOf (text : NameId → String) (s : String) : Slot → Prop
  | local {l i n} : text n = s → NameOf text s (.local l i n)
  | member {l u m} : text m.name = s → NameOf text s (.member l (.here u) m)
  | prop {l u n} : text n = s → NameOf text s (.prop l (.here u) n)
  | static {l m} : text m.name = s → NameOf text s (.static l .bare m)

theorem last_name {α : Type} {xs : List α} {b y : α} (h : xs ++ [b] = [y]) : xs = [] ∧ b = y := by
  have := List.append_inj' (t₁ := [b]) (s₂ := []) (t₂ := [y]) h rfl
  exact ⟨this.1, by simpa using this.2⟩

theorem here_links {text : NameId → String} {root : UInt32} {e : Expr} (h : e.links text root = []) : ∃ ty, e = .here ty := by
  rcases last_link (text := text) (root := root) e with h' | ⟨a, b, e', _⟩
  · exact h'
  · rw [e'] at h; simp at h

theorem owner_bare {text : NameId → String} {root : UInt32} {l : At} {n : NameId} {o : Owner} {y : Node} {s : String} (h : o.links text root l n = [y]) (hy : says y = .name s) :
    o = .bare ∧ text n = s := by
  cases o <;> simp only [Owner.links] at h
  · simp only [List.cons.injEq, and_true] at h; subst h; exact ⟨rfl, by simpa [says, Node.of] using hy⟩
  all_goals obtain ⟨_, rfl⟩ := last_name h; simp [says, Node.of] at hy

theorem name_of {text : NameId → String} {root : UInt32} {t : Slot} {y : Node} {s : String} (h : t.links text root = [y]) (hy : says y = .name s) : NameOf text s t := by
  have dot {id : UInt32} {n : String} {e : Expr} (h : dotted id n (e.links text root) = [y]) : (∃ u, e = .here u) ∧ n = s := by
    rw [dotted_last] at h
    obtain ⟨a, rfl⟩ := last_name h
    refine ⟨here_links a, ?_⟩
    rw [a] at hy; simpa [says, Node.of] using hy
  cases t <;> simp only [Slot.links] at h
  case «local» => simp only [List.cons.injEq, and_true] at h; subst h; exact .local (by simpa [says, Node.of] using hy)
  case member => obtain ⟨⟨u, rfl⟩, e⟩ := dot h; exact .member e
  case prop => obtain ⟨⟨u, rfl⟩, e⟩ := dot h; exact .prop e
  case static => obtain ⟨rfl, e⟩ := owner_bare h hy; exact .static e
  all_goals obtain ⟨_, rfl⟩ := last_name h; simp [says, Node.of] at hy

/-- §2.3.3b A name that a variable has means nothing else. -/
theorem hidden {n : NameId} (h : d.locals.any (·.1 == n) = true) {l : At} {m : Member} {o : Bool} : d.valueBeyond n = false ∧ ¬ Clear (d.found l m (d.bare n) o false) := by
  have b : d.bare n = .none := by rw [bare_locals, ite_eq_left h]
  exact ⟨by simp [Ctx.valueBeyond, h], by simp [b, Ctx.found]⟩

theorem slot_only {s : Slot} {x : String} (h : NameOf d.P.text x s) (known : ∀ n, d.P.text n = x → d.locals.any (·.1 == n) = true) {reads : Bool} (k : Clear (s.check d reads)) :
    ∃ l i n, s = .local l i n ∧ d.P.text n = x ∧ d.isLocal i n ∧ (reads → (d.locals[i]?).any (·.2.2)) := by
  cases h with
  | «local» e =>
    simp only [Slot.check, clear_append, ne_eq, String.reduceEq, not_false_eq_true, clear_need, Bool.or_eq_true, Bool.not_eq_true'] at k
    exact ⟨_, _, _, rfl, e, k.1, fun r => by simpa [r] using k.2⟩
  | member e =>
    simp only [Slot.check, clear_append] at k
    obtain ⟨a, b⟩ := hidden (d := d) (known _ e)
    rw [a] at k; exact (b k.2).elim
  | prop e =>
    simp only [Slot.check, clear_append, ne_eq, String.reduceEq, not_false_eq_true, clear_need, known _ e, Bool.not_true, Bool.false_and, Bool.false_eq_true, and_false] at k
  | static e =>
    simp only [Slot.check, Owner.check, Ctx.ownerBeyond, Bool.false_eq_true, ite_false, clear_append] at k
    obtain ⟨a, b⟩ := hidden (d := d) (known _ e)
    rw [a] at k; exact (b k.1).elim

theorem local_known (S : Sight f c d) {x : String} (nx : isName x) {i : Local} {v : NameId × Ty × Bool} (h : Judge.local? c x = some (i, v)) (n : NameId) (e : d.P.text n = x) :
    d.locals.any (·.1 == n) = true := by
  obtain ⟨a, b, _⟩ := last_local h
  rw [S.text] at b
  rw [S.locals] at a
  obtain rfl := text_inj S.whole nx e b
  exact List.any_eq_true.mpr ⟨v, List.mem_iff_getElem?.mpr ⟨i, a⟩, by simp⟩

theorem fixed_name (S : Sight f c d) {l : Syntax.Loc} {n : NameId} (q : Judge.numberedNode l) : Fixed f c d (.name l n) := by
  intro want want' t s k _
  obtain ⟨kd, s'⟩ := form (by rw [links]) s (by simp)
  obtain ⟨one, _⟩ := one_link s' (by simp [says])
  have nx : isName (f.text n) := s'.says.1
  have sy := s'.says.2
  rw [Judge.term]
  show Holds _ ((Judge.nameTerm f c l n).build want')
  simp only [Judge.nameTerm, Term.valued]
  cases o : Judge.local? c (f.text n) with
  | none =>
    simp only [Option.map_none, S.said, Fill.meant, Option.bind_none, Option.isSome_none, Bool.false_eq_true, ite_false]
    trivial
  | some iv =>
    obtain ⟨i, m, ty, full⟩ := iv
    have known := local_known S nx o
    simp only [Option.map_some]
    cases t <;> simp only [kind, reduceCtorEq, exists_const, or_self] at kd
    case const loc by_ m t =>
      obtain ⟨rfl, e⟩ := owner_bare one sy
      simp only [Expr.check, Owner.check, Ctx.ownerBeyond, Bool.false_eq_true, ite_false, clear_append] at k
      obtain ⟨a, b⟩ := hidden (d := d) (known _ e)
      rw [a] at k; exact (b k.1.1).elim
    case field =>
      simp only [Expr.links] at one
      obtain ⟨_, e⟩ := last_name one
      exact absurd ((congrArg says e).trans sy) (by simp [says, Node.of])
    case read t ty' =>
      simp only [Expr.check, clear_append] at k
      obtain ⟨l', i', n', rfl, e, a, b⟩ := slot_only (name_of one sy) known k.1
      obtain ⟨rfl, rfl, c1⟩ := local_only S nx o e a
      have b := b rfl
      simp only [Slot.ty, Ctx.slotBeyond, c1, Option.map_some, Slot.member?, Option.any_none, Bool.or_false, ne_eq, String.reduceEq, not_false_eq_true, clear_unless, Bool.false_eq_true, or_false,
        beq_iff_eq, Option.some.injEq] at k
      obtain ⟨-, rfl⟩ := k
      simp only [c1, Option.any_some] at b
      simp only [Judge.localValue, b, ite_true]
      obtain rfl := placed_only (s'.2.2.1 rfl rfl).symm (by simpa [Judge.numberedNode] using q)
      exact ⟨by rw [at_same S], rfl⟩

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

theorem fixed_paren {l : Syntax.Loc} {e : Syntax.Expr} (g : Fixed f c d e) : Fixed f c d (.paren l e) :=
  fun want want' t s k w => by rw [Judge.term]; exact g want want' t (same_paren s).1 k w

/-- A literal is the only form that stands for one, without parentheses or with them. -/
theorem literal_of : ∀ (e : Syntax.Expr), Judge.covered e → ∀ {l v t}, Same (exprNode f.text e) (.chain 0 ((Expr.lit l v t).links d.P.text d.root)) →
    (∃ k, e = .literal k v) ∨ v ≠ .twoTo63 ∧ (Judge.term f c e).none = (v matches .none | .null)
  | .literal l v, _, _, _, _, h => by
    have h := (form (by rw [links]) h (by simp)).1
    simp only [kind, Says.literal.injEq] at h
    exact .inl ⟨l, by rw [h]⟩
  | .paren l e, s, _, v, _, h => by
    obtain ⟨h, n⟩ := same_paren h
    rcases literal_of e s h with ⟨k, rfl⟩ | h
    · exact .inr ⟨fun x => n k (by rw [x]), by cases v <;> simp [Judge.term]⟩
    · exact .inr ⟨h.1, by rw [Judge.term]; exact h.2⟩
  | .unary .., _, _, _, _, h => by
    have h := (form (by rw [links]) h (by simp)).1
    simp only [kind, reduceCtorEq] at h
  | .binary .., _, _, _, _, h | .name .., _, _, _, _, h => by
    have h := (form (by rw [links]) h (by simp)).1
    simp only [kind, reduceCtorEq] at h
  | .postfix l (.name k n) [.call i as], _, _, _, _, h => by
    have := h.says.2
    simp only [exprNode, links, held, linkNodes, List.cons_append, List.nil_append] at this
    split at this <;> simp [Node.chain, says, Expr.links, Node.of, Unread.drops] at this

/-- `2^63` stands for itself alone. -/
theorem two_to_63 (c : Ctx) {e : Syntax.Expr} (s : Judge.covered e) {l t} (h : Same (exprNode f.text e) (.chain 0 ((Expr.lit l .twoTo63 t).links d.P.text d.root))) :
    ∃ k, e = .literal k .twoTo63 := (literal_of (c := c) e s h).resolve_right fun h => h.1 rfl

/-- What stands for `None` is no operand of the slice that is compared. -/
theorem none_of {e : Syntax.Expr} (s : Judge.covered e) {t : Expr} (n : none' t) (h : Same (exprNode f.text e) (.chain 0 (t.links d.P.text d.root))) :
    (Judge.term f c e).none = true := by
  unfold none' at n
  split at n <;> first | cases n | skip
  all_goals
    rcases literal_of (c := c) e s h with ⟨k, rfl⟩ | h
    · rw [Judge.term]
    · exact h.2

/-! ## Unary operators -/

theorem not_none {want : Option Ty} {t : Expr} (k : Clear (t.check d want)) (h : t.ty ≠ .variant ∧ t.ty.peel.1 = 0) : ¬ none' t := by
  intro n
  unfold none' at n; split at n <;> simp_all [Expr.check, Expr.ty]

/-- §3.5.1a §3.5.1d -/
def unaryTakes (op : UnaryOp) (t : Ty) : Bool :=
  match op with
  | .negate | .plus => t.isNumber
  | .bitNot => t == .builtin .int
  | .not => t == .builtin .bool

theorem unary_takes {op : UnaryOp} {t : Ty} (h : unaryTakes op t) : (t ≠ .variant ∧ t.peel.1 = 0) ∧ ∃ b, t = .builtin b := by
  cases op <;> cases t <;> simp_all [unaryTakes, Types.Ty.isNumber, Types.TyN.peel]

theorem conv_same (H : Types.Hier) (b : Types.Builtin) : Types.conv H [] {} (.builtin b) (.builtin b) = some .same := by
  rw [Types.conv] <;> simp [Types.Conv.atom]

theorem unary_answer {id : UInt32} {op : UnaryOp} {v : Expr} (h : unaryTakes op v.ty) :
    Judge.unary c id op v = .is (.unary (Judge.at_ c id) op (.mk v .same v.ty) v.ty) := by cases op <;> exact ite_eq_left h

theorem unary_tests {l : At} {op : UnaryOp} {e : Expr} {k : Types.ConvKind} {t ty : Ty} (h : e.tests = false) : (Expr.unary l op (.mk e k t) ty).tests = false := by
  cases op <;> simp [Expr.tests, h]

theorem fixed_unary (S : Sight f c d) {l : Syntax.Loc} {op : UnaryOp} {e : Syntax.Expr} (n : Judge.numberedNode l) (small : Judge.covered e) (g : Fixed f c d e) :
    Fixed f c d (.unary l op e) := by
  intro want want' t s k w
  clear w
  obtain ⟨h, s'⟩ := form (by rw [links]) s (by simp)
  clear s
  cases t <;> simp only [kind, reduceCtorEq, exists_const, or_self, Says.unary.injEq] at h
  subst h
  rename_i loc e' ty
  obtain ⟨u, kd, to⟩ := e'
  obtain rfl := placed_only (s'.2.2.1 rfl rfl).symm (by simpa [Judge.numberedNode] using n)
  have s : Same (exprNode f.text e) (.chain 0 (u.links d.P.text d.root)) := s'.2.2.2.1
  rw [Expr.check.eq_def] at k
  simp only [clear_append] at k
  obtain ⟨k, k'⟩ := k
  have k' : unaryTakes op u.ty = true ∧ to = u.ty ∧ ty = u.ty := by
    rw [clear_need (by split <;> simp)] at k'
    simp only [Bool.and_eq_true, beq_iff_eq, Into.to, Into.from_] at k'
    exact ⟨by cases op <;> exact k'.1.1, k'.1.2, k'.2⟩
  obtain ⟨takes, rfl, rfl⟩ := k'
  show Holds _ ((Judge.unaryTerm c l.id op e (Judge.term f c e)).build want')
  simp only [Judge.unaryTerm, Term.valued]
  split
  · rename_i lk
    obtain ⟨h, s⟩ := form (by rw [links]) s (by simp)
    cases u <;> simp only [kind, reduceCtorEq, exists_const, or_self, Says.literal.injEq] at h
    subst h
    simp only [ne_eq, String.reduceEq, not_false_eq_true, clear_need, Bool.and_eq_true, beq_iff_eq] at k
    obtain ⟨rfl, rfl⟩ := k
    obtain rfl := placed_only (s.2.2.1 rfl rfl).symm (by simpa [Judge.covered, Judge.numberedNode] using small)
    simp only [at_same S]
    exact ⟨rfl, rfl⟩
  · rename_i no
    split at k
    · rename_i x
      simp only [Into.mk.injEq] at x
      rw [x.1] at s
      obtain ⟨k, rfl⟩ := two_to_63 c small s
      exact absurd rfl (no k rfl)
    · simp only [Into.check, clear_append, ne_eq, String.reduceEq, not_false_eq_true, clear_need, beq_iff_eq] at k
      refine holds_bind (g (some u.ty) none u s k.1 (.inr (not_none k.1 (unary_takes takes).1))) fun v ⟨e, no'⟩ => ?_
      subst e
      obtain rfl : kd = .same := by
        obtain ⟨b, p⟩ := (unary_takes takes).2
        rw [p, conv_same] at k
        exact (Option.some.inj k.2).symm
      rw [unary_answer takes, at_same S]
      exact ⟨rfl, unary_tests no'⟩

/-! ## Two operands -/

/-- What a tree of two operands without a breach has. The slice has no rule for the first kind (`operatorBeyond`), and the function no answer. -/
def Joined (d : Ctx) (op : BinaryOp) (l r t : Expr) : Prop :=
  (op = .in_ ∨ op = .notIn ∨ (op = .equal ∨ op = .notEqual) ∧ (none' l ∨ none' r) ∨ op = .modulo ∧ l.ty.isText)
  ∨ (∃ loc j s k u ty, t = .binary loc op (.mk l j s) (.mk r k u) ty ∧ Types.conv d.H [] {} l.ty s = some j ∧ Types.conv d.H [] {} r.ty u = some k
    ∧ row d.H op l.ty r.ty = some (s, u, ty) ∧ ((op = .equal ∨ op = .notEqual) → ¬ none' l ∧ ¬ none' r))
  ∨ ∃ loc isOr, t = .logic loc isOr l r ∧ op = (if isOr then .or else .and) ∧ l.ty = .builtin .bool ∧ r.ty = .builtin .bool

theorem is_none {e : Expr} {j : Types.ConvKind} {s : Ty} : (Into.mk e j s).isNone = true ↔ none' e := by
  cases e <;> try (simp [Into.isNone, none']; done)
  rename_i v _
  cases v <;> simp [Into.isNone, none']

theorem binary_only (S : Sight f c d) {id i : UInt32} {op : BinaryOp} {l r t : Expr} (j : Joined d op l r t) (o : t.loc = .operator (id - d.root) i)
    (tl : l.tests = false) (tr : r.tests = false) (n : ¬ ((op = .equal ∨ op = .notEqual) ∧ (none' l ∨ none' r))) :
    Holds (fun u => u = t ∧ t.tests = false) (Judge.binary c id i op l r) := by
  unfold Judge.binary
  simp only [S.root, S.hier]
  rcases j with j | ⟨loc, j, s, k, u, ty, rfl, hj, hk, hr, _⟩ | ⟨loc, isOr, rfl, e, x, y⟩
  · rcases j with rfl | rfl | j | ⟨rfl, j⟩
    · trivial
    · trivial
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
        · exact .inr ⟨Bool.eq_false_iff.mpr fun z => n ⟨x, .inl (is_none.mp z)⟩, Bool.eq_false_iff.mpr fun z => n ⟨x, .inr (is_none.mp z)⟩⟩
        · exact .inl (not_or.mp x)
  · simp only [Expr.loc] at o
    subst o
    cases isOr <;> simp at e <;> subst e <;> simp only [x, y, beq_self_eq_true, Bool.and_self, ite_true] <;>
      exact ⟨rfl, by simp [Expr.tests, tl, tr]⟩

/-- The two operands are settled one after the other or both at once. In each way the function refuses nothing here. -/
theorem operands_only (S : Sight f c d) {id i : UInt32} {op : BinaryOp} {L R : Term} {l r t : Expr} (nl : L.new = false) (nr : R.new = false)
    (vl : none' l → L.none = true) (vr : none' r → R.none = true)
    (gl : ¬ none' l → Holds (fun u => u = l ∧ l.tests = false) (L.build none)) (gr : ¬ none' r → (op = .and ∨ op = .or → l.tests = false) → ¬ (op = .modulo ∧ l.ty.isText) → Holds (fun u => u = r ∧ r.tests = false) (R.build none))
    (j : Joined d op l r t) (o : t.loc = .operator (id - d.root) i)
    (bl : none' l → op = .in_ ∨ op = .notIn ∨ op = .equal ∨ op = .notEqual) (br : none' r → (op = .and ∨ op = .or → l.tests = false) → op = .in_ ∨ op = .notIn ∨ op = .equal ∨ op = .notEqual ∨ op = .modulo ∧ l.ty.isText) :
    Holds (fun u => u = t ∧ t.tests = false) (Judge.operands c id i op L R) := by
  unfold Judge.operands
  simp only [nl, nr, Bool.not_false, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_false]
  split
  · trivial
  rename_i n1
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at n1
  split
  · trivial
  rename_i n2
  have n2 : ¬ ((op = .equal ∨ op = .notEqual) ∧ (none' l ∨ none' r)) := fun ⟨a, b⟩ => n2 (by
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
    exact ⟨a, b.imp vl vr⟩)
  have n3 : ¬ none' l := fun n => by
    rcases bl n with x | x | x | x
    · exact n1.1 x
    · exact n1.2 x
    · exact n2 ⟨.inl x, .inl n⟩
    · exact n2 ⟨.inr x, .inl n⟩
  have n4 (z : op = .and ∨ op = .or → l.tests = false) (m : ¬ (op = .modulo ∧ l.ty.isText)) : ¬ none' r := fun n => by
    rcases br n z with x | x | x | x | x
    · exact n1.1 x
    · exact n1.2 x
    · exact n2 ⟨.inl x, .inr n⟩
    · exact n2 ⟨.inr x, .inr n⟩
    · exact m x
  split
  · refine holds_bind (gl n3) fun a ⟨e, tl⟩ => ?_
    subst e
    split
    · trivial
    · rename_i m
      have m : ¬ (op = .modulo ∧ a.ty.isText) := fun x => m (by simp [x.1, x.2])
      exact holds_bind (gr (n4 (fun _ => tl) m) (fun _ => tl) m) fun b ⟨e, tr⟩ => by subst e; exact binary_only S j o tl tr n2
  · rename_i m'
    have m : ¬ (op = .modulo ∧ l.ty.isText) := fun x => m' (by simp [x.1])
    have z : op = .and ∨ op = .or → l.tests = false := fun x => absurd (by rcases x with x | x <;> simp [x]) m'
    exact holds_bind (holds_both (gl n3) (gr (n4 z m) z m)) fun ⟨a, b⟩ ⟨⟨x, tl⟩, y, tr⟩ => by simp only at x y; subst x y; exact binary_only S j o tl tr n2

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

/-- What the verifier has seen of the last operator of a row. -/
theorem row_inv {t : Expr} {i : UInt32} {n : Bool} {ops : List BinaryOp} {ps : List Node} {want : Option Ty}
    (h : Node.chain 0 (t.links d.P.text d.root) = .mk i n (.binary ops) ps) (new : ∀ p ∈ ps, says p ≠ .array ∧ says p ≠ .dict) (k : Clear (t.check d want)) :
    n = true ∧ ∃ op l r, Joined d op l r t ∧ (∃ j : UInt32, t.loc = .operator (i - d.root) j ∧ j.toNat + 1 = ops.length) ∧
      (¬ none' l → Clear (l.check d none)) ∧ (¬ none' r → (op = .and ∨ op = .or → l.tests = false) → Clear (r.check d none)) ∧
      (none' l → op = .in_ ∨ op = .notIn ∨ op = .equal ∨ op = .notEqual) ∧ (none' r → (op = .and ∨ op = .or → l.tests = false) → op = .in_ ∨ op = .notIn ∨ op = .equal ∨ op = .notEqual ∨ op = .modulo ∧ l.ty.isText) ∧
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
    have right (z : (if isOr then BinaryOp.or else .and) = .and ∨ (if isOr then BinaryOp.or else .and) = .or → l.tests = false) : Clear (r.check d none) := by simp only [z (by cases isOr <;> simp), Bool.false_eq_true, ite_false] at k2; exact k2
    exact ⟨a, _, l, r, .inr (.inr ⟨loc, isOr, rfl, rfl, x, y⟩), b, fun _ => k1, fun _ => right, fun n => (no n k1).elim, fun n z => (no n (right z)).elim, s⟩
  case binary loc op l r ty =>
    obtain ⟨l, j, s⟩ := l
    obtain ⟨r, j', s'⟩ := r
    simp only [Expr.links, Into.node, List.cons.injEq, and_true] at o
    obtain ⟨a, b, shape⟩ := binary_node o
    have notNew (e : Expr) (j : Types.ConvKind) (s : Ty) (h : says (.chain 0 (e.links d.P.text d.root)) ≠ .array ∧ says (.chain 0 (e.links d.P.text d.root)) ≠ .dict) :
        (Into.mk e j s).isNew = false := by
      cases e <;> first | rfl | exact absurd rfl h.1 | exact absurd rfl h.2
    have nr := notNew r j' s' (by rcases shape with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> exact new _ (by simp))
    have nl := notNew l j s (by
      rcases shape with ⟨_, rfl⟩ | ⟨_, _, e, _, _⟩
      · exact new _ (by simp)
      · rw [e]; simp [says])
    have loose {e : Expr} {j : Types.ConvKind} {s : Ty} (n : (Into.mk e j s).isNew = false) (h : Clear ((Into.mk e j s).checkLoose d)) (m : ¬ none' e) : Clear (e.check d none) := by
      unfold Into.checkLoose at h
      split at h <;> simp_all [Into.isNew, none']
    simp only [Expr.check] at k
    split at k
    · rename_i y
      simp only [clear_append] at k
      refine ⟨a, op, l, r, .inl ?_, b, loose nl k.1.1, fun m _ => loose nr k.1.2 m, ?_, ?_, shape⟩
      · unfold operatorBeyond at y
        split at y
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · simp only [Bool.and_eq_true, Into.from_] at y; exact .inr (.inr (.inr ⟨rfl, y.2⟩))
        · simp only [Bool.or_eq_true, is_none] at y; exact .inr (.inr (.inl ⟨.inl rfl, y⟩))
        · simp only [Bool.or_eq_true, is_none] at y; exact .inr (.inr (.inl ⟨.inr rfl, y⟩))
        · cases y
      · intro n
        unfold operatorBeyond at y
        split at y <;> try (simp; done)
        · simp [is_none.mpr n] at y
        · cases y
      · intro n _
        unfold operatorBeyond at y
        split at y <;> try (simp; done)
        · simp only [Bool.and_eq_true, Into.from_] at y; simp [y.2]
        · cases y
    · rename_i y
      simp only [clear_append, ne_eq, String.reduceEq, not_false_eq_true, clear_need, nl, nr, Bool.false_and, Bool.false_eq_true, ite_false, Into.checkFor, beq_iff_eq, Into.from_, Into.to] at k
      obtain ⟨⟨⟨k1, a'⟩, k2, b2⟩, k⟩ := k
      exact ⟨a, op, l, r, .inr (.inl ⟨loc, j, s, j', s', ty, rfl, a', b2, k, fun _ => ⟨fun n => no n k1, fun n => no n k2⟩⟩), b, fun _ => k1, fun _ _ => k2, fun n => (no n k1).elim, fun n _ => (no n k2).elim, shape⟩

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
theorem small_old (f : Fill) (c : Ctx) : ∀ (e : Syntax.Expr), Judge.covered e → (Judge.term f c e).new = false ∧ ∀ t, Same (exprNode f.text e) t → says t ≠ .array ∧ says t ≠ .dict
  | .name .., _ => ⟨rfl, fun t h => by
    have := h.says.2; simp only [exprNode, links, Node.chain] at h this; rw [same_made h] at this; rw [this]; exact ⟨nofun, nofun⟩⟩
  | .literal .., _ => ⟨rfl, fun t h => by
    have := h.says.2; simp only [exprNode, links, Node.chain] at h this; rw [same_made h] at this; rw [this]; exact ⟨nofun, nofun⟩⟩
  | .unary .., _ => ⟨rfl, fun t h => by
    have := h.says.2; simp only [exprNode, links, Node.chain] at h this; rw [same_made h] at this; rw [this]; exact ⟨nofun, nofun⟩⟩
  | .binary .., _ => ⟨rfl, fun t h => by
    have := h.says.2; simp only [exprNode, links, Node.chain] at h this; rw [same_made h] at this; rw [this]; exact ⟨nofun, nofun⟩⟩
  | .paren l e, s => ⟨by rw [Judge.term]; exact (small_old f c e s).1, fun t h => (small_old f c e s).2 t (same_paren h).1⟩
  | .postfix l (.name k n) [.call i as], _ => ⟨by
      simp only [Judge.term, Judge.chain]; split <;> rfl, fun t h => by
    have := h.says.2
    simp only [exprNode, links, held, linkNodes, List.cons_append, List.nil_append] at this
    split at this <;> rw [this] <;> exact ⟨nofun, nofun⟩⟩

theorem parts_old (c : Ctx) {xs : List Syntax.Expr} : ∀ {ps : List Node}, (∀ x ∈ xs, Judge.covered x) → Sames (xs.map (exprNode f.text)) ps → ∀ p ∈ ps, says p ≠ .array ∧ says p ≠ .dict := by
  induction xs with
  | nil => intro ps _ s p m; cases ps with
    | nil => cases m
    | cons => exact s.elim
  | cons x xs ih => intro ps a s p m; cases ps with
    | nil => cases m
    | cons q qs => rcases List.mem_cons.mp m with rfl | m
                   · exact (small_old f c x (a x (by simp))).2 _ s.1
                   · exact ih (fun y m => a y (by simp [m])) s.2 p m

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
    have new : ∀ p ∈ ps, says p ≠ .array ∧ says p ≠ .dict := parts_old (f := f) c (xs := first :: (init ++ [(op, r)]).map (·.2))
      (fun x m => by
        rcases List.mem_cons.mp m with rfl | m
        · exact s0
        · obtain ⟨y, m', rfl⟩ := List.mem_map.mp m; exact (good y m').1) (by simpa [operand_nodes, Function.comp_def] using s)
    rw [operand_nodes, List.map_append, ← List.cons_append] at s
    obtain ⟨_, op', l, r', j, ⟨p, loc, place⟩, kl, kr, nl, nr, shape⟩ := row_inv h new k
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
      exact operands_only S (small_old f c first s0).1 (small_old f c r sr).1 (fun n => none_of s0 n s1) (fun n => none_of sr n s2)
        (fun m => g0 none none l s1 (kl m) (.inl rfl)) (fun m z _ => gr none none r' s2 (kr m z) (.inl rfl)) j loc nl nr
    · simp only [List.map_append, List.map_cons, List.map_nil] at o ⊢
      obtain ⟨o1, o2⟩ := List.append_inj' o rfl
      subst o1
      simp only [List.cons.injEq, and_true] at o2
      subst o2
      obtain ⟨s1, s2⟩ := sames_snoc s
      -- What is a row is no `None`.
      have row : ¬ none' l := by
        intro n
        have := (link_of_node (t := l) (s := .binary (init.map (·.1))) (by rw [e]; rfl) (by simp)).2
        unfold none' at n; split at n <;> first | exact n | simp [kind] at this
      have ne : init ≠ [] := by
        rintro rfl
        cases ps' with
        | nil => exact s1.elim
        | cons p ps => cases ps with
          | nil =>
            obtain ⟨_, _, _, _, _, _, _, _, _, _, x⟩ := row_inv e (by intro q m; simp only [List.mem_singleton] at m; subst m; exact (small_old f c first s0).2 _ s1.1) (kl row)
            rcases x with ⟨x, _⟩ | ⟨_, _, _, x, _⟩ <;> simp at x
          | cons => exact s1.2.elim
      rw [show (0 : UInt32) = .ofNat 0 from rfl, operators_snoc _ _ _ (by simpa using ne)]
      have := ih init l none true ps' (by simpa using len) (by simp at short; omega) ne (fun x m => good x (by simp [m])) e (by rw [operand_nodes]; exact s1) (kl row)
      rw [operand_terms] at this
      refine holds_bind this fun v ⟨fv, tv⟩ => ?_
      subst fv
      exact operands_only S rfl (small_old f c r sr).1 (fun n => absurd n row) (fun n => none_of sr n s2) (fun _ => ⟨rfl, tv⟩)
        (fun m z _ => gr none none r' s2 (kr m z) (.inl rfl)) j (by rw [loc]; simp) nl nr

theorem fixed_binary (S : Sight f c d) {l : Syntax.Loc} {e : Syntax.Expr} {es : List (BinaryOp × Syntax.Expr)} (len : es.length < 2 ^ 32) (s0 : Judge.covered e) (g0 : Fixed f c d e)
    (g : ∀ x ∈ es, Judge.covered x.2 ∧ Fixed f c d x.2) : Fixed f c d (.binary l e es) := by
  intro want want' t s k _
  obtain ⟨_, s⟩ := form (by rw [links]) s (by simp)
  cases x : Node.chain 0 (t.links d.P.text d.root) with | mk i b o ps =>
  rw [x] at s
  obtain ⟨_, rfl, i', s⟩ := s
  have new : ∀ p ∈ ps, says p ≠ .array ∧ says p ≠ .dict := parts_old (f := f) c (xs := e :: es.map (·.2)) (fun x m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact s0
    · obtain ⟨y, m', rfl⟩ := List.mem_map.mp m; exact (g y m').1)
    (by simpa [operand_nodes, Function.comp_def] using show Sames (exprNode f.text e :: operandNodes f.text es) ps from s)
  obtain ⟨rfl, _, _, _, _, _, _, _, _, _, y⟩ := row_inv x new k
  obtain rfl := i' rfl rfl
  have ne : es ≠ [] := by
    rintro rfl
    rcases y with ⟨y, _⟩ | ⟨_, _, _, y, _⟩ <;> simp at y
  rw [Judge.term]
  exact row_only S s0 g0 _ es t want true ps rfl len ne g x s k

end Meaning.Proof
