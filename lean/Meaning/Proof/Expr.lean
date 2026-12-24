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

theorem holds_pair {a : J α} {b : J β} {x : α} {y : β} (h : Holds (· = x) a) (k : Holds (· = y) b) : Holds (· = (x, y)) (a.both b) := by
  cases a <;> cases b <;> first | exact h.elim | exact k.elim | exact Prod.ext h k | trivial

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

/-- §3.2.1h A new array or dictionary. -/
def fresh : Expr → Bool
  | .array .. | .dict .. => true
  | _ => false

/-- The tree `t` stands for the source `e`. -/
def Of (f : Fill) (d : Ctx) (e : Syntax.Expr) (t : Expr) : Prop := Same (exprNode f.text e) (.chain 0 (t.links d.P.text d.root))

/-- Every tree of `e` without a breach is what the function gives, if it gives any, and adds the same to a common type. A place that asks for a type
says something to `None` and to a new array or dictionary alone. Nothing in the tree is compared with `None`, as the function has no answer then. -/
structure Fixed (f : Fill) (c d : Ctx) (e : Syntax.Expr) : Prop where
  build : ∀ want want' t, Of f d e t → Clear (t.check d want) → (want' = want ∨ ¬ none' t ∧ fresh t = false) →
    Holds (fun u => u = t ∧ t.tests = false) ((Judge.term f c e).build want')
  src : ∀ want t, Of f d e t → Clear (t.check d want) → Holds (· = t.src) ((Judge.term f c e).src ())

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

theorem src_valued {t : Expr} (n : ¬ none' t) (w : fresh t = false) : t.src = .val {} t.ty := by
  cases t <;> first | (simp [fresh] at w; done) | rfl | skip
  rename_i v _
  cases v <;> first | exact absurd trivial n | rfl

theorem val_of {j : J Expr} {t : Expr} (h : Holds (fun u => u = t ∧ t.tests = false) j) : Holds (· = Types.Src.val {} t.ty) (j.map fun e => .val {} e.ty) :=
  holds_map h fun _ ⟨e, _⟩ => by rw [e]

/-- A form whose type no place changes. -/
theorem fixed_valued {e : Syntax.Expr} {b : Unit → J Expr} (src : (Judge.term f c e).src () = (b ()).map fun e => .val {} e.ty) (build : ∀ w, (Judge.term f c e).build w = b ())
    (g : ∀ want t, Of f d e t → Clear (t.check d want) → Holds (fun u => u = t ∧ t.tests = false) (b ())) (no : ∀ t, Of f d e t → ¬ none' t ∧ fresh t = false) : Fixed f c d e where
  build want _ t s k _ := by rw [build]; exact g want t s k
  src want t s k := by
    rw [src]
    rw [src_valued (no t s).1 (no t s).2]
    exact val_of (g want t s k)

/-- §3.1.1 An expression where a type is asked for. -/
theorem fit_only (S : Sight f c d) {e : Syntax.Expr} (g : Fixed f c d e) {u : Expr} {kd : Types.ConvKind} {to : Ty} {id : UInt32}
    (s : Of f d e u) (k : Clear ((Into.mk u kd to).check d)) : Holds (· = .mk u kd to) (Judge.fit c id to (Judge.term f c e)) := by
  simp only [Into.check, clear_append, ne_eq, String.reduceEq, not_false_eq_true, clear_need, beq_iff_eq] at k
  refine holds_bind (g.build (some to) (some to) u s k.1 (.inl rfl)) fun w ⟨e, _⟩ => ?_
  subst e
  simp only [Judge.into, S.hier, k.2]
  exact rfl

/-! ## Literals -/

theorem literal_only (S : Sight f c d) {l : Syntax.Loc} {v : Syntax.Literal} (n : Judge.numberedNode l) {want want' : Option Ty} {t : Expr} (s : Of f d (.literal l v) t)
    (k : Clear (t.check d want)) (w : want' = want ∨ ¬ none' t ∧ fresh t = false) : Holds (fun u => u = t ∧ t.tests = false) (Judge.literal c l.id v want') := by
  obtain ⟨h, s⟩ := form (by rw [links]) s (by simp)
  cases t <;> simp only [kind, reduceCtorEq, exists_const, or_self, Says.literal.injEq] at h
  subst h
  rename_i loc ty
  obtain rfl := placed_only (s.2.2.1 rfl rfl).symm (by simpa [Judge.numberedNode] using n)
  cases v <;> simp [Expr.check] at k <;> simp only [Judge.literal, at_same S]
  case none | null =>
    obtain rfl : want' = want := w.resolve_right (by simp [none'])
    obtain ⟨rfl, k⟩ := k
    have : ∀ x : Ty, (x = .variant ∨ ¬ x.peel.1 = 0) → (x == .variant || x.peel.1 != 0) = true := by simp
    simp only [this _ k, ite_true]
    exact ⟨rfl, rfl⟩
  case int => exact ⟨by rw [k.1], rfl⟩
  all_goals exact ⟨by rw [k], rfl⟩

theorem fixed_literal (S : Sight f c d) {l : Syntax.Loc} {v : Syntax.Literal} (n : Judge.numberedNode l) : Fixed f c d (.literal l v) where
  build _ _ _ s k w := literal_only S n s k w
  src want t s k := by
    obtain ⟨h, _⟩ := form (by rw [links]) s (by simp)
    cases t <;> simp only [kind, reduceCtorEq, exists_const, or_self, Says.literal.injEq] at h
    subst h
    cases v <;> first | exact rfl | exact val_of (literal_only (want' := none) S n s k (.inr ⟨id, rfl⟩))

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

theorem name_only (S : Sight f c d) {l : Syntax.Loc} {n : NameId} (q : Judge.numberedNode l) (want : Option Ty) (t : Expr) (s : Of f d (.name l n) t) (k : Clear (t.check d want)) :
    Holds (fun u => u = t ∧ t.tests = false) ((Judge.nameTerm f c l n).build none) := by
  obtain ⟨kd, s'⟩ := form (by rw [links]) s (by simp)
  obtain ⟨one, _⟩ := one_link s' (by simp [says])
  have nx : isName (f.text n) := s'.says.1
  have sy := s'.says.2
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

/-- What a form with this node of its own cannot be. -/
theorem no_place {e : Syntax.Expr} {l : Syntax.Loc} {s : Says} {ps : List Node} (o : links f.text e = [made l s ps]) (n : s ≠ .chain) (a : s ≠ .array) (b : s ≠ .dict)
    (v : ∀ v, s ≠ .literal v) (t : Expr) (h : Of f d e t) : ¬ none' t ∧ fresh t = false := by
  have h := (form o h n).1
  cases t <;> first | exact ⟨id, rfl⟩ | exact absurd h a | exact absurd h b | exact absurd h (v _)

theorem fixed_name (S : Sight f c d) {l : Syntax.Loc} {n : NameId} (q : Judge.numberedNode l) : Fixed f c d (.name l n) := by
  refine fixed_valued (b := fun _ => (Judge.nameTerm f c l n).build none) ?_ ?_ (name_only S q) (no_place (by rw [links]) (by simp) (by simp) (by simp) (by simp))
  · rw [Judge.term]; rfl
  · intro w; rw [Judge.term]; rfl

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

theorem fixed_paren {l : Syntax.Loc} {e : Syntax.Expr} (g : Fixed f c d e) : Fixed f c d (.paren l e) where
  build want want' t s k w := by rw [Judge.term]; exact g.build want want' t (same_paren s).1 k w
  src want t s k := by rw [Judge.term]; exact g.src want t (same_paren s).1 k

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
  | .binary .., _, _, _, _, h | .name .., _, _, _, _, h | .array .., _, _, _, _, h | .dict .., _, _, _, _, h => by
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

/-- §3.2.1h1 A new array or dictionary has the type of one. -/
theorem fresh_type {want : Option Ty} {t : Expr} (k : Clear (t.check d want)) (h : fresh t = true) : (elementOf t.ty).isSome ∨ (entryOf t.ty).isSome := by
  cases t <;> simp only [fresh, Bool.false_eq_true] at h
  · simp only [Expr.check, clear_append, ne_eq, String.reduceEq, not_false_eq_true, clear_need, Option.any_eq_true] at k
    obtain ⟨_, e, _⟩ := k.1.2
    exact .inl (by simp [Expr.ty, e])
  · simp only [Expr.check, clear_append, ne_eq, String.reduceEq, not_false_eq_true, clear_need, Option.any_eq_true] at k
    obtain ⟨_, e, _⟩ := k.1.2
    exact .inr (by simp [Expr.ty, e])

theorem not_fresh {want : Option Ty} {t : Expr} (k : Clear (t.check d want)) (a : elementOf t.ty = none) (b : entryOf t.ty = none) : fresh t = false := by
  cases h : fresh t with
  | false => rfl
  | true => rcases fresh_type k h with x | x <;> simp [a, b] at x

theorem unary_scalar {op : UnaryOp} {t : Ty} (h : unaryTakes op t) : elementOf t = none ∧ entryOf t = none := by
  cases t <;> try (cases op <;> simp [unaryTakes, Types.Ty.isNumber] at h; done)
  rename_i b
  cases b <;> first | exact ⟨rfl, rfl⟩ | (cases op <;> simp [unaryTakes, Types.Ty.isNumber] at h)

theorem conv_same (H : Types.Hier) (b : Types.Builtin) : Types.conv H [] {} (.builtin b) (.builtin b) = some .same := by
  rw [Types.conv] <;> simp [Types.Conv.atom]

theorem unary_answer {id : UInt32} {op : UnaryOp} {v : Expr} (h : unaryTakes op v.ty) :
    Judge.unary c id op v = .is (.unary (Judge.at_ c id) op (.mk v .same v.ty) v.ty) := by cases op <;> exact ite_eq_left h

theorem unary_tests {l : At} {op : UnaryOp} {e : Expr} {k : Types.ConvKind} {t ty : Ty} (h : e.tests = false) : (Expr.unary l op (.mk e k t) ty).tests = false := by
  cases op <;> simp [Expr.tests, h]

theorem unary_only (S : Sight f c d) {l : Syntax.Loc} {op : UnaryOp} {e : Syntax.Expr} (n : Judge.numberedNode l) (small : Judge.covered e) (g : Fixed f c d e)
    (want : Option Ty) (t : Expr) (s : Of f d (.unary l op e) t) (k : Clear (t.check d want)) :
    Holds (fun u => u = t ∧ t.tests = false) ((Judge.unaryTerm c l.id op e (Judge.term f c e)).build none) := by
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
      refine holds_bind (g.build (some u.ty) none u s k.1 (.inr ⟨not_none k.1 (unary_takes takes).1, not_fresh k.1 (unary_scalar takes).1 (unary_scalar takes).2⟩)) fun v ⟨e, no'⟩ => ?_
      subst e
      obtain rfl : kd = .same := by
        obtain ⟨b, p⟩ := (unary_takes takes).2
        rw [p, conv_same] at k
        exact (Option.some.inj k.2).symm
      rw [unary_answer takes, at_same S]
      exact ⟨rfl, unary_tests no'⟩

theorem fixed_unary (S : Sight f c d) {l : Syntax.Loc} {op : UnaryOp} {e : Syntax.Expr} (n : Judge.numberedNode l) (small : Judge.covered e) (g : Fixed f c d e) :
    Fixed f c d (.unary l op e) := by
  refine fixed_valued (b := fun _ => (Judge.unaryTerm c l.id op e (Judge.term f c e)).build none) ?_ ?_ (unary_only S n small g) (no_place (by rw [links]) (by simp) (by simp) (by simp) (by simp))
  · rw [Judge.term]; rfl
  · intro w; rw [Judge.term]; rfl

end Meaning.Proof
