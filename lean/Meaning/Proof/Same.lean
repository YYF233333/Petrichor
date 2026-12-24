/-
What `Node.differ` finds nothing in: every node of the source with one of the tree that says the same, and so which form of the tree
stands for a form of the source.
-/
import Meaning.Source

namespace Meaning.Proof
open Types (NameId)
open SyntaxKinds (BinaryOp)

mutual

/-- §1.4.2 The source `s` is the tree `t`. -/
def Same : Node → Node → Prop
  | .mk id n says parts, .mk id' n' says' parts' => says.sound ∧ says = says' ∧ (n → n' → id = id') ∧ Sames parts parts'

/-- §1.4.2 -/
def Sames : List Node → List Node → Prop
  | [], [] => True
  | s :: ss, t :: ts => Same s t ∧ Sames ss ts
  | _, _ => False

end

/-- §1.4.2 Whether the node and all its parts are forms of the slice, and none of them an item. -/
def strict : Node → Bool
  | .mk _ _ says parts => !says.isItem && stricts parts
where
  /-- §1.4.2 -/
  stricts : List Node → Bool
    | [] => true
    | n :: ns => strict n && stricts ns

mutual

/-- Nothing but what lies outside differs, and nothing in the source does. -/
theorem same_of_differ : ∀ (s t : Node), strict s → (∀ x ∈ s.differ t, x.1 = "outside") → Same s t
  | .mk id n says parts, .mk id' n' says' parts', q, h => by
    simp only [strict, Bool.and_eq_true, Bool.not_eq_true'] at q
    unfold Node.differ at h
    have no : ∀ f, says ≠ .outside f := by rintro f rfl; simp [Says.isItem] at q
    simp only [q.1, Bool.and_false, Bool.false_and, Bool.false_or] at h
    split at h
    · rename_i k; first | cases k | (split at k <;> first | exact absurd rfl (no _) | cases k)
    split at h
    · simp only [List.mem_singleton, forall_eq] at h
      exact absurd h (by cases says <;> simp [Says.rule])
    · rename_i k
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, bne_iff_ne, ne_eq, not_or, Bool.not_eq_false, Decidable.not_not, not_and] at k
      cases e : Node.differAll parts parts' with
      | none => rw [e] at h; simp only [Option.getD_none, List.mem_singleton, forall_eq] at h; exact absurd h (by cases says <;> simp [Says.rule])
      | some l =>
        rw [e] at h; simp only [Option.getD_some] at h
        exact ⟨k.1.1, k.1.2, fun a b => k.2 ⟨a, b⟩, sames_of_differ _ _ l q.2 e h⟩

theorem sames_of_differ : ∀ (ss ts : List Node) (l : List (String × UInt32)), strict.stricts ss → Node.differAll ss ts = some l → (∀ x ∈ l, x.1 = "outside") → Sames ss ts
  | [], [], _, _, _, _ => trivial
  | s :: ss, t :: ts, l, q, h, k => by
    simp only [strict.stricts, Bool.and_eq_true] at q
    unfold Node.differAll at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨m, a, rfl⟩ := h
    simp only [List.mem_append, or_imp, forall_and] at k
    exact ⟨same_of_differ s t q.1 k.1, sames_of_differ ss ts m q.2 a k.2⟩
  | _ :: _, [], _, _, h, _ | [], _ :: _, _, _, h, _ => by simp [Node.differAll] at h

end

/-- What a node says itself. -/
def says : Node → Says
  | .mk _ _ s _ => s

theorem Same.says {s t : Node} (h : Same s t) : (says s).sound ∧ says t = says s := by
  cases s; cases t; exact ⟨h.1, h.2.1.symm⟩

theorem not_broken {loc : Syntax.Loc} {t : Node} : ¬ Same (broken loc) t := fun h => by simpa [broken, Node.of, Meaning.Proof.says, Says.sound] using h.says.1

/-- A node that is made is no broken one, so its place is whole. -/
theorem same_made {loc : Syntax.Loc} {s : Says} {parts : List Node} {t : Node} (h : Same (made loc s parts) t) :
    made loc s parts = .mk loc.id true s parts := by
  unfold made at h ⊢
  obtain ⟨id, first, stop, _ | _⟩ := loc
  · rfl
  · exact absurd h not_broken

variable {text : NameId → String} {root : UInt32}

/-! ## The last link of an expression -/

/-- What the last link of a tree says. -/
def kind : Expr → Says → Prop
  | .lit _ v _, s => s = .literal v
  | .here _, _ => False
  | .self .., s => s = .self
  | .read .., s | .const .., s | .field .., s => (∃ n, s = .name n) ∨ (∃ n, s = .member n) ∨ s = .index
  | .array .., s => s = .array
  | .dict .., s => s = .dict
  | .unary _ op .., s => s = .unary op
  | .binary .., s | .logic .., s => (∃ ops, s = .binary ops) ∨ s = .broken
  | .await .., s => s = .broken
  | .call .., s | .method .., s | .change .., s | .new .., s | .make .., s | .print .., s | .text .., s | .packed .., s => s = .call

theorem dotted_last (id : UInt32) (name : String) (l : List Node) :
    dotted id name l = l ++ [.of id (if l.isEmpty then .name name else .member name)] := by cases l <;> rfl

theorem binaryNode_says (loc : At) (op : BinaryOp) (l r : Node) :
    (∃ ops, says (binaryNode root loc op l r) = .binary ops) ∨ says (binaryNode root loc op l r) = .broken := by
  unfold binaryNode; repeat' split
  all_goals simp [says, Node.of]

theorem last_link (t : Expr) : (∃ ty, t = .here ty) ∨ ∃ before last, t.links text root = before ++ [last] ∧ kind t (says last) := by
  have own (loc : At) (n : NameId) (o : Owner) : ∃ before last, o.links text root loc n = before ++ [last] ∧ ((∃ n, says last = .name n) ∨ ∃ n, says last = .member n) := by
    cases o <;> simp only [Owner.links]
    · exact ⟨[], _, rfl, .inl ⟨_, rfl⟩⟩
    · exact ⟨_, _, rfl, .inr ⟨_, rfl⟩⟩
    · exact ⟨_, _, rfl, .inr ⟨_, rfl⟩⟩
  have dot (id : UInt32) (n : String) (l : List Node) : ∃ before last, dotted id n l = before ++ [last] ∧ ((∃ n, says last = .name n) ∨ ∃ n, says last = .member n) := by
    refine ⟨l, _, dotted_last .., ?_⟩
    cases l <;> simp [says, Node.of]
  cases t <;> try (exact .inl ⟨_, rfl⟩)
  all_goals refine .inr ?_
  case read s _ =>
    cases s <;> simp only [Expr.links, Slot.links]
    case «local» => exact ⟨[], _, rfl, .inl ⟨_, rfl⟩⟩
    case item | entry => exact ⟨_, _, rfl, .inr (.inr rfl)⟩
    case key => exact ⟨_, _, rfl, .inr (.inl ⟨_, rfl⟩)⟩
    case static loc o m => obtain ⟨a, b, e, k⟩ := own loc m.name o; exact ⟨a, b, e, k.imp_right .inl⟩
    all_goals obtain ⟨a, b, e, k⟩ := dot _ _ _; exact ⟨a, b, e, k.imp_right .inl⟩
  case const loc o m _ => obtain ⟨a, b, e, k⟩ := own loc m.name o; exact ⟨a, b, e, k.imp_right .inl⟩
  case field => exact ⟨_, _, rfl, .inr (.inl ⟨_, rfl⟩)⟩
  case binary => exact ⟨[], _, rfl, binaryNode_says ..⟩
  case logic => exact ⟨[], _, rfl, binaryNode_says ..⟩
  case lit | self | array | dict | unary | await => exact ⟨[], _, rfl, rfl⟩
  case print | text | packed => exact ⟨[_], _, rfl, rfl⟩
  case change loc p link args _ =>
    exact ⟨p.links text root ++ [.of (placed root link.loc) (.member (text link.id))], .of (placed root loc) .call (Into.nodes text root args), by simp [Expr.links], rfl⟩
  case new loc path link _ args config _ =>
    exact ⟨Path.links text root path ++ [.of (placed root link.loc) (.member (text link.id))],
      .of (placed root loc) .call (Into.nodes text root args ++ Named.nodes text root config), by simp [Expr.links], rfl⟩
  all_goals exact ⟨_, _, rfl, rfl⟩

/-- A node that is no chain stands for a tree of one link. -/
theorem link_of_node {t : Expr} {s : Says} (h : says (.chain 0 (t.links text root)) = s) (n : s ≠ .chain) :
    t.links text root = [.chain 0 (t.links text root)] ∧ kind t s := by
  rcases last_link (text := text) (root := root) t with ⟨ty, rfl⟩ | ⟨before, last, e, k⟩
  · exact absurd h.symm n
  · cases before with
    | nil => rw [e] at h ⊢; exact ⟨rfl, h ▸ k⟩
    | cons b bs =>
      rw [e] at h
      have : says (.chain 0 (b :: bs ++ [last])) = .chain := by cases bs <;> rfl
      exact absurd (h.symm.trans this) n

theorem one_link {s : Node} {t : Expr} (h : Same s (.chain 0 (t.links text root))) (n : says s ≠ .chain) :
    t.links text root = [.chain 0 (t.links text root)] ∧ kind t (says s) := link_of_node h.says.2 n

end Meaning.Proof
