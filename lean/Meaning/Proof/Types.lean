/-
A type that the source writes with names of the language alone has one tree without a breach, and that is the one that the function gives.
-/
import Meaning.Proof.Call

namespace Meaning.Proof
open Types (Ty NameId DeclId)

/-- §2.3.3c The type of the language that a name means, whatever the files declare. -/
def ofLanguage (name : String) : Option TypeName :=
  match name with
  | "void" => some .void
  | "Variant" => some .variant
  | _ => (builtinNames.lookup name).map .builtin

/-- What the head of a function rests on is seen alike. -/
structure Outer (f : Fill) (c d : Ctx) : Prop where
  said : f.said = none
  whole : d.P.isWhole
  text : c.P.text = d.P.text
  root : c.root = d.root
  /-- A name of the language means its type in the program too, as no file takes it. -/
  types : ∀ m x y, d.P.text m = x → ofLanguage x = some y → (reservedNames.contains x || engineHas "builtins" x) = true → f.types.contains x = false →
    ∃ t, d.P.typeNamed (d.P.scopes d.cls) m = some t ∧ t.means = y

variable {f : Fill} {c d : Ctx}

theorem global_language {p : Program} {x : String} {m : TypeName} (h : p.global x = some m) (l : Judge.isLanguage m) : ofLanguage x = some m := by
  unfold Program.global at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; simp [Judge.isLanguage] at l
  · unfold ofLanguage
    split at h
    · exact h
    · exact h
    · rename_i v1 v2
      split
      · exact absurd rfl v1
      · exact absurd rfl v2
      · split at h
        · rename_i e; rw [e]; exact h
        · split at h
          · simp only [Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; simp [Judge.isLanguage] at l
          · simp at h

/-- §2.1.1.4 A type that stands in a class has that class. -/
theorem nested_of {p : Program} {k : Class} {n : NameId} {t : TypeDecl} (h : (p.nested k).lookup n = some t) : t.of = some k.id := by
  obtain ⟨_, _, e, _⟩ := List.lookup_eq_some_iff.mp h
  have m : (n, t) ∈ p.nested k := by rw [e]; simp
  simp only [Program.nested, List.mem_append, List.mem_filterMap, List.mem_map, Option.map_eq_some_iff, Prod.mk.injEq] at m
  rcases m with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl

/-- The name of a type: its number in the program, and what it means. -/
theorem type_name (O : Outer f c d) {id a b : UInt32} {x : String} {m : NameId} {loc : At} {means : TypeName} {o : Bool} (nx : isName x)
    (e : d.P.text m = x) (h : Clear (d.isType o "2.3.3c" loc (d.P.typeNamed (d.P.scopes d.cls) m) means)) :
    Holds (fun t => t = means ∧ Judge.isLanguage t ∧ f.id x = m) (Judge.typeName f c id a b x (c.P.typeNamed (c.P.scopes c.cls) (f.id x))) := by
  unfold Judge.typeName
  rw [show f.meant a b = none by simp [Fill.meant, O.said], O.said]
  simp only
  split
  · rename_i hid found
    split
    · rename_i l
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', bne_eq_false_iff_eq] at hid
      obtain ⟨⟨⟨_, u⟩, r'⟩, tx⟩ := hid
      refine ⟨?_, l, text_inj O.whole nx (by rw [← O.text]; exact tx) e⟩
      unfold Program.typeNamed at found
      split at found
      · rename_i t e'
        -- What a class has names it.
        simp only [Option.some.injEq] at found
        obtain ⟨k, _, e'⟩ := List.exists_of_findSome?_eq_some e'
        rw [found] at e'
        cases nested_of e'
      · simp only [Option.map_eq_some_iff, TypeDecl.mk.injEq] at found
        obtain ⟨_, g, rfl, _⟩ := found
        rw [tx] at g
        obtain ⟨t, y, z⟩ := O.types m x _ e (global_language g l) r' u
        rw [y] at h
        simp only [Ctx.isType, clear_append, ne_eq, String.reduceEq, not_false_eq_true, clear_need, beq_iff_eq] at h
        exact z.symm.trans h.1
    · trivial
  · trivial

theorem language_plain {m : TypeName} : Judge.isLanguage m = true → (m matches .cls _ | .struct_ _) = false := by
  cases m <;> simp [Judge.isLanguage]

mutual

/-- What is written with names of the language has no class with type arguments in it. -/
theorem written_only (O : Outer f c d) : ∀ (t : Syntax.TypeExpr) (w : Written), Judge.coveredType t → Same (typeNode f.text t) (w.node d.P.text d.root) →
    Clear (w.check d (d.P.scopes d.cls)) → Holds (fun v => v = w ∧ w.generic = false) (Judge.written f c t)
  | .path (.mk loc r [] none) options, w, q, s, k => by
    simp only [Judge.coveredType, Bool.and_eq_true] at q
    simp only [typeNode, partNodes] at s
    rw [same_made s] at s
    cases w with
    | paren => exact nomatch s.2.1
    | path l p ps o =>
      obtain ⟨lp, n, args, m⟩ := p
      simp only [Written.check, clear_append] at k
      obtain ⟨_, e, i, s1, s2⟩ := s
      simp only [Says.path.injEq] at e
      cases ps with
      | cons => exact s2.elim
      | nil =>
        obtain rfl := placed_only (i rfl rfl).symm (by simpa [Judge.numberedNode] using q.1)
        refine holds_bind (part_only O r lp n args m q.2 s1 k.1.1 k.1.2) fun v ⟨a, b⟩ => ?_
        subst a
        simp only [Judge.parts, J.map, Judge.at_, O.root, e]
        exact ⟨rfl, by simp only [Written.generic, b, Part.anyGeneric, Bool.or_false]⟩
  | .path (.mk _ _ (_ :: _) none) _, _, q, _, _ | .path (.mk _ _ _ (some _)) _, _, q, _, _ | .func .., _, q, _, _ | .hole .., _, q, _, _ => by simp [Judge.coveredType] at q
  | .paren loc inner options, w, q, s, k => by
    simp only [Judge.coveredType, Bool.and_eq_true] at q
    simp only [typeNode] at s
    rw [same_made s] at s
    cases w with
    | path => exact nomatch s.2.1
    | paren l w o =>
      simp only [Written.check] at k
      obtain ⟨_, e, i, s1, _⟩ := s
      simp only [Says.paren.injEq] at e
      obtain rfl := placed_only (i rfl rfl).symm (by simpa [Judge.numberedNode] using q.1)
      refine holds_map (written_only O inner w q.2 s1 k) fun v ⟨a, b⟩ => ⟨by rw [a, Judge.at_, O.root, e], by rw [Written.generic]; exact b⟩

theorem writtens_only (O : Outer f c d) : ∀ (ts : List Syntax.TypeExpr) (ws : List Written), Judge.coveredTypes ts → Sames (typeNodes f.text ts) (Written.nodes d.P.text d.root ws) →
    Clear (Written.checkAll d (d.P.scopes d.cls) ws) → Holds (fun vs => vs = ws ∧ Written.anyGeneric ws = false) (Judge.writtens f c ts)
  | [], [], _, _, _ => ⟨rfl, rfl⟩
  | [], _ :: _, _, s, _ => s.elim
  | _ :: _, [], _, s, _ => s.elim
  | t :: ts, w :: ws, q, s, k => by
    simp only [Judge.coveredTypes, Bool.and_eq_true] at q
    simp only [Written.checkAll, clear_append] at k
    exact holds_map (holds_both (written_only O t w q.1 s.1 k.1) (writtens_only O ts ws q.2 s.2 k.2)) fun ⟨v, vs⟩ ⟨⟨a, b⟩, a', b'⟩ =>
      ⟨by simp only at a a'; rw [a, a'], by rw [Written.anyGeneric, b, b']; rfl⟩

theorem part_only (O : Outer f c d) {first : UInt32} : ∀ (p : Syntax.TypeSegment) (l : At) (n : NameId) (args : List Written) (m : TypeName), Judge.coveredPart p →
    Same (partNode f.text p) (Part.node d.P.text d.root (.mk l n args m)) → Clear (d.isType true "2.3.3c" l (d.P.typeNamed (d.P.scopes d.cls) n) m) →
    Clear (Written.checkAll d (d.P.scopes d.cls) args) →
    Holds (fun v => v = .mk l n args m ∧ (Part.mk l n args m).generic = false) (Judge.part f c first (fun x => c.P.typeNamed (c.P.scopes c.cls) x) p)
  | .mk loc name args', l, n, args, m, q, s, k, ks => by
    simp only [Judge.coveredPart, Bool.and_eq_true] at q
    rw [partNode] at s
    rw [same_made s] at s
    obtain ⟨nx, e, i, s⟩ := s
    simp only [Says.part.injEq] at e
    obtain rfl := placed_only (i rfl rfl).symm (by simpa [Judge.numberedNode] using q.1)
    refine holds_map (holds_both (type_name O nx e.symm k) (writtens_only O args' args q.2 s ks)) fun ⟨_, _⟩ ⟨⟨a, b, z⟩, a', b'⟩ => ?_
    simp only at a b a' ⊢
    subst a a'
    refine ⟨by rw [Judge.at_, O.root, Fill.name, z], ?_⟩
    simp only [Part.generic, b', Bool.or_false, Bool.and_eq_false_iff]
    exact .inr (language_plain b)

end

/-- §1.4.1.4 A type that is written, with what it is. -/
theorem typed_only (O : Outer f c d) {t : Syntax.TypeExpr} {w : Written} {ty : Ty} (q : Judge.coveredType t) (s : Same (typeNode f.text t) (w.node d.P.text d.root))
    (k : Clear (d.typed (some w) ty)) : Holds (· = (w, ty)) (Judge.typed f c t) := by
  simp only [Ctx.typed, clear_append, ne_eq, String.reduceEq, not_false_eq_true, clear_unless, Bool.and_eq_true, beq_iff_eq] at k
  refine holds_bind (written_only O t w q s k.1) fun v ⟨a, b⟩ => ?_
  subst a
  simp only [b, Bool.false_eq_true, or_false] at k
  rw [k.2.1]
  exact rfl

end Meaning.Proof
