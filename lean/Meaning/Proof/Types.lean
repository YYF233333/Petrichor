/-
A type that the source writes with names of the language alone is the same type in every reading.
-/
import Meaning.Judge.Body
import Meaning.Proof.Expr

namespace Meaning.Proof
open Types (Ty NameId DeclId)

/-- §2.3.3c The type of the language that a name means, whatever the files declare. -/
def ofLanguage (name : String) : Option TypeName :=
  match name with
  | "void" => some .void
  | "Variant" => some .variant
  | _ => (builtinNames.lookup name).map .builtin

/-- What the function sees and what the code sees in a reading have the same types of the language. -/
structure AgreeTypes (f : Fill) (c d : Ctx) : Prop where
  said : f.said = none
  /-- No type of the reading takes the name of one of the language. -/
  free : ∀ m x y t, d.P.text m = x → ofLanguage x = some y → (reservedNames.contains x || engineHas "builtins" x) = true → f.types.contains x = false →
    d.P.typeNamed (d.P.scopes d.cls) m = some t → t.means = y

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

theorem type_name (A : AgreeTypes f c d) {id a b : UInt32} {x : String} {m : NameId} {r : String} {loc : At} {means : TypeName}
    (e : d.P.text m = x) (h : d.isType r loc (d.P.typeNamed (d.P.scopes d.cls) m) means = []) :
    Holds (fun t => t = means ∧ Judge.isLanguage t) (Judge.typeName f c id a b x (c.P.typeNamed (c.P.scopes c.cls) (f.id x))) := by
  unfold Judge.typeName
  rw [show f.meant a b = none by simp [Fill.meant, A.said], A.said]
  simp only
  split
  · rename_i hid found
    split
    · rename_i l
      refine ⟨?_, l⟩
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', bne_eq_false_iff_eq] at hid
      obtain ⟨⟨⟨_, o⟩, r'⟩, tx⟩ := hid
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
        have g := global_language g l
        unfold Ctx.isType at h
        split at h
        · simp at h
        · rename_i t e'
          simp only [List.append_eq_nil_iff, need_nil, beq_iff_eq] at h
          exact (A.free m x _ t e g r' o e').symm.trans h.1
    · trivial
  · trivial

/-- What two written types have alike: the type, and that it is one of the language. -/
def Alike {α : Type} (a b : Option α) (P : α → Prop) : Prop := a = b ∧ ∀ x, a = some x → P x

theorem plain_options {t : Ty} (h : plain t) : ∀ n, plain (Types.Ty.options n t)
  | 0 => h
  | n + 1 => plain_options h n

theorem part_ty {l l' : At} {n n' : NameId} {args args' : List Written} {m m' : TypeName} (e : m = m') (l1 : Judge.isLanguage m)
    (h : Alike (Written.tys args) (Written.tys args') (∀ u ∈ ·, plain u)) :
    Alike (Part.ty (.mk l n args m)) (Part.ty (.mk l' n' args' m')) (plain ·) := by
  subst e
  refine ⟨by unfold Part.ty; simp only [h.1], fun u e => ?_⟩
  unfold Part.ty at e
  split at e <;> simp only [Judge.isLanguage, Bool.false_eq_true] at l1 <;> (try split at e) <;>
    simp only [Option.some.injEq, reduceCtorEq] at e <;> subst e <;> simp_all [Alike, plain]

theorem parts_fit (A : AgreeTypes f c d) {root first : UInt32} {before : TypeName} : ∀ (ms : List Syntax.TypeSegment) (ps : List Part),
    Sames (partNodes f.text ms) (Part.nodes d.P.text root ps) → Holds (fun v => v = [] ∧ ps = []) (Judge.parts f c first before ms)
  | [], [], _ => ⟨rfl, rfl⟩
  | [], _ :: _, s => s.elim
  | _ :: _, _, _ => by simp only [Judge.parts, A.said]; trivial

mutual

theorem written_fit (A : AgreeTypes f c d) {root : UInt32} : ∀ (t : Syntax.TypeExpr) (w : Written), Same (typeNode f.text t) (w.node d.P.text root) →
    w.check d (d.P.scopes d.cls) = [] → Holds (fun v => Alike v.ty w.ty (plain ·)) (Judge.written f c t)
  | .path (.mk loc r ms (some cut)) options, w, s, k => trivial
  | .path (.mk loc r ms none) options, w, s, k => by
    simp only [typeNode] at s
    rw [same_made s] at s
    cases w with
    | paren => exact nomatch s.2.1
    | path l p ps o =>
      obtain ⟨lp, n, args, m⟩ := p
      simp only [Written.check, List.append_eq_nil_iff] at k
      obtain ⟨_, e, _, s1, s2⟩ := s
      simp only [Says.path.injEq] at e
      refine holds_bind (part_fit A r lp n args m s1 k.1.1 k.1.2) fun v ⟨a, b⟩ => holds_map (parts_fit A ms ps s2) fun vs ⟨e1, e2⟩ => ?_
      subst e e1 e2
      refine ⟨by simp only [Written.ty, List.getLast?_nil, a], fun u h => ?_⟩
      simp only [Written.ty, List.getLast?_nil] at h
      repeat' split at h
      all_goals simp only [Option.some.injEq, reduceCtorEq] at h
      · subst h; exact b _ (by assumption)
      · subst h; exact plain_options (b _ (by assumption)) _
  | .paren loc inner options, w, s, k => by
    simp only [typeNode] at s
    rw [same_made s] at s
    cases w with
    | path => exact nomatch s.2.1
    | paren l w o =>
      simp only [Written.check] at k
      obtain ⟨_, e, _, s1, _⟩ := s
      simp only [Says.paren.injEq] at e
      subst e
      refine holds_map (written_fit A inner w s1 k) fun v ⟨a, b⟩ => ⟨by simp only [Written.ty, a], fun u h => ?_⟩
      simp only [Written.ty, Option.bind_eq_some_iff] at h
      obtain ⟨u', h1, h2⟩ := h
      split at h2 <;> simp only [Option.some.injEq, reduceCtorEq] at h2
      subst h2; exact plain_options (b _ h1) _
  | .func .., _, _, _ => trivial
  | .hole .., _, _, _ => trivial

theorem writtens_fit (A : AgreeTypes f c d) {root : UInt32} : ∀ (ts : List Syntax.TypeExpr) (ws : List Written), Sames (typeNodes f.text ts) (Written.nodes d.P.text root ws) →
    Written.checkAll d (d.P.scopes d.cls) ws = [] → Holds (fun vs => Alike (Written.tys vs) (Written.tys ws) (∀ u ∈ ·, plain u)) (Judge.writtens f c ts)
  | [], [], _, _ => ⟨rfl, by simp [Written.tys]⟩
  | [], _ :: _, s, _ => s.elim
  | _ :: _, [], s, _ => s.elim
  | t :: ts, w :: ws, s, k => by
    simp only [Written.checkAll, List.append_eq_nil_iff] at k
    refine holds_map (holds_both (written_fit A t w s.1 k.1) (writtens_fit A ts ws s.2 k.2)) fun ⟨v, vs⟩ ⟨a, b⟩ => ?_
    refine ⟨by rw [Written.tys, Written.tys, a.1, b.1], fun us e => ?_⟩
    rw [Written.tys] at e
    split at e <;> simp only [Option.some.injEq, reduceCtorEq] at e
    rename_i e1 e2
    subst e
    exact fun u m => (List.mem_cons.mp m).elim (fun m => m ▸ a.2 _ e1) (b.2 _ e2 u)

theorem part_fit (A : AgreeTypes f c d) {root first : UInt32} : ∀ (p : Syntax.TypeSegment) (l : At) (n : NameId) (args : List Written) (m : TypeName) {r : String},
    Same (partNode f.text p) (Part.node d.P.text root (.mk l n args m)) → d.isType r l (d.P.typeNamed (d.P.scopes d.cls) n) m = [] →
    Written.checkAll d (d.P.scopes d.cls) args = [] → Holds (fun v => Alike v.ty (Part.ty (.mk l n args m)) (plain ·)) (Judge.part f c first (fun x => c.P.typeNamed (c.P.scopes c.cls) x) p)
  | .mk loc name args', l, n, args, m, r, s, k, ks => by
    rw [partNode] at s
    rw [same_made s] at s
    obtain ⟨_, e, _, s⟩ := s
    simp only [Says.part.injEq] at e
    exact holds_map (holds_both (type_name A e.symm k) (writtens_fit A args' args s ks)) fun _ ⟨⟨a, b⟩, c⟩ => part_ty a b c

end

/-- §1.4.1.4 A type that is written, where the reading says what it is. -/
theorem typed_fit (A : AgreeTypes f c d) {t : Syntax.TypeExpr} {w : Written} {ty : Ty} {root : UInt32} (s : Same (typeNode f.text t) (w.node d.P.text root))
    (k : d.typed (some w) ty = []) : Holds (fun v => v.2 = ty ∧ plain ty) (Judge.typed f c t) := by
  simp only [Ctx.typed, List.append_eq_nil_iff, need_nil, Bool.and_eq_true, beq_iff_eq] at k
  refine holds_bind (written_fit A t w s k.1) fun v ⟨a, b⟩ => ?_
  rw [a, k.2.1] at *
  exact ⟨rfl, b ty rfl⟩

end Meaning.Proof
