import Front.InputDecode
import Front.Proof.TreeForms
import Front.Proof.TreeRead

/-!
What `InputWire.read` gives is what was written: `read_encode` and `read_only`.

A form of Front.InputWire and the `Get` of it are written apart, once for the
bytes and once for the value, so each pair has a `Law`, and a `Law` of a whole
follows from those of its parts. The trees rest on Front.Proof.TreeRead, which
goes from bytes to nodes, and Front.Proof.TreeForms, from nodes to the forms of
the tree.
-/

namespace Syntax
open SyntaxKinds
open Types (NameId)

/-! ## Declarations -/

theorem TypePath.not_missing (of : TypePath) : missing? (of.raw 0) = none := by cases of; rfl

theorem Constraint.back (c : Constraint) : Constraint.ofRaw? c.raw = some c := by
  cases c with
  | path of => simp [Constraint.raw, Constraint.ofRaw?, TypePath.back, of.not_missing]
  | missing loc => simp [Constraint.raw, Constraint.ofRaw?, Hole.raw, leaf, missing?]

theorem Constraint.only {r : Raw} {c : Constraint} (e : Constraint.ofRaw? r = some c) : c.raw = r := by
  unfold Constraint.ofRaw? at e
  split at e
  · rename_i h; cases e; exact missing_only h
  · simp only [bind_some, pure_some] at e
    obtain ⟨_, h, rfl⟩ := e
    exact TypePath.only _ h

theorem mapM_back {α : Type} {of? : Raw → Option α} {raw : α → Raw} (back : ∀ a, of? (raw a) = some a) :
    ∀ as : List α, (as.map raw).mapM of? = some as
  | [] => rfl
  | a :: as => by simp [back a, mapM_back back as]

theorem mapM_only {α : Type} {of? : Raw → Option α} {raw : α → Raw} (only : ∀ {r a}, of? r = some a → raw a = r) :
    ∀ {rs : List Raw} {as : List α}, rs.mapM of? = some as → as.map raw = rs
  | [], as, e => by simp at e; simp [e]
  | r :: rs, as, e => by
    simp only [List.mapM_cons, bind_some, pure_some] at e
    obtain ⟨_, h, _, hs, rfl⟩ := e
    simp [only h, mapM_only only hs]

theorem TypeParam.back (p : TypeParam) : TypeParam.ofRaw? p.raw = some p := by
  simp [TypeParam.raw, listed, TypeParam.ofRaw?, mapM_back Constraint.back]

theorem TypeParam.only {r : Raw} {p : TypeParam} (e : TypeParam.ofRaw? r = some p) : p.raw = r := by
  unfold TypeParam.ofRaw? at e
  split at e
  · simp only [bind_some, pure_some, exactly_ok] at e
    obtain ⟨_, ha, _, h, rfl⟩ := e
    simp [TypeParam.raw, listed, mapM_only Constraint.only h, ha, attributes]
  · cases e

theorem Base.back (x : Base) : Base.ofRaw? x.raw = some x := by
  cases x with
  | path of =>
    have h := TypePath.back of
    have no := of.not_missing
    cases of
    simp_all [Base.raw, Base.ofRaw?, TypePath.raw, listed]
  | script loc file => simp [Base.raw, Base.ofRaw?, leaf]
  | missing loc => simp [Base.raw, Base.ofRaw?, Hole.raw, leaf, missing?]

theorem Base.only {r : Raw} {x : Base} (e : Base.ofRaw? r = some x) : x.raw = r := by
  unfold Base.ofRaw? at e
  split at e
  · simp only [bind_some, pure_some, exactly_ok] at e
    obtain ⟨_, ha, rfl⟩ := e
    simp [Base.raw, leaf, ha, attributes]
  · split at e
    · rename_i h; cases e; exact missing_only h
    · simp only [bind_some, pure_some] at e
      obtain ⟨_, h, rfl⟩ := e
      exact TypePath.only _ h

theorem Extends.back (x : Extends) : Extends.ofRaw? x.raw = some x := by
  simp [Extends.raw, slotted, Slots.all, Extends.ofRaw?, Base.back]

theorem Extends.only {r : Raw} {x : Extends} (e : Extends.ofRaw? r = some x) : x.raw = r := by
  unfold Extends.ofRaw? at e
  split at e
  · simp only [bind_some, pure_some, exactly_ok] at e
    obtain ⟨_, ha, _, h, rfl⟩ := e
    simp [Extends.raw, slotted, Slots.all, Base.only h, ha, attributes]
  · cases e

theorem Field.back (x : Field) : Field.ofRaw? x.raw = some x := by
  simp [Field.raw, slotted, Slots.all, Field.ofRaw?, TypeExpr.back]

theorem Field.only {r : Raw} {x : Field} (e : Field.ofRaw? r = some x) : x.raw = r := by
  unfold Field.ofRaw? at e
  split at e
  · simp only [bind_some, pure_some, exactly_ok] at e
    obtain ⟨_, ha, _, h, rfl⟩ := e
    simp [Field.raw, slotted, Slots.all, TypeExpr.only _ h, ha, attributes]
  · cases e

@[simp] theorem has_setter (a : Bool) : on (attributes [(.setter, a)]) .setter = a := by cases a <;> rfl

theorem Accessor.back (x : Accessor) : Accessor.ofRaw? x.raw = some x := by
  cases x <;> simp [Accessor.raw, slotted, leaf, Slots.all, Accessor.ofRaw?, Param.part_back, Stmt.part_back]

theorem Accessor.only {r : Raw} {x : Accessor} (e : Accessor.ofRaw? r = some x) : x.raw = r := by
  unfold Accessor.ofRaw? at e
  split at e
  · simp only [bind_some, pure_some, exactly_ok] at e
    obtain ⟨_, ha, _, h, _, h', rfl⟩ := e
    simp [Accessor.raw, slotted, Slots.all, Param.part_only _ h, Stmt.part_only _ h', ha, attributes]
  · simp only [bind_some, pure_some, exactly_ok] at e
    obtain ⟨_, ha, _, h, rfl⟩ := e
    simp [Accessor.raw, slotted, Slots.all, Stmt.part_only _ h, ha, attributes]
  · simp only [bind_some, pure_some, exactly_ok] at e
    obtain ⟨_, ha, rfl⟩ := e
    simp [Accessor.raw, leaf, ← ha]
  · cases e

end Syntax

namespace Front.InputWire
open Types Syntax
open CoreK (Role)

/-- `get` reads what `form` writes, words and trees, whatever follows, and the
trees that it takes are those of what it gives. -/
structure Law {α : Type} (form : Form α) (get : Get α) : Prop where
  adds : ∀ a, ∃ t, ∀ b, form.words a b = b ++ t
  back : ∀ a b c rs, get (form.words a b ++ c) b.size (form.trees a ++ rs) = some (a, (form.words a b).size, rs)
  only : ∀ {b i rs a j rest}, get b i rs = some (a, j, rest) → rs = form.trees a ++ rest

namespace Law
variable {α β : Type}

theorem plain (c : Codec α) : Law (.plain c) (.plain c) where
  adds a := (c.law a).adds
  back a b c' rs := by
    simp only [Get.plain, Get.words, Form.plain, (c.law a).back b c', List.nil_append]
  only h := by
    simp only [Get.plain, Get.words] at h
    split at h
    · cases h; rfl
    · cases h

theorem nothing {a : α} (h : ∀ b, a = b) : Law .nothing (.nothing a) where
  adds _ := ⟨.empty, fun b => by simp [Form.nothing]⟩
  back a' b c rs := by cases h a'; rfl
  only e := by cases e; rfl

theorem tree {raw : α → Raw} {of? : Raw → Option α} (back : ∀ a, of? (raw a) = some a)
    (only : ∀ {r a}, of? r = some a → raw a = r) : Law (.tree raw) (.tree of?) where
  adds _ := ⟨.empty, fun b => by simp [Form.tree]⟩
  back a b c rs := by simp [Get.tree, Form.tree, back]
  only {b i rs a j rest} e := by
    cases rs with
    | nil => cases e
    | cons r rs =>
      simp only [Get.tree, Option.map_eq_some_iff] at e
      obtain ⟨_, h, e⟩ := e
      cases e
      simp [Form.tree, only h]

theorem dependent {β : α → Type} {f : Form α} {g : Get α} {f' : (a : α) → Form (β a)} {g' : (a : α) → Get (β a)}
    (x : Law f g) (y : ∀ a, Law (f' a) (g' a)) : Law (f.dependent f') (g.dependent g') where
  adds := fun ⟨a, c⟩ => by
    obtain ⟨t, h⟩ := x.adds a
    obtain ⟨u, h'⟩ := (y a).adds c
    exact ⟨t ++ u, fun b => by simp only [Form.dependent]; rw [h', h, ByteArray.append_assoc]⟩
  back := fun ⟨a, c⟩ b d rs => by
    obtain ⟨u, h'⟩ := (y a).adds c
    have first := x.back a b (u ++ d) ((f' a).trees c ++ rs)
    have second := (y a).back c (f.words a b) d rs
    simp only [Get.dependent, Form.dependent, List.append_assoc]
    rw [h', ByteArray.append_assoc, first]
    simp only [Option.bind_some]
    rw [← ByteArray.append_assoc, ← h', second]
    rfl
  only {b i rs a j rest} h := by
    simp only [Get.dependent, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨_, _, _⟩, h, ⟨_, _, _⟩, h', e⟩ := h
    cases e
    have second := (y _).only h'
    dsimp only at second
    simp only [Form.dependent, List.append_assoc]
    rw [x.only h, second]

theorem pair {f : Form α} {g : Get α} {f' : Form β} {g' : Get β} (x : Law f g) (y : Law f' g') :
    Law (f.pair f') (g.pair g') where
  adds := fun (a, c) => (dependent x fun _ => y).adds ⟨a, c⟩
  back := fun (a, c) b d rs => by
    obtain ⟨u, h'⟩ := y.adds c
    have first := x.back a b (u ++ d) (f'.trees c ++ rs)
    have second := y.back c (f.words a b) d rs
    simp only [Get.pair, Form.pair, List.append_assoc]
    rw [h', ByteArray.append_assoc, first]
    simp only [Option.bind_some]
    rw [← ByteArray.append_assoc, ← h', second]
    rfl
  only {b i rs a j rest} h := by
    simp only [Get.pair, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨_, _, _⟩, h, ⟨_, _, _⟩, h', e⟩ := h
    cases e
    have second := y.only h'
    dsimp only at second
    simp only [Form.pair, List.append_assoc]
    rw [x.only h, second]

/-- A type whose values are written as others. -/
theorem as {f : Form β} {g : Get β} (x : Law f g) {to : α → β} {from_ : β → α} (h : ∀ a, from_ (to a) = a)
    (h' : ∀ b, to (from_ b) = b) : Law (f.as to) (g.map from_) where
  adds a := x.adds (to a)
  back a b c rs := by simp only [Get.map, Form.as, x.back, Option.map_some, h]
  only {b i rs a j rest} e := by
    simp only [Get.map, Option.map_eq_some_iff] at e
    obtain ⟨⟨_, _, _⟩, e, e'⟩ := e
    cases e'
    simp only [Form.as, h']
    exact x.only e

theorem word_back (w : UInt32) (b c : ByteArray) (rs : List Raw) :
    Get.words Read.word (Codec.putWord w b ++ c) b.size rs = some (w, (Codec.putWord w b).size, rs) := by
  simp only [Get.words, (Codec.putWord_reads w).back b c]

theorem option {f : Form α} {g : Get α} (x : Law f g) : Law f.option g.option where
  adds a := by
    cases a with
    | none => exact (Codec.putWord_reads 0).adds
    | some a =>
      obtain ⟨t, h⟩ := (Codec.putWord_reads 1).adds
      obtain ⟨u, h'⟩ := x.adds a
      exact ⟨t ++ u, fun b => by simp only [Form.option]; rw [h', h, ByteArray.append_assoc]⟩
  back a b c rs := by
    cases a with
    | none =>
      simp only [Get.option, Get.tagged, Form.option, word_back, Option.bind_some, List.nil_append]
      rfl
    | some a =>
      obtain ⟨u, h'⟩ := x.adds a
      simp only [Get.option, Get.tagged, Form.option]
      rw [h', ByteArray.append_assoc, word_back, ← ByteArray.append_assoc, ← h']
      simp only [Option.bind_some, Get.map, x.back, Option.map_some]
  only {b i rs a j rest} e := by
    simp only [Get.option, Get.tagged, Option.bind_eq_some_iff] at e
    obtain ⟨⟨w, k, rs'⟩, h, e⟩ := e
    obtain rfl : rs = rs' := (plain Codec.word).only h
    dsimp only at e
    split at e
    · cases e; rfl
    · simp only [Get.map, Option.map_eq_some_iff] at e
      obtain ⟨⟨_, _, _⟩, e, e'⟩ := e
      cases e'
      exact x.only e
    · cases e

theorem many_adds {f : Form α} {g : Get α} (x : Law f g) : ∀ as : List α, ∃ t, ∀ b, Codec.putMany f.words as b = b ++ t
  | [] => ⟨.empty, fun b => by simp [Codec.putMany]⟩
  | a :: as => by
    obtain ⟨t, h⟩ := x.adds a
    obtain ⟨u, h'⟩ := many_adds x as
    exact ⟨t ++ u, fun b => by
      rw [show Codec.putMany f.words (a :: as) b = Codec.putMany f.words as (f.words a b) from rfl, h', h, ByteArray.append_assoc]⟩

theorem many_back {f : Form α} {g : Get α} (x : Law f g) : ∀ (as done : List α) (b c : ByteArray) (rs : List Raw),
    Get.many g as.length done (Codec.putMany f.words as b ++ c) b.size (as.flatMap f.trees ++ rs)
      = some (done.reverse ++ as, (Codec.putMany f.words as b).size, rs)
  | [], done, b, c, rs => by simp [Get.many, Get.nothing, Codec.putMany]
  | a :: as, done, b, c, rs => by
    obtain ⟨u, h⟩ := many_adds x as
    have put : Codec.putMany f.words (a :: as) b = Codec.putMany f.words as (f.words a b) := rfl
    have rest := many_back x as (a :: done) (f.words a b) c rs
    simp only [Get.many, List.length_cons, List.flatMap_cons, List.append_assoc]
    rw [put, h, ByteArray.append_assoc, x.back, ← ByteArray.append_assoc, ← h]
    simp only [Option.bind_some, rest, List.reverse_cons, List.append_assoc, List.singleton_append]

theorem many_only {f : Form α} {g : Get α} (x : Law f g) : ∀ (n : Nat) (done : List α) {b : ByteArray} {i : Nat}
    {rs : List Raw} {as : List α} {j : Nat} {rest : List Raw}, Get.many g n done b i rs = some (as, j, rest) →
    ∃ new, as = done.reverse ++ new ∧ rs = new.flatMap f.trees ++ rest
  | 0, done, b, i, rs, as, j, rest, h => by cases h; exact ⟨[], by simp, by simp⟩
  | n + 1, done, b, i, rs, as, j, rest, h => by
    simp only [Get.many, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, k, rs'⟩, h, h'⟩ := h
    obtain ⟨new, e, e'⟩ := many_only x n (a :: done) h'
    dsimp only at e'
    exact ⟨a :: new, by simp [e], by rw [x.only h, e']; simp⟩

theorem list {f : Form α} {g : Get α} (x : Law f g) : Law f.list g.list where
  adds as := by
    obtain ⟨t, h⟩ := (Codec.putNat_reads as.length 0).adds
    obtain ⟨u, h'⟩ := many_adds x as
    exact ⟨t ++ u, fun b => by simp only [Form.list]; rw [h', h, ByteArray.append_assoc]⟩
  back as b c rs := by
    obtain ⟨u, h'⟩ := many_adds x as
    have first := (plain Codec.nat).back as.length b (u ++ c) (as.flatMap f.trees ++ rs)
    simp only [Form.plain, List.nil_append] at first
    simp only [Get.list, Form.list]
    rw [h', ByteArray.append_assoc, show Codec.putNat as.length b = Codec.nat.put as.length b from rfl, first]
    simp only [Option.bind_some]
    rw [← ByteArray.append_assoc, ← h', many_back x as []]
    rfl
  only {b i rs as j rest} h := by
    simp only [Get.list, Option.bind_eq_some_iff] at h
    obtain ⟨⟨n, k, rs'⟩, h, h'⟩ := h
    obtain rfl : rs = rs' := (plain Codec.nat).only h
    obtain ⟨new, e, e'⟩ := many_only x n [] h'
    dsimp only at e'
    simp only [List.reverse_nil, List.nil_append] at e
    rw [e, e']
    rfl

/-! ## The parts of a declaration -/

theorem typeParam : Law InputWire.typeParam Get.typeParam := tree Syntax.TypeParam.back Syntax.TypeParam.only
theorem base : Law InputWire.base Get.base := tree Extends.back Extends.only
theorem type : Law InputWire.type Get.type := tree TypeExpr.back (TypeExpr.only _)
theorem expr : Law InputWire.expr Get.expr := tree Expr.back (Expr.only _)
theorem block : Law InputWire.block Get.block := tree Stmt.part_back (Stmt.part_only _)
theorem params : Law InputWire.params Get.params := tree Param.part_back (Param.part_only _)
theorem annotation : Law InputWire.annotation Get.annotation := tree Annotation.back (Annotation.only _)
theorem field : Law InputWire.field Get.field := tree Field.back Field.only
theorem accessor : Law InputWire.accessor Get.accessor := tree Accessor.back Accessor.only

theorem typing : Law InputWire.typing Get.typing where
  adds a := by
    cases a with
    | written t => exact (Codec.putWord_reads 0).adds
    | inferred e => exact (Codec.putWord_reads 1).adds
    | omitted param =>
      obtain ⟨t, h⟩ := (Codec.putWord_reads 2).adds
      obtain ⟨u, h'⟩ := (loc.option.law param).adds
      exact ⟨t ++ u, fun b => by simp only [InputWire.typing]; rw [h', h, ByteArray.append_assoc]⟩
  back a b c rs := by
    cases a with
    | written t =>
      simp only [Get.typing, Get.tagged, InputWire.typing, word_back, Option.bind_some, Get.map, List.singleton_append]
      simp [Get.type, Get.tree, TypeExpr.back]
    | inferred e =>
      simp only [Get.typing, Get.tagged, InputWire.typing, word_back, Option.bind_some, Get.map, List.singleton_append]
      simp [Get.expr, Get.tree, Expr.back]
    | omitted param =>
      obtain ⟨u, h'⟩ := (loc.option.law param).adds
      simp only [Get.typing, Get.tagged, InputWire.typing, List.nil_append]
      rw [h', ByteArray.append_assoc, word_back, ← ByteArray.append_assoc, ← h']
      have := (plain loc.option).back param (Codec.putWord 2 b) c rs
      simp only [Form.plain, List.nil_append] at this
      simp only [Option.bind_some, Get.map, this, Option.map_some]
  only {b i rs a j rest} e := by
    simp only [Get.typing, Get.tagged, Option.bind_eq_some_iff] at e
    obtain ⟨⟨w, k, rs'⟩, h, e⟩ := e
    obtain rfl : rs = rs' := (plain Codec.word).only h
    dsimp only at e
    split at e
    · simp only [Get.map, Option.map_eq_some_iff] at e
      obtain ⟨⟨_, _, _⟩, e, e'⟩ := e
      cases e'
      exact type.only e
    · simp only [Get.map, Option.map_eq_some_iff] at e
      obtain ⟨⟨_, _, _⟩, e, e'⟩ := e
      cases e'
      exact expr.only e
    · simp only [Get.map, Option.map_eq_some_iff] at e
      obtain ⟨⟨_, _, _⟩, e, e'⟩ := e
      cases e'
      exact (plain loc.option).only e
    · cases e

theorem param : Law InputWire.param Get.param :=
  ((plain paramWords).pair (option type)).as (fun _ => rfl) (fun _ => rfl)

theorem head : Law InputWire.head Get.head :=
  ((list typeParam).pair ((option base).pair ((list type).pair ((option type).pair ((list param).pair
    ((list field).pair ((list accessor).pair (option expr)))))))).as (fun _ => rfl) (fun _ => rfl)

theorem body : (r : Role) → Law (InputWire.body r) (Get.body r)
  | .func | .getter => block
  | .setter => params.pair block
  | .init | .default _ => expr
  | .annotation _ => annotation

/-! ## The inputs -/

theorem source : (i : Item) → Law (InputWire.source i) (Get.source i)
  | .alias .. => expr
  | .const _ => option expr
  | .base _ => option base
  | .params _ => list typeParam
  | .cls _ | .iface _ => list type
  | .type .. => typing
  | .legal _ => head
  | .body b => body b.role
  | .required _ | .loaded _ => nothing fun _ => rfl

theorem item : Law InputWire.item Get.item := (plain Wire.item).dependent source

theorem cycle : Law InputWire.cycle Get.cycle := list item

theorem pieceSource : (p : Out.Piece) → Law (InputWire.pieceSource p) (Get.pieceSource p)
  | .decl _ => head
  | .body b => body b.role

theorem probe : Law InputWire.probe Get.probe :=
  (((plain Wire.piece).dependent pieceSource).pair (plain Codec.word)).as (fun _ => rfl) (fun _ => rfl)

theorem directive : Law InputWire.directive Get.directive :=
  ((plain (Wire.declId.pair Codec.nat)).pair annotation).as (fun _ => rfl) (fun _ => rfl)

theorem file : Law InputWire.file Get.file :=
  ((plain Codec.word).pair ((list ((plain Wire.declId).pair head)).pair
    ((list ((plain Wire.bodyId).dependent fun b => body b.role)).pair (list directive)))).as (fun _ => rfl) (fun _ => rfl)

end Law

/-! ## Where words and trees stand -/

theorem from_start {b : ByteArray} {l : Bytes} {j : Nat} (h : At b 0 l j) : b.data.toList = l ++ b.data.toList.drop j := by
  obtain ⟨⟨t, e⟩, rfl⟩ := h
  simp only [List.drop_zero] at e
  rw [← e, Nat.zero_add, List.drop_left]

theorem putWord_bytes (w : UInt32) (b : ByteArray) : (Codec.putWord w b).data.toList = b.data.toList ++ u32 w := by
  simp [Codec.putWord_append, u32]

theorem wordsAt_ok {b : ByteArray} {i stop : Nat} : wordsAt b = .ok (i, stop) ↔
    ∃ size, At b 0 (u32 size) i ∧ stop = i + size.toNat ∧ stop ≤ b.size := by
  unfold wordsAt
  constructor
  · intro h
    split at h
    · cases h
    · rename_i size next e
      dsimp only at h
      split at h
      · rename_i fits
        cases h
        exact ⟨size, Read.word_ok.mp e, rfl, fits⟩
      · cases h
  · rintro ⟨size, h, rfl, fits⟩
    rw [Read.word_ok.mpr h]
    simp only [fits, ite_true]

theorem readTrees_only {b : ByteArray} : ∀ (n place : Nat) {rs : List Raw}, place ≤ b.size →
    readTrees b n place = .ok rs → b.data.toList.drop place = rs.flatMap Raw.bytes
  | n, place, rs, inside, h => by
    have all : b.data.toList.drop b.size = [] := List.drop_eq_nil_of_le (Nat.le_of_eq b.data.length_toList)
    unfold readTrees at h
    split at h
    · split at h
      · cases h; simp_all
      · cases h
    · rename_i n
      split at h
      · cases h; simp_all
      · split at h
        · cases h
        · rename_i r next e
          have e := Raw.read_only _ _ e
          cases h' : readTrees b n next with
          | error _ => rw [h'] at h; cases h
          | ok rest =>
            rw [h'] at h
            cases h
            have more := readTrees_only n next (e.of_size inside) h'
            obtain ⟨⟨t, start⟩, rfl⟩ := e
            rw [← List.drop_drop, ← start, List.drop_left] at more
            rw [← start, more, List.flatMap_cons]

theorem readTrees_all {b : ByteArray} : ∀ (rs : List Raw) {n place : Nat}, (∀ r ∈ rs, ∀ x ∈ r.nodes, x.Readable) →
    b.data.toList.drop place = rs.flatMap Raw.bytes → place ≤ b.size → rs.length ≤ n → readTrees b n place = .ok rs
  | [], n, place, _, h, inside, _ => by
    have : place = b.size := by
      have := congrArg List.length h
      simp only [List.flatMap_nil, List.length_drop, List.length_nil, Array.length_toList] at this
      simp only [ByteArray.size] at *
      omega
    unfold readTrees
    split <;> simp [this]
  | r :: rs, n, place, ok, h, inside, long => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at long; omega⟩
    rw [List.flatMap_cons] at h
    have here : At b place r.bytes (place + r.bytes.length) := ⟨⟨_, h.symm⟩, rfl⟩
    obtain ⟨c, l, e, -⟩ := r.begins
    have some_ : r.bytes ≠ [] := by simp [e]
    have fits := here.size some_
    have more := List.length_pos_iff.mpr some_
    unfold readTrees
    rw [ite_eq_right (by omega), Raw.read_all r (by omega) (ok r (by simp)) here]
    dsimp only
    rw [readTrees_all rs (fun x m => ok x (.tail _ m)) (by rw [← List.drop_drop, h, List.drop_left]) fits (by simpa using long)]
    rfl

/-! ## The whole input -/

variable {α : Type} {form : Form α} {get : Get α}

theorem encode_data (x : Given form) : (encode x).data.toList = u32 (.ofNat x.words.size) ++ (x.words.data.toList ++
    (form.trees x.value).flatMap Raw.bytes) := by
  simp [encode, bytes, putWord_bytes]

/-- What is written is read back. -/
theorem read_encode (law : Law form get) (x : Given form) (size : x.words.size < 2 ^ 32) :
    read get (encode x) = .ok (x.errors, x.value) := by
  have length : (UInt32.ofNat x.words.size).toNat = x.words.size := UInt32.toNat_ofNat_of_lt' size
  have parts := encode_data x
  have total : (encode x).size = 4 + x.words.size + ((form.trees x.value).flatMap Raw.bytes).length := by
    have := congrArg List.length parts
    simp only [Array.length_toList, List.length_append, u32, List.length_cons, List.length_nil] at this
    simp only [ByteArray.size] at *
    omega
  have at_ : wordsAt (encode x) = .ok (4, 4 + x.words.size) :=
    wordsAt_ok.mpr ⟨_, ⟨⟨_, by rw [List.drop_zero, parts]⟩, rfl⟩, by rw [length], by omega⟩
  have front : encode x = (Codec.putWord (.ofNat x.words.size) .empty ++ x.words) ++
      ((form.trees x.value).flatMap Raw.bytes).toByteArray := by
    apply ByteArray.ext
    apply Array.ext'
    rw [parts]
    simp [putWord_bytes]
  have trees : readTrees (encode x) (encode x).size (4 + x.words.size) = .ok (form.trees x.value) := by
    refine readTrees_all _ (fun r m n h => Raw.readable_of_keeps ((x.kept r m).keeps n h)) ?_ (by omega) ?_
    · rw [parts, ← List.append_assoc]
      exact List.drop_left' (by simp [u32]; omega)
    · have : ∀ rs : List Raw, rs.length ≤ (rs.flatMap Raw.bytes).length := by
        intro rs
        induction rs with
        | nil => simp
        | cons r rs ih =>
          obtain ⟨c, l, e, -⟩ := r.begins
          simp only [List.length_cons, List.flatMap_cons, List.length_append, e]
          omega
      have := this (form.trees x.value)
      omega
  obtain ⟨t, h⟩ := (Codec.bool.law x.errors).adds
  obtain ⟨u, h'⟩ := law.adds x.value
  have words (b : ByteArray) : form.words x.value (Codec.bool.put x.errors b) = b ++ x.words := by
    rw [Given.words, h', h', h, h, ByteArray.empty_append, ByteArray.append_assoc]
  have start : (Codec.putWord (.ofNat x.words.size) .empty).size = 4 := by simp [Codec.putWord_size]
  have flag := (Law.plain Codec.bool).back x.errors (Codec.putWord (.ofNat x.words.size) .empty)
    (u ++ ((form.trees x.value).flatMap Raw.bytes).toByteArray) (form.trees x.value)
  have rest := law.back x.value (Codec.bool.put x.errors (Codec.putWord (.ofNat x.words.size) .empty))
    ((form.trees x.value).flatMap Raw.bytes).toByteArray []
  simp only [Form.plain, List.nil_append] at flag
  rw [← ByteArray.append_assoc, ← h', words, ← front, start] at flag
  rw [words, ← front, List.append_nil, ByteArray.size_append, start] at rest
  have all : ((form.trees x.value).all fun r => (r.check x.errors 0).isSome) = true := by
    simp only [List.all_eq_true]
    exact fun r m => Raw.check_kept.mpr (x.kept r m)
  unfold read
  simp only [at_, bind, Except.bind, trees, flag, all, rest, ite_true]
  rfl

/-- What is read was written: the trees in the bytes are those of the value, to
the last byte, and each is one that the parser can make. -/
theorem read_only (law : Law form get) {b : ByteArray} {errors : Bool} {value : α}
    (h : read get b = .ok (errors, value)) :
    (∀ r ∈ form.trees value, r.Kept errors) ∧ ∃ ws, b.data.toList = bytes ws (form.trees value) := by
  unfold read at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i place hw
  obtain ⟨first, stop⟩ := place
  dsimp only at h
  split at h
  · cases h
  rename_i trees ht
  obtain ⟨size, hs, rfl, inside⟩ := wordsAt_ok.mp hw
  split at h
  · cases h
  rename_i flag i trees' hf
  obtain rfl : trees = trees' := (Law.plain Codec.bool).only hf
  by_cases ok : (trees.all fun r => (r.check flag 0).isSome) = true
  · simp only [ok, ite_true, pure, Except.pure] at h
    split at h
    · rename_i value' next hg
      split at h
      · cases h
        have trees_eq := law.only hg
        rw [List.append_nil] at trees_eq
        simp only [List.all_eq_true] at ok
        rw [← trees_eq]
        refine ⟨fun r m => Raw.check_kept.mp (ok r m), ⟨((b.data.toList.drop first).take size.toNat).toArray⟩, ?_⟩
        have rest := readTrees_only _ _ inside ht
        have length : ((b.data.toList.drop first).take size.toNat).length = size.toNat := by
          simp only [List.length_take, List.length_drop, Array.length_toList]
          simp only [ByteArray.size] at inside
          omega
        refine (from_start hs).trans ?_
        rw [bytes, ByteArray.toList_data_append, putWord_bytes]
        simp only [ByteArray.size, List.size_toArray, length, UInt32.ofNat_toNat]
        rw [← rest, List.append_assoc, ← List.drop_drop, List.take_append_drop]
        rfl
      · cases h
    · cases h
  · simp only [ok] at h
    cases h

end Front.InputWire
