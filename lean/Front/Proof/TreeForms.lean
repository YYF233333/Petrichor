import Front.TreeDecode

/-! The forms of the tree and their nodes are two ways to say the same thing:
each `ofRaw?` undoes `raw`, and accepts nothing else. -/

namespace Syntax
open SyntaxKinds
open Types (NameId)

/-! ## Attributes -/

@[simp] theorem has_async (a : Bool) : on (attributes [(.async, a)]) .async = a := by cases a <;> rfl

@[simp] theorem has_rest_elided (a b : Bool) :
    on (attributes [(.rest, a), (.elided, b)]) .rest = a ∧ on (attributes [(.rest, a), (.elided, b)]) .elided = b := by
  cases a <;> cases b <;> exact ⟨rfl, rfl⟩

theorem exactly_ok {attrs : UInt8} {bits : List (Attr × Bool)} {u : Unit} :
    exactly attrs bits = some u ↔ attrs = attributes bits := by
  unfold exactly; split <;> simp_all

@[simp] theorem exactly_self (bits : List (Attr × Bool)) : exactly (attributes bits) bits = some () := by simp [exactly]

/-! ## Holes -/

@[simp] theorem exactly_none : exactly 0 [] = some () := rfl

@[simp] theorem hole_back (loc : Loc) (h : Hole) : Hole.ofRaw? (h.raw loc) = some (loc, h) := by cases h <;> rfl

theorem hole_only {r : Raw} {loc : Loc} {h : Hole} (e : Hole.ofRaw? r = some (loc, h)) : h.raw loc = r := by
  unfold Hole.ofRaw? at e
  split at e <;> simp [Option.bind_eq_some_iff, exactly_ok] at e <;> obtain ⟨rfl, rfl, rfl⟩ := e <;> rfl

theorem missing_only {r : Raw} {loc : Loc} (e : missing? r = some loc) : Hole.missing.raw loc = r := by
  unfold missing? at e
  split at e <;> simp [Option.bind_eq_some_iff, exactly_ok] at e <;> obtain ⟨rfl, rfl⟩ := e <;> rfl

/-! ## Types -/

mutual

theorem TypeExpr.back : ∀ t : TypeExpr, TypeExpr.ofRaw? t.raw = some t
  | .path (.mk loc root members cut) options => by
    simp [TypeExpr.raw, TypePath.raw, listed, TypeExpr.ofRaw?, TypePath.ofItems?, TypeSegment.back root,
      TypeSegment.members_back members cut]
  | .paren loc inner options => by
    simp [TypeExpr.raw, slotted, Slots.all, TypeExpr.ofRaw?, TypeExpr.back inner]
  | .func loc async params ret => by
    simp [TypeExpr.raw, slotted, Slots.all, TypeExpr.ofRaw?, FuncTypeParam.part_back params, TypeExpr.slot_back ret]
  | .hole loc h => by
    cases h <;> simp [TypeExpr.raw, Hole.raw, leaf, listed, TypeExpr.ofRaw?, Hole.ofRaw?]

theorem TypeExpr.slot_back : ∀ t : Option TypeExpr, TypeExpr.ofSlot? (TypeExpr.raw? t) = some t
  | none => by simp [TypeExpr.raw?, TypeExpr.ofSlot?]
  | some t => by simp [TypeExpr.raw?, TypeExpr.ofSlot?, TypeExpr.back t]

theorem TypeExpr.items_back : ∀ ts : List TypeExpr, TypeExpr.ofItems? (TypeExpr.raws ts) = some ts
  | [] => by simp [TypeExpr.raws, TypeExpr.ofItems?]
  | t :: ts => by simp [TypeExpr.raws, TypeExpr.ofItems?, TypeExpr.back t, TypeExpr.items_back ts]

theorem TypeSegment.back : ∀ s : TypeSegment, TypeSegment.ofRaw? s.raw = some s
  | .mk loc name args => by simp [TypeSegment.raw, listed, TypeSegment.ofRaw?, TypeExpr.items_back args]

theorem TypeSegment.members_back : ∀ (ss : List TypeSegment) (cut : Option Loc),
    TypeSegment.ofMembers? (TypeSegment.raws ss ++ (cut.map (Hole.missing.raw ·)).toList) = some (ss, cut)
  | [], none => by simp [TypeSegment.raws, TypeSegment.ofMembers?]
  | [], some loc => by simp [TypeSegment.raws, TypeSegment.ofMembers?, Hole.raw, leaf]
  | s :: ss, cut => by
    have h := TypeSegment.back s
    have hs := TypeSegment.members_back ss cut
    cases s
    simp_all [TypeSegment.raws, TypeSegment.ofMembers?, TypeSegment.raw, listed]

theorem FuncTypeParam.back : ∀ p : FuncTypeParam, FuncTypeParam.ofRaw? p.raw = some p
  | .param loc rest elided type => by
    simp [FuncTypeParam.raw, slotted, Slots.all, FuncTypeParam.ofRaw?, TypeExpr.back type]
  | .missing loc => by simp [FuncTypeParam.raw, Hole.raw, leaf, FuncTypeParam.ofRaw?, missing?]

theorem FuncTypeParam.items_back : ∀ ps : List FuncTypeParam, FuncTypeParam.ofItems? (FuncTypeParam.raws ps) = some ps
  | [] => by simp [FuncTypeParam.raws, FuncTypeParam.ofItems?]
  | p :: ps => by simp [FuncTypeParam.raws, FuncTypeParam.ofItems?, FuncTypeParam.back p, FuncTypeParam.items_back ps]

theorem FuncTypeParam.part_back : ∀ ps : Part (List FuncTypeParam), FuncTypeParam.partOfRaw? (FuncTypeParam.rawPart ps) = some ps
  | .present loc ps => by simp [FuncTypeParam.rawPart, listed, FuncTypeParam.partOfRaw?, FuncTypeParam.items_back ps]
  | .missing loc => by simp [FuncTypeParam.rawPart, Hole.raw, leaf, FuncTypeParam.partOfRaw?, missing?]

end

/-- That a part is smaller than the node it is in. -/
local macro "smaller" : tactic => `(tactic| (simp only [Raw.slots.sizeOf_spec, Raw.list.sizeOf_spec, Raw.chain.sizeOf_spec,
  Option.some.sizeOf_spec, List.cons.sizeOf_spec]; omega))

/-- What a bind in `Option` gives, taken apart. -/
theorem bind_some {α β : Type} {x : Option α} {f : α → Option β} {b : β} :
    (x >>= f) = some b ↔ ∃ a, x = some a ∧ f a = some b := Option.bind_eq_some_iff

theorem pure_some {α : Type} {a b : α} : (pure a : Option α) = some b ↔ a = b := by simp

mutual

theorem TypeExpr.only : ∀ (r : Raw) {t : TypeExpr}, TypeExpr.ofRaw? r = some t → t.raw = r
  | r, t, e => by
    unfold TypeExpr.ofRaw? at e
    split at e <;> simp only [bind_some, pure_some, exactly_ok] at e
    · obtain ⟨p, hp, rfl⟩ := e
      exact TypePath.items_only _ _ hp
    · obtain ⟨t, ht, rfl⟩ := e
      simp [TypeExpr.raw, slotted, Slots.all, TypeExpr.only _ ht]
    · obtain ⟨_, ha, ps, hp, t, ht, rfl⟩ := e
      simp [TypeExpr.raw, slotted, Slots.all, ← ha, FuncTypeParam.part_only _ hp, TypeExpr.slot_only _ ht]
    · obtain ⟨_, h, rfl⟩ := e
      exact hole_only h
termination_by r => (sizeOf r, 0)

theorem TypeExpr.slot_only : ∀ (r : Option Raw) {t : Option TypeExpr}, TypeExpr.ofSlot? r = some t → TypeExpr.raw? t = r
  | none, t, e => by simp only [TypeExpr.ofSlot?, Option.some.injEq] at e; subst e; rfl
  | some r, t, e => by
    simp only [TypeExpr.ofSlot?, bind_some, pure_some] at e
    obtain ⟨t, ht, rfl⟩ := e
    simp [TypeExpr.raw?, TypeExpr.only _ ht]
termination_by r => (sizeOf r, 0)

theorem TypeExpr.items_only : ∀ (rs : List Raw) {ts : List TypeExpr}, TypeExpr.ofItems? rs = some ts → TypeExpr.raws ts = rs
  | [], ts, e => by simp only [TypeExpr.ofItems?, Option.some.injEq] at e; subst e; rfl
  | r :: rs, ts, e => by
    simp only [TypeExpr.ofItems?, bind_some, pure_some] at e
    obtain ⟨t, ht, ts, hts, rfl⟩ := e
    simp [TypeExpr.raws, TypeExpr.only _ ht, TypeExpr.items_only _ hts]
termination_by rs => (sizeOf rs, 0)

theorem TypePath.items_only {loc : Loc} : ∀ (rs : List Raw) {p : TypePath} (options : UInt8), TypePath.ofItems? loc rs = some p →
    p.raw options = .list .typeName rfl loc options .nothing rs
  | [], p, _, e => by simp [TypePath.ofItems?] at e
  | r :: rs, p, options, e => by
    simp only [TypePath.ofItems?, bind_some, pure_some] at e
    obtain ⟨root, hr, ⟨ss, cut⟩, hs, rfl⟩ := e
    simp [TypePath.raw, listed, TypeSegment.only _ hr, TypeSegment.members_only _ hs]
termination_by rs => (sizeOf rs, 0)

theorem TypeSegment.only : ∀ (r : Raw) {s : TypeSegment}, TypeSegment.ofRaw? r = some s → s.raw = r
  | r, s, e => by
    unfold TypeSegment.ofRaw? at e
    split at e
    · simp only [bind_some, pure_some, exactly_ok] at e
      obtain ⟨_, ha, ts, hts, rfl⟩ := e
      simp [TypeSegment.raw, listed, TypeExpr.items_only _ hts, ha, attributes]
    · cases e
termination_by r => (sizeOf r, 0)

theorem TypeSegment.members_only : ∀ (rs : List Raw) {x : List TypeSegment × Option Loc}, TypeSegment.ofMembers? rs = some x →
    TypeSegment.raws x.1 ++ (x.2.map (Hole.missing.raw ·)).toList = rs
  | rs, x, e => by
    unfold TypeSegment.ofMembers? at e
    split at e
    · cases e; rfl
    · simp only [bind_some, pure_some, exactly_ok] at e
      obtain ⟨_, rfl, rfl⟩ := e
      rfl
    · simp only [bind_some, pure_some] at e
      obtain ⟨s, hs, ⟨ss, cut⟩, hss, rfl⟩ := e
      have := TypeSegment.members_only _ hss
      simp_all [TypeSegment.raws, TypeSegment.only _ hs]
termination_by rs => (sizeOf rs, 0)

theorem FuncTypeParam.only : ∀ (r : Raw) {p : FuncTypeParam}, FuncTypeParam.ofRaw? r = some p → p.raw = r
  | r, p, e => by
    unfold FuncTypeParam.ofRaw? at e
    split at e <;> simp only [bind_some, pure_some, exactly_ok] at e
    · obtain ⟨_, ha, t, ht, rfl⟩ := e
      simp [FuncTypeParam.raw, slotted, Slots.all, ← ha, TypeExpr.only _ ht]
    · obtain ⟨_, h, rfl⟩ := e
      exact missing_only h
termination_by r => (sizeOf r, 0)

theorem FuncTypeParam.items_only : ∀ (rs : List Raw) {ps : List FuncTypeParam}, FuncTypeParam.ofItems? rs = some ps →
    FuncTypeParam.raws ps = rs
  | [], ps, e => by simp only [FuncTypeParam.ofItems?, Option.some.injEq] at e; subst e; rfl
  | r :: rs, ps, e => by
    simp only [FuncTypeParam.ofItems?, bind_some, pure_some] at e
    obtain ⟨p, hp, ps, hps, rfl⟩ := e
    simp [FuncTypeParam.raws, FuncTypeParam.only _ hp, FuncTypeParam.items_only _ hps]
termination_by rs => (sizeOf rs, 0)

theorem FuncTypeParam.part_only : ∀ (r : Raw) {p : Part (List FuncTypeParam)}, FuncTypeParam.partOfRaw? r = some p →
    FuncTypeParam.rawPart p = r
  | r, p, e => by
    unfold FuncTypeParam.partOfRaw? at e
    split at e <;> simp only [bind_some, pure_some, exactly_ok] at e
    · obtain ⟨_, ha, ps, hps, rfl⟩ := e
      simp [FuncTypeParam.rawPart, listed, FuncTypeParam.items_only _ hps, ha, attributes]
    · obtain ⟨_, h, rfl⟩ := e
      exact missing_only h
termination_by r => (sizeOf r, 0)

end

/-! ## Expressions, patterns and statements -/

theorem TypePath.back (path : TypePath) : TypePath.ofRaw? (path.raw 0) = some path := by
  cases path
  simp [TypePath.raw, listed, TypePath.ofRaw?, TypePath.ofItems?, TypeSegment.back, TypeSegment.members_back]

theorem TypePath.only (r : Raw) {path : TypePath} (e : TypePath.ofRaw? r = some path) : path.raw 0 = r := by
  unfold TypePath.ofRaw? at e
  split at e
  · simp only [bind_some, exactly_ok] at e
    obtain ⟨_, ha, h⟩ := e
    simp [TypePath.items_only _ _ h, ha, attributes]
  · cases e

@[simp] theorem has_negated (a : Bool) : on (attributes [(.negated, a)]) .negated = a := by cases a <;> rfl

@[simp] theorem has_inferred (a : Bool) : on (attributes [(.inferred, a)]) .inferred = a := by cases a <;> rfl

@[simp] theorem has_parens (a : Bool) : on (attributes [(.parens, a)]) .parens = a := by cases a <;> rfl

@[simp] theorem has_param (a b c : Bool) :
    on (attributes [(.inferred, a), (.rest, b), (.elided, c)]) .inferred = a ∧
    on (attributes [(.inferred, a), (.rest, b), (.elided, c)]) .rest = b ∧
    on (attributes [(.inferred, a), (.rest, b), (.elided, c)]) .elided = c := by
  cases a <;> cases b <;> cases c <;> exact ⟨rfl, rfl, rfl⟩

theorem rest_only {r : Raw} {rs : List Raw} {loc : Loc} (e : rest? r rs = some loc) :
    [leaf .restPattern loc] = r :: rs := by
  unfold rest? at e
  split at e
  · simp only [bind_some, pure_some, exactly_ok] at e
    obtain ⟨_, rfl, rfl⟩ := e
    rfl
  · cases e

/-- A `..` is no pattern. -/
theorem Pattern.no_rest {r : Raw} {rs : List Raw} {x : Pattern} (e : Pattern.ofRaw? r = some x) : rest? r rs = none := by
  cases h : rest? r rs with
  | none => rfl
  | some loc =>
    cases rest_only h
    simp [leaf, Pattern.ofRaw?, Hole.ofRaw?] at e

theorem DictPatternEntry.no_rest {r : Raw} {rs : List Raw} {x : DictPatternEntry} (e : DictPatternEntry.ofRaw? r = some x) :
    rest? r rs = none := by
  cases h : rest? r rs with
  | none => rfl
  | some loc =>
    cases rest_only h
    simp [leaf, DictPatternEntry.ofRaw?, missing?] at e

theorem ConstructorPart.no_rest {r : Raw} {rs : List Raw} {x : ConstructorPart} (e : ConstructorPart.ofRaw? r = some x) :
    rest? r rs = none := by
  cases h : rest? r rs with
  | none => rfl
  | some loc =>
    cases rest_only h
    simp [leaf, ConstructorPart.ofRaw?, Pattern.ofRaw?, Hole.ofRaw?] at e

/-- What is an expression is no named argument. -/
theorem Arg.of_value {r : Raw} {x : Expr} (e : Expr.ofRaw? r = some x) : Arg.ofRaw? r = some (.value x) := by
  unfold Arg.ofRaw?
  split
  · simp [Expr.ofRaw?, Hole.ofRaw?] at e
  · simp [e]

theorem ConstructorPart.of_pattern {r : Raw} {x : Pattern} (e : Pattern.ofRaw? r = some x) :
    ConstructorPart.ofRaw? r = some (.pattern x) := by
  unfold ConstructorPart.ofRaw?
  split
  · simp [Pattern.ofRaw?, Hole.ofRaw?] at e
  · simp [e]

/-- The body of the `else` that is there is read back. -/
def ElseBranch.Back : Option ElseBranch → Prop
  | none => True
  | some (.mk _ body) => Stmt.partOfRaw? (Stmt.rawPart body) = some body

mutual

theorem Expr.back : ∀ x : Expr, Expr.ofRaw? x.raw = some x
  | .name loc name => by
    simp [Expr.raw, leaf, Expr.ofRaw?]
  | .super loc => by
    simp [Expr.raw, leaf, Expr.ofRaw?]
  | .self loc => by
    simp [Expr.raw, leaf, Expr.ofRaw?]
  | .literal loc value => by
    simp [Expr.raw, leaf, Expr.ofRaw?]
  | .getNode loc path => by
    simp [Expr.raw, leaf, Expr.ofRaw?]
  | .array loc es => by
    simp [Expr.raw, listed, Expr.ofRaw?, Expr.items_back es]
  | .dict loc es => by
    simp [Expr.raw, listed, Expr.ofRaw?, DictEntry.items_back es]
  | .paren loc e₁ => by
    simp [Expr.raw, slotted, Slots.all, Expr.ofRaw?, Expr.back e₁]
  | .lambda loc async name ps ret body => by
    simp [Expr.raw, slotted, Slots.all, Expr.ofRaw?, Param.part_back ps, TypeExpr.slot_back ret, Stmt.part_back body]
  | .postfix loc e₁ ls => by
    simp [Expr.raw, listed, Expr.ofRaw?, Expr.back e₁, Link.items_back ls]
  | .binary loc e₁ es => by
    simp [Expr.raw, Expr.ofRaw?, Expr.back e₁, Expr.operands_back es]
  | .unary loc op e₁ => by
    simp [Expr.raw, slotted, Slots.all, Expr.ofRaw?, Expr.back e₁]
  | .await loc e₁ => by
    simp [Expr.raw, slotted, Slots.all, Expr.ofRaw?, Expr.back e₁]
  | .cast loc e₁ t => by
    simp [Expr.raw, slotted, Slots.all, Expr.ofRaw?, Expr.back e₁, TypeExpr.back t]
  | .typeTest loc negated e₁ t => by
    simp [Expr.raw, slotted, Slots.all, Expr.ofRaw?, Expr.back e₁, TypeExpr.back t]
  | .ternary loc bs last => by
    simp [Expr.raw, listed, Expr.ofRaw?, Expr.branches_back bs last (Expr.back last)]
  | .type loc t => by
    simp [Expr.raw, slotted, Slots.all, Expr.ofRaw?, TypeExpr.back t]
  | .hole loc h => by
    cases h <;> simp [Expr.raw, Hole.raw, leaf, listed, Expr.ofRaw?, Hole.ofRaw?]

theorem DictEntry.back : ∀ x : DictEntry, DictEntry.ofRaw? x.raw = some x
  | .entry loc k v => by
    simp [DictEntry.raw, slotted, Slots.all, DictEntry.ofRaw?, Expr.back k, Expr.back v]
  | .named loc key v => by
    simp [DictEntry.raw, slotted, Slots.all, DictEntry.ofRaw?, Expr.back v]
  | .missing loc => by
    simp [DictEntry.raw, Hole.raw, leaf, DictEntry.ofRaw?, missing?]

theorem Link.back : ∀ x : Link, Link.ofRaw? x.raw = some x
  | .member loc name => by
    simp [Link.raw, leaf, Link.ofRaw?]
  | .call loc as => by
    simp [Link.raw, listed, Link.ofRaw?, Arg.items_back as]
  | .subscript loc i => by
    simp [Link.raw, slotted, Slots.all, Link.ofRaw?, Expr.back i]
  | .typeArgs loc ts => by
    simp [Link.raw, listed, Link.ofRaw?, TypeExpr.items_back ts]
  | .try_ loc => by
    simp [Link.raw, leaf, Link.ofRaw?]

theorem Param.back : ∀ x : Param, Param.ofRaw? x.raw = some x
  | .mk loc rest name t inferred elided d => by
    simp [Param.raw, slotted, Slots.all, Param.ofRaw?, TypeExpr.slot_back t, Expr.slot_back d]

theorem Annotation.back : ∀ x : Annotation, Annotation.ofRaw? x.raw = some x
  | .mk loc name parens as => by
    simp [Annotation.raw, listed, Annotation.ofRaw?, Expr.items_back as]

theorem Pattern.back : ∀ x : Pattern, Pattern.ofRaw? x.raw = some x
  | .wildcard loc => by
    simp [Pattern.raw, leaf, Pattern.ofRaw?]
  | .bind loc name => by
    simp [Pattern.raw, leaf, Pattern.ofRaw?]
  | .value loc v => by
    simp [Pattern.raw, slotted, Slots.all, Pattern.ofRaw?, Expr.back v]
  | .array loc ps rest => by
    simp [Pattern.raw, listed, Pattern.ofRaw?, Pattern.rest_back ps rest]
  | .dict loc es rest => by
    simp [Pattern.raw, listed, Pattern.ofRaw?, DictPatternEntry.rest_back es rest]
  | .constructor loc t ps => by
    simp [Pattern.raw, slotted, Slots.all, Pattern.ofRaw?, TypePath.back t, ConstructorPart.part_back ps]
  | .hole loc h => by
    cases h <;> simp [Pattern.raw, Hole.raw, leaf, listed, Pattern.ofRaw?, Hole.ofRaw?]

theorem DictPatternEntry.back : ∀ x : DictPatternEntry, DictPatternEntry.ofRaw? x.raw = some x
  | .entry loc k v => by
    simp [DictPatternEntry.raw, slotted, Slots.all, DictPatternEntry.ofRaw?, Expr.back k, Pattern.slot_back v]
  | .missing loc => by
    simp [DictPatternEntry.raw, Hole.raw, leaf, DictPatternEntry.ofRaw?, missing?]

theorem Stmt.back : ∀ x : Stmt, Stmt.ofRaw? x.raw = some x
  | .var loc name t inferred i => by
    simp [Stmt.raw, slotted, Slots.all, Stmt.ofRaw?, TypeExpr.slot_back t, Expr.slot_back i]
  | .const loc name t inferred i => by
    simp [Stmt.raw, slotted, Slots.all, Stmt.ofRaw?, TypeExpr.slot_back t, Expr.back i]
  | .expr loc e₁ => by
    simp [Stmt.raw, slotted, Slots.all, Stmt.ofRaw?, Expr.back e₁]
  | .assign loc op t v => by
    simp [Stmt.raw, slotted, Slots.all, Stmt.ofRaw?, Expr.back t, Expr.back v]
  | .if_ loc bs else_ => by
    simp [Stmt.raw, listed, Stmt.ofRaw?, IfBranch.items_back bs else_ (ElseBranch.back else_)]
  | .while_ loc c b => by
    simp [Stmt.raw, slotted, Slots.all, Stmt.ofRaw?, Expr.back c, Stmt.part_back b]
  | .for_ loc name t i b => by
    simp [Stmt.raw, slotted, Slots.all, Stmt.ofRaw?, TypeExpr.slot_back t, Expr.back i, Stmt.part_back b]
  | .match_ loc e₁ bs => by
    simp [Stmt.raw, slotted, Slots.all, Stmt.ofRaw?, Expr.back e₁, MatchBranch.part_back bs]
  | .return_ loc v => by
    simp [Stmt.raw, slotted, Slots.all, Stmt.ofRaw?, Expr.slot_back v]
  | .assert loc c none => by
    simp [Stmt.raw, Expr.raw?, listed, Stmt.ofRaw?, Expr.back c]
  | .assert loc c (some m) => by
    simp [Stmt.raw, Expr.raw?, listed, Stmt.ofRaw?, Expr.back c, Expr.back m]
  | .pass loc => by
    simp [Stmt.raw, leaf, Stmt.ofRaw?]
  | .break_ loc => by
    simp [Stmt.raw, leaf, Stmt.ofRaw?]
  | .continue_ loc => by
    simp [Stmt.raw, leaf, Stmt.ofRaw?]
  | .breakpoint loc => by
    simp [Stmt.raw, leaf, Stmt.ofRaw?]
  | .annotation (.mk loc name parens as) => by
    simp [Stmt.raw, Annotation.raw, listed, Stmt.ofRaw?, Expr.items_back as]
  | .skipped loc => by
    simp [Stmt.raw, skippedRaw, listed, Stmt.ofRaw?]
  | .hole loc h => by
    cases h <;> simp [Stmt.raw, Hole.raw, leaf, listed, Stmt.ofRaw?, Hole.ofRaw?]

theorem MatchBranch.back : ∀ x : MatchBranch, MatchBranch.ofRaw? x.raw = some x
  | .mk loc ps g b => by
    simp [MatchBranch.raw, slotted, Slots.all, MatchBranch.ofRaw?, Pattern.part_back ps, Expr.slot_back g, Stmt.part_back b]

theorem Arg.back : ∀ x : Arg, Arg.ofRaw? x.raw = some x
  | .value v => by simp only [Arg.raw]; exact Arg.of_value (Expr.back v)
  | .named loc name v => by simp [Arg.raw, slotted, Slots.all, Arg.ofRaw?, Expr.back v]

theorem ConstructorPart.back : ∀ x : ConstructorPart, ConstructorPart.ofRaw? x.raw = some x
  | .pattern p => by simp only [ConstructorPart.raw]; exact ConstructorPart.of_pattern (Pattern.back p)
  | .field loc name p => by simp [ConstructorPart.raw, slotted, Slots.all, ConstructorPart.ofRaw?, Pattern.back p]

theorem Expr.operands_back : ∀ xs : List (BinaryOp × Expr), Expr.ofOperands? (Expr.rawOperands xs) = some xs
  | [] => by simp [Expr.rawOperands, Expr.ofOperands?]
  | (op, x) :: xs => by simp [Expr.rawOperands, Expr.ofOperands?, Expr.back x, Expr.operands_back xs]

theorem Expr.branches_back : ∀ (bs : List (Expr × Expr)) (last : Expr), Expr.ofRaw? last.raw = some last →
    Expr.ofBranches? (Expr.rawBranches bs ++ [last.raw]) = some (bs, last)
  | [], last, h => by simp [Expr.rawBranches, Expr.ofBranches?, h]
  | (v, c) :: bs, last, h => by
    simp [Expr.rawBranches, Expr.ofBranches?, Expr.back v, Expr.back c, Expr.branches_back bs last h]

theorem ElseBranch.back : ∀ e : Option ElseBranch, ElseBranch.Back e
  | none => trivial
  | some (.mk _ b) => Stmt.part_back b

theorem IfBranch.items_back : ∀ (bs : List IfBranch) (else_ : Option ElseBranch), ElseBranch.Back else_ →
    IfBranch.ofItems? (IfBranch.raws bs ++ ElseBranch.rawOption else_) = some (bs, else_)
  | [], none, _ => by simp [IfBranch.raws, ElseBranch.rawOption, IfBranch.ofItems?]
  | [], some (.mk loc b), h => by
    simp [IfBranch.raws, ElseBranch.rawOption, IfBranch.ofItems?, slotted, Slots.all, show _ = some b from h]
  | .mk loc c b :: bs, else_, h => by
    simp [IfBranch.raws, IfBranch.raw, IfBranch.ofItems?, slotted, Slots.all, Expr.back c, Stmt.part_back b,
      IfBranch.items_back bs else_ h]

theorem Expr.items_back : ∀ xs : List Expr, Expr.ofItems? (Expr.raws xs) = some xs
  | [] => by simp [Expr.raws, Expr.ofItems?]
  | x :: xs => by simp [Expr.raws, Expr.ofItems?, Expr.back x, Expr.items_back xs]

theorem DictEntry.items_back : ∀ xs : List DictEntry, DictEntry.ofItems? (DictEntry.raws xs) = some xs
  | [] => by simp [DictEntry.raws, DictEntry.ofItems?]
  | x :: xs => by simp [DictEntry.raws, DictEntry.ofItems?, DictEntry.back x, DictEntry.items_back xs]

theorem Link.items_back : ∀ xs : List Link, Link.ofItems? (Link.raws xs) = some xs
  | [] => by simp [Link.raws, Link.ofItems?]
  | x :: xs => by simp [Link.raws, Link.ofItems?, Link.back x, Link.items_back xs]

theorem Arg.items_back : ∀ xs : List Arg, Arg.ofItems? (Arg.raws xs) = some xs
  | [] => by simp [Arg.raws, Arg.ofItems?]
  | x :: xs => by simp [Arg.raws, Arg.ofItems?, Arg.back x, Arg.items_back xs]

theorem Param.items_back : ∀ xs : List Param, Param.ofItems? (Param.raws xs) = some xs
  | [] => by simp [Param.raws, Param.ofItems?]
  | x :: xs => by simp [Param.raws, Param.ofItems?, Param.back x, Param.items_back xs]

theorem Pattern.items_back : ∀ xs : List Pattern, Pattern.ofItems? (Pattern.raws xs) = some xs
  | [] => by simp [Pattern.raws, Pattern.ofItems?]
  | x :: xs => by simp [Pattern.raws, Pattern.ofItems?, Pattern.back x, Pattern.items_back xs]

theorem Stmt.items_back : ∀ xs : List Stmt, Stmt.ofItems? (Stmt.raws xs) = some xs
  | [] => by simp [Stmt.raws, Stmt.ofItems?]
  | x :: xs => by simp [Stmt.raws, Stmt.ofItems?, Stmt.back x, Stmt.items_back xs]

theorem MatchBranch.items_back : ∀ xs : List MatchBranch, MatchBranch.ofItems? (MatchBranch.raws xs) = some xs
  | [] => by simp [MatchBranch.raws, MatchBranch.ofItems?]
  | x :: xs => by simp [MatchBranch.raws, MatchBranch.ofItems?, MatchBranch.back x, MatchBranch.items_back xs]

theorem Expr.slot_back : ∀ x : Option Expr, Expr.ofSlot? (Expr.raw? x) = some x
  | none => by simp [Expr.raw?, Expr.ofSlot?]
  | some x => by simp [Expr.raw?, Expr.ofSlot?, Expr.back x]

theorem Pattern.slot_back : ∀ x : Option Pattern, Pattern.ofSlot? (Pattern.raw? x) = some x
  | none => by simp [Pattern.raw?, Pattern.ofSlot?]
  | some x => by simp [Pattern.raw?, Pattern.ofSlot?, Pattern.back x]

theorem Param.part_back : ∀ x : Part (List Param), Param.partOfRaw? (Param.rawPart x) = some x
  | .present loc xs => by simp [Param.rawPart, listed, Param.partOfRaw?, Param.items_back xs]
  | .missing loc => by simp [Param.rawPart, Hole.raw, leaf, Param.partOfRaw?, missing?]

theorem Pattern.part_back : ∀ x : Part (List Pattern), Pattern.partOfRaw? (Pattern.rawPart x) = some x
  | .present loc xs => by simp [Pattern.rawPart, listed, Pattern.partOfRaw?, Pattern.items_back xs]
  | .missing loc => by simp [Pattern.rawPart, Hole.raw, leaf, Pattern.partOfRaw?, missing?]

theorem Stmt.part_back : ∀ x : Part (List Stmt), Stmt.partOfRaw? (Stmt.rawPart x) = some x
  | .present loc xs => by simp [Stmt.rawPart, listed, Stmt.partOfRaw?, Stmt.items_back xs]
  | .missing loc => by simp [Stmt.rawPart, Hole.raw, leaf, Stmt.partOfRaw?, missing?]

theorem MatchBranch.part_back : ∀ x : Part (List MatchBranch), MatchBranch.partOfRaw? (MatchBranch.rawPart x) = some x
  | .present loc xs => by simp [MatchBranch.rawPart, listed, MatchBranch.partOfRaw?, MatchBranch.items_back xs]
  | .missing loc => by simp [MatchBranch.rawPart, Hole.raw, leaf, MatchBranch.partOfRaw?, missing?]

theorem ConstructorPart.part_back : ∀ x : Part (List ConstructorPart × Option Loc), ConstructorPart.partOfRaw? (ConstructorPart.rawPart x) = some x
  | .present loc (xs, rest) => by simp [ConstructorPart.rawPart, listed, ConstructorPart.partOfRaw?, ConstructorPart.rest_back xs rest]
  | .missing loc => by simp [ConstructorPart.rawPart, Hole.raw, leaf, ConstructorPart.partOfRaw?, missing?]

theorem Pattern.rest_back : ∀ (xs : List Pattern) (rest : Option Loc),
    Pattern.ofRest? (Pattern.raws xs ++ restRaw rest) = some (xs, rest)
  | [], none => by simp [Pattern.raws, restRaw, Pattern.ofRest?]
  | [], some loc => by simp [Pattern.raws, restRaw, Pattern.ofRest?, leaf, rest?]
  | x :: xs, rest => by
    have h := Pattern.back x
    simp [Pattern.raws, Pattern.ofRest?, Pattern.no_rest h, h, Pattern.rest_back xs rest]

theorem DictPatternEntry.rest_back : ∀ (xs : List DictPatternEntry) (rest : Option Loc),
    DictPatternEntry.ofRest? (DictPatternEntry.raws xs ++ restRaw rest) = some (xs, rest)
  | [], none => by simp [DictPatternEntry.raws, restRaw, DictPatternEntry.ofRest?]
  | [], some loc => by simp [DictPatternEntry.raws, restRaw, DictPatternEntry.ofRest?, leaf, rest?]
  | x :: xs, rest => by
    have h := DictPatternEntry.back x
    simp [DictPatternEntry.raws, DictPatternEntry.ofRest?, DictPatternEntry.no_rest h, h, DictPatternEntry.rest_back xs rest]

theorem ConstructorPart.rest_back : ∀ (xs : List ConstructorPart) (rest : Option Loc),
    ConstructorPart.ofRest? (ConstructorPart.raws xs ++ restRaw rest) = some (xs, rest)
  | [], none => by simp [ConstructorPart.raws, restRaw, ConstructorPart.ofRest?]
  | [], some loc => by simp [ConstructorPart.raws, restRaw, ConstructorPart.ofRest?, leaf, rest?]
  | x :: xs, rest => by
    have h := ConstructorPart.back x
    simp [ConstructorPart.raws, ConstructorPart.ofRest?, ConstructorPart.no_rest h, h, ConstructorPart.rest_back xs rest]

end

theorem Expr.only_of (r : Raw) {x : Expr} (e : Expr.ofRaw? r = some x)
    (expr : ∀ (s : Raw) {y : Expr}, sizeOf s < sizeOf r → Expr.ofRaw? s = some y → y.raw = s)
    (exprs : ∀ (s : List Raw) {y : List Expr}, sizeOf s < sizeOf r → Expr.ofItems? s = some y → Expr.raws y = s)
    (entries : ∀ (s : List Raw) {y : List DictEntry}, sizeOf s < sizeOf r → DictEntry.ofItems? s = some y → DictEntry.raws y = s)
    (params : ∀ (s : Raw) {y : Part (List Param)}, sizeOf s < sizeOf r → Param.partOfRaw? s = some y → Param.rawPart y = s)
    (body : ∀ (s : Raw) {y : Part (List Stmt)}, sizeOf s < sizeOf r → Stmt.partOfRaw? s = some y → Stmt.rawPart y = s)
    (links : ∀ (s : List Raw) {y : List Link}, sizeOf s < sizeOf r → Link.ofItems? s = some y → Link.raws y = s)
    (operands : ∀ (s : List (BinaryOp × Raw)) {y : List (BinaryOp × Expr)}, sizeOf s < sizeOf r → Expr.ofOperands? s = some y → Expr.rawOperands y = s)
    (branches : ∀ (s : List Raw) {y : List (Expr × Expr) × Expr}, sizeOf s < sizeOf r → Expr.ofBranches? s = some y → Expr.rawBranches y.1 ++ [y.2.raw] = s) : x.raw = r := by
  unfold Expr.ofRaw? at e
  split at e <;> simp only [bind_some, pure_some, exactly_ok] at e
  · obtain ⟨_, ha, rfl⟩ := e
    simp [Expr.raw, leaf, ha, attributes]
  · obtain ⟨_, ha, rfl⟩ := e
    simp [Expr.raw, leaf, ha, attributes]
  · obtain ⟨_, ha, rfl⟩ := e
    simp [Expr.raw, leaf, ha, attributes]
  · obtain ⟨_, ha, rfl⟩ := e
    simp [Expr.raw, leaf, ha, attributes]
  · obtain ⟨_, ha, rfl⟩ := e
    simp [Expr.raw, leaf, ha, attributes]
  · obtain ⟨_, ha, _, h0, rfl⟩ := e
    simp [Expr.raw, listed, exprs _ (by smaller) h0, ha, attributes]
  · obtain ⟨_, ha, _, h0, rfl⟩ := e
    simp [Expr.raw, listed, entries _ (by smaller) h0, ha, attributes]
  · obtain ⟨_, ha, _, h0, rfl⟩ := e
    simp [Expr.raw, slotted, Slots.all, expr _ (by smaller) h0, ha, attributes]
  · obtain ⟨_, ha, _, h0, _, h1, _, h2, rfl⟩ := e
    simp [Expr.raw, slotted, Slots.all, params _ (by smaller) h0, TypeExpr.slot_only _ h1, body _ (by smaller) h2, ← ha]
  · obtain ⟨_, ha, _, h0, _, h1, rfl⟩ := e
    simp [Expr.raw, listed, expr _ (by smaller) h0, links _ (by smaller) h1, ha, attributes]
  · obtain ⟨_, h0, _, h1, rfl⟩ := e
    simp [Expr.raw, expr _ (by smaller) h0, operands _ (by smaller) h1]
  · obtain ⟨_, ha, _, h0, rfl⟩ := e
    simp [Expr.raw, slotted, Slots.all, expr _ (by smaller) h0, ha, attributes]
  · obtain ⟨_, ha, _, h0, rfl⟩ := e
    simp [Expr.raw, slotted, Slots.all, expr _ (by smaller) h0, ha, attributes]
  · obtain ⟨_, ha, _, h0, _, h1, rfl⟩ := e
    simp [Expr.raw, slotted, Slots.all, expr _ (by smaller) h0, TypeExpr.only _ h1, ha, attributes]
  · obtain ⟨_, ha, _, h0, _, h1, rfl⟩ := e
    simp [Expr.raw, slotted, Slots.all, expr _ (by smaller) h0, TypeExpr.only _ h1, ← ha]
  · obtain ⟨_, ha, _, h0, rfl⟩ := e
    simp [Expr.raw, listed, branches _ (by smaller) h0, ha, attributes]
  · obtain ⟨_, ha, _, h0, rfl⟩ := e
    simp [Expr.raw, slotted, Slots.all, TypeExpr.only _ h0, ha, attributes]
  · obtain ⟨_, h, rfl⟩ := e
    exact hole_only h

theorem Stmt.only_of (r : Raw) {x : Stmt} (e : Stmt.ofRaw? r = some x)
    (expr : ∀ (s : Raw) {y : Expr}, sizeOf s < sizeOf r → Expr.ofRaw? s = some y → y.raw = s)
    (exprs : ∀ (s : List Raw) {y : List Expr}, sizeOf s < sizeOf r → Expr.ofItems? s = some y → Expr.raws y = s)
    (body : ∀ (s : Raw) {y : Part (List Stmt)}, sizeOf s < sizeOf r → Stmt.partOfRaw? s = some y → Stmt.rawPart y = s)
    (slot : ∀ (s : Option Raw) {y : Option Expr}, sizeOf s < sizeOf r → Expr.ofSlot? s = some y → Expr.raw? y = s)
    (ifs : ∀ (s : List Raw) {y : List IfBranch × Option ElseBranch}, sizeOf s < sizeOf r → IfBranch.ofItems? s = some y → IfBranch.raws y.1 ++ ElseBranch.rawOption y.2 = s)
    (matches_ : ∀ (s : Raw) {y : Part (List MatchBranch)}, sizeOf s < sizeOf r → MatchBranch.partOfRaw? s = some y → MatchBranch.rawPart y = s) : x.raw = r := by
  unfold Stmt.ofRaw? at e
  split at e <;> simp only [bind_some, pure_some, exactly_ok] at e
  · obtain ⟨_, ha, _, h0, _, h1, rfl⟩ := e
    simp [Stmt.raw, slotted, Slots.all, TypeExpr.slot_only _ h0, slot _ (by smaller) h1, ← ha]
  · obtain ⟨_, ha, _, h0, _, h1, rfl⟩ := e
    simp [Stmt.raw, slotted, Slots.all, TypeExpr.slot_only _ h0, expr _ (by smaller) h1, ← ha]
  · obtain ⟨_, ha, _, h0, rfl⟩ := e
    simp [Stmt.raw, slotted, Slots.all, expr _ (by smaller) h0, ha, attributes]
  · obtain ⟨_, ha, _, h0, _, h1, rfl⟩ := e
    simp [Stmt.raw, slotted, Slots.all, expr _ (by smaller) h0, expr _ (by smaller) h1, ha, attributes]
  · obtain ⟨_, ha, _, h0, rfl⟩ := e
    simp [Stmt.raw, listed, ifs _ (by smaller) h0, ha, attributes]
  · obtain ⟨_, ha, _, h0, _, h1, rfl⟩ := e
    simp [Stmt.raw, slotted, Slots.all, expr _ (by smaller) h0, body _ (by smaller) h1, ha, attributes]
  · obtain ⟨_, ha, _, h0, _, h1, _, h2, rfl⟩ := e
    simp [Stmt.raw, slotted, Slots.all, TypeExpr.slot_only _ h0, expr _ (by smaller) h1, body _ (by smaller) h2, ha, attributes]
  · obtain ⟨_, ha, _, h0, _, h1, rfl⟩ := e
    simp [Stmt.raw, slotted, Slots.all, expr _ (by smaller) h0, matches_ _ (by smaller) h1, ha, attributes]
  · obtain ⟨_, ha, _, h0, rfl⟩ := e
    simp [Stmt.raw, slotted, Slots.all, slot _ (by smaller) h0, ha, attributes]
  · obtain ⟨_, ha, _, h0, rfl⟩ := e
    simp [Stmt.raw, Expr.raw?, listed, expr _ (by smaller) h0, ha, attributes]
  · obtain ⟨_, ha, _, h0, _, h1, rfl⟩ := e
    simp [Stmt.raw, Expr.raw?, listed, expr _ (by smaller) h0, expr _ (by smaller) h1, ha, attributes]
  · obtain ⟨_, ha, rfl⟩ := e
    simp [Stmt.raw, leaf, ha, attributes]
  · obtain ⟨_, ha, rfl⟩ := e
    simp [Stmt.raw, leaf, ha, attributes]
  · obtain ⟨_, ha, rfl⟩ := e
    simp [Stmt.raw, leaf, ha, attributes]
  · obtain ⟨_, ha, rfl⟩ := e
    simp [Stmt.raw, leaf, ha, attributes]
  · obtain ⟨_, ha, _, h0, rfl⟩ := e
    simp [Stmt.raw, Annotation.raw, listed, exprs _ (by smaller) h0, ← ha]
  · obtain ⟨_, ha, rfl⟩ := e
    simp [Stmt.raw, skippedRaw, listed, ha, attributes]
  · obtain ⟨_, h, rfl⟩ := e
    exact hole_only h

mutual

theorem Expr.only : ∀ (r : Raw) {x : Expr}, Expr.ofRaw? r = some x → x.raw = r
  | r, _, e => Expr.only_of r e (fun s _ _ => Expr.only s) (fun s _ _ => Expr.items_only s) (fun s _ _ => DictEntry.items_only s) (fun s _ _ => Param.part_only s) (fun s _ _ => Stmt.part_only s) (fun s _ _ => Link.items_only s) (fun s _ _ => Expr.operands_only s) (fun s _ _ => Expr.branches_only s)
termination_by r => (sizeOf r, 0)

theorem DictEntry.only : ∀ (r : Raw) {x : DictEntry}, DictEntry.ofRaw? r = some x → x.raw = r
  | r, x, e => by
    unfold DictEntry.ofRaw? at e
    split at e <;> simp only [bind_some, pure_some, exactly_ok] at e
    · obtain ⟨_, ha, _, h0, _, h1, rfl⟩ := e
      simp [DictEntry.raw, slotted, Slots.all, Expr.only _ h0, Expr.only _ h1, ha, attributes]
    · obtain ⟨_, ha, _, h0, rfl⟩ := e
      simp [DictEntry.raw, slotted, Slots.all, Expr.only _ h0, ha, attributes]
    · obtain ⟨_, h, rfl⟩ := e
      exact missing_only h
termination_by r => (sizeOf r, 0)

theorem Link.only : ∀ (r : Raw) {x : Link}, Link.ofRaw? r = some x → x.raw = r
  | r, x, e => by
    unfold Link.ofRaw? at e
    split at e <;> simp only [bind_some, pure_some, exactly_ok, reduceCtorEq] at e
    · obtain ⟨_, ha, rfl⟩ := e
      simp [Link.raw, leaf, ha, attributes]
    · obtain ⟨_, ha, _, h0, rfl⟩ := e
      simp [Link.raw, listed, Arg.items_only _ h0, ha, attributes]
    · obtain ⟨_, ha, _, h0, rfl⟩ := e
      simp [Link.raw, slotted, Slots.all, Expr.only _ h0, ha, attributes]
    · obtain ⟨_, ha, _, h0, rfl⟩ := e
      simp [Link.raw, listed, TypeExpr.items_only _ h0, ha, attributes]
    · obtain ⟨_, ha, rfl⟩ := e
      simp [Link.raw, leaf, ha, attributes]
termination_by r => (sizeOf r, 0)

theorem Param.only : ∀ (r : Raw) {x : Param}, Param.ofRaw? r = some x → x.raw = r
  | r, x, e => by
    unfold Param.ofRaw? at e
    split at e
    · simp only [bind_some, pure_some, exactly_ok] at e
      obtain ⟨_, ha, _, h0, _, h1, rfl⟩ := e
      simp [Param.raw, slotted, Slots.all, TypeExpr.slot_only _ h0, Expr.slot_only _ h1, ← ha]
    · cases e
termination_by r => (sizeOf r, 0)

theorem Annotation.only : ∀ (r : Raw) {x : Annotation}, Annotation.ofRaw? r = some x → x.raw = r
  | r, x, e => by
    unfold Annotation.ofRaw? at e
    split at e
    · simp only [bind_some, pure_some, exactly_ok] at e
      obtain ⟨_, ha, _, h0, rfl⟩ := e
      simp [Annotation.raw, listed, Expr.items_only _ h0, ← ha]
    · cases e

theorem Pattern.only : ∀ (r : Raw) {x : Pattern}, Pattern.ofRaw? r = some x → x.raw = r
  | r, x, e => by
    unfold Pattern.ofRaw? at e
    split at e <;> simp only [bind_some, pure_some, exactly_ok] at e
    · obtain ⟨_, ha, rfl⟩ := e
      simp [Pattern.raw, leaf, ha, attributes]
    · obtain ⟨_, ha, rfl⟩ := e
      simp [Pattern.raw, leaf, ha, attributes]
    · obtain ⟨_, ha, _, h0, rfl⟩ := e
      simp [Pattern.raw, slotted, Slots.all, Expr.only _ h0, ha, attributes]
    · obtain ⟨_, ha, _, h0, rfl⟩ := e
      simp [Pattern.raw, listed, Pattern.rest_only _ h0, ha, attributes]
    · obtain ⟨_, ha, _, h0, rfl⟩ := e
      simp [Pattern.raw, listed, DictPatternEntry.rest_only _ h0, ha, attributes]
    · obtain ⟨_, ha, _, h0, _, h1, rfl⟩ := e
      simp [Pattern.raw, slotted, Slots.all, TypePath.only _ h0, ConstructorPart.part_only _ h1, ha, attributes]
    · obtain ⟨_, h, rfl⟩ := e
      exact hole_only h
termination_by r => (sizeOf r, 0)

theorem DictPatternEntry.only : ∀ (r : Raw) {x : DictPatternEntry}, DictPatternEntry.ofRaw? r = some x → x.raw = r
  | r, x, e => by
    unfold DictPatternEntry.ofRaw? at e
    split at e <;> simp only [bind_some, pure_some, exactly_ok] at e
    · obtain ⟨_, ha, _, h0, _, h1, rfl⟩ := e
      simp [DictPatternEntry.raw, slotted, Slots.all, Expr.only _ h0, Pattern.slot_only _ h1, ha, attributes]
    · obtain ⟨_, h, rfl⟩ := e
      exact missing_only h
termination_by r => (sizeOf r, 0)

theorem Stmt.only : ∀ (r : Raw) {x : Stmt}, Stmt.ofRaw? r = some x → x.raw = r
  | r, _, e => Stmt.only_of r e (fun s _ _ => Expr.only s) (fun s _ _ => Expr.items_only s) (fun s _ _ => Stmt.part_only s) (fun s _ _ => Expr.slot_only s) (fun s _ _ => IfBranch.items_only s) (fun s _ _ => MatchBranch.part_only s)
termination_by r => (sizeOf r, 0)

theorem MatchBranch.only : ∀ (r : Raw) {x : MatchBranch}, MatchBranch.ofRaw? r = some x → x.raw = r
  | r, x, e => by
    unfold MatchBranch.ofRaw? at e
    split at e
    · simp only [bind_some, pure_some, exactly_ok] at e
      obtain ⟨_, ha, _, h0, _, h1, _, h2, rfl⟩ := e
      simp [MatchBranch.raw, slotted, Slots.all, Pattern.part_only _ h0, Expr.slot_only _ h1, Stmt.part_only _ h2, ha, attributes]
    · cases e
termination_by r => (sizeOf r, 0)

theorem Arg.only : ∀ (r : Raw) {x : Arg}, Arg.ofRaw? r = some x → x.raw = r
  | r, x, e => by
    unfold Arg.ofRaw? at e
    split at e <;> simp only [bind_some, pure_some, exactly_ok] at e
    · obtain ⟨_, ha, _, h, rfl⟩ := e
      simp [Arg.raw, slotted, Slots.all, Expr.only _ h, ha, attributes]
    · obtain ⟨_, h, rfl⟩ := e
      exact Expr.only _ h
termination_by r => (sizeOf r, 1)

theorem ConstructorPart.only : ∀ (r : Raw) {x : ConstructorPart}, ConstructorPart.ofRaw? r = some x → x.raw = r
  | r, x, e => by
    unfold ConstructorPart.ofRaw? at e
    split at e <;> simp only [bind_some, pure_some, exactly_ok] at e
    · obtain ⟨_, ha, _, h, rfl⟩ := e
      simp [ConstructorPart.raw, slotted, Slots.all, Pattern.only _ h, ha, attributes]
    · obtain ⟨_, h, rfl⟩ := e
      exact Pattern.only _ h
termination_by r => (sizeOf r, 1)

theorem Expr.operands_only : ∀ (rs : List (BinaryOp × Raw)) {xs : List (BinaryOp × Expr)},
    Expr.ofOperands? rs = some xs → Expr.rawOperands xs = rs
  | [], xs, e => by simp only [Expr.ofOperands?, Option.some.injEq] at e; subst e; rfl
  | (op, r) :: rs, xs, e => by
    simp only [Expr.ofOperands?, bind_some, pure_some] at e
    obtain ⟨_, h, _, hs, rfl⟩ := e
    simp [Expr.rawOperands, Expr.only _ h, Expr.operands_only _ hs]
termination_by rs => (sizeOf rs, 0)

theorem Expr.branches_only : ∀ (rs : List Raw) {x : List (Expr × Expr) × Expr},
    Expr.ofBranches? rs = some x → Expr.rawBranches x.1 ++ [x.2.raw] = rs
  | rs, x, e => by
    unfold Expr.ofBranches? at e
    split at e <;> simp only [bind_some, pure_some, reduceCtorEq] at e
    · obtain ⟨_, h, rfl⟩ := e
      simp [Expr.rawBranches, Expr.only _ h]
    · obtain ⟨_, hv, _, hc, ⟨_, _⟩, hs, rfl⟩ := e
      simp [Expr.rawBranches, Expr.only _ hv, Expr.only _ hc, ← Expr.branches_only _ hs]
termination_by rs => (sizeOf rs, 0)

theorem IfBranch.items_only : ∀ (rs : List Raw) {x : List IfBranch × Option ElseBranch},
    IfBranch.ofItems? rs = some x → IfBranch.raws x.1 ++ ElseBranch.rawOption x.2 = rs
  | rs, x, e => by
    unfold IfBranch.ofItems? at e
    split at e
    · cases e; rfl
    · simp only [bind_some, pure_some, exactly_ok] at e
      obtain ⟨_, ha, _, h, rfl⟩ := e
      simp [IfBranch.raws, ElseBranch.rawOption, slotted, Slots.all, Stmt.part_only _ h, ha, attributes]
    · simp only [bind_some, pure_some, exactly_ok] at e
      obtain ⟨_, ha, _, hc, _, hb, ⟨_, _⟩, hs, rfl⟩ := e
      simp [IfBranch.raws, IfBranch.raw, slotted, Slots.all, Expr.only _ hc, Stmt.part_only _ hb, ha, attributes,
        ← IfBranch.items_only _ hs]
    · cases e
termination_by rs => (sizeOf rs, 0)

theorem Expr.items_only : ∀ (rs : List Raw) {xs : List Expr}, Expr.ofItems? rs = some xs → Expr.raws xs = rs
  | [], xs, e => by simp only [Expr.ofItems?, Option.some.injEq] at e; subst e; rfl
  | r :: rs, xs, e => by
    simp only [Expr.ofItems?, bind_some, pure_some] at e
    obtain ⟨_, h, _, hs, rfl⟩ := e
    simp [Expr.raws, Expr.only _ h, Expr.items_only _ hs]
termination_by rs => (sizeOf rs, 0)

theorem DictEntry.items_only : ∀ (rs : List Raw) {xs : List DictEntry}, DictEntry.ofItems? rs = some xs → DictEntry.raws xs = rs
  | [], xs, e => by simp only [DictEntry.ofItems?, Option.some.injEq] at e; subst e; rfl
  | r :: rs, xs, e => by
    simp only [DictEntry.ofItems?, bind_some, pure_some] at e
    obtain ⟨_, h, _, hs, rfl⟩ := e
    simp [DictEntry.raws, DictEntry.only _ h, DictEntry.items_only _ hs]
termination_by rs => (sizeOf rs, 0)

theorem Link.items_only : ∀ (rs : List Raw) {xs : List Link}, Link.ofItems? rs = some xs → Link.raws xs = rs
  | [], xs, e => by simp only [Link.ofItems?, Option.some.injEq] at e; subst e; rfl
  | r :: rs, xs, e => by
    simp only [Link.ofItems?, bind_some, pure_some] at e
    obtain ⟨_, h, _, hs, rfl⟩ := e
    simp [Link.raws, Link.only _ h, Link.items_only _ hs]
termination_by rs => (sizeOf rs, 0)

theorem Arg.items_only : ∀ (rs : List Raw) {xs : List Arg}, Arg.ofItems? rs = some xs → Arg.raws xs = rs
  | [], xs, e => by simp only [Arg.ofItems?, Option.some.injEq] at e; subst e; rfl
  | r :: rs, xs, e => by
    simp only [Arg.ofItems?, bind_some, pure_some] at e
    obtain ⟨_, h, _, hs, rfl⟩ := e
    simp [Arg.raws, Arg.only _ h, Arg.items_only _ hs]
termination_by rs => (sizeOf rs, 0)

theorem Param.items_only : ∀ (rs : List Raw) {xs : List Param}, Param.ofItems? rs = some xs → Param.raws xs = rs
  | [], xs, e => by simp only [Param.ofItems?, Option.some.injEq] at e; subst e; rfl
  | r :: rs, xs, e => by
    simp only [Param.ofItems?, bind_some, pure_some] at e
    obtain ⟨_, h, _, hs, rfl⟩ := e
    simp [Param.raws, Param.only _ h, Param.items_only _ hs]
termination_by rs => (sizeOf rs, 0)

theorem Pattern.items_only : ∀ (rs : List Raw) {xs : List Pattern}, Pattern.ofItems? rs = some xs → Pattern.raws xs = rs
  | [], xs, e => by simp only [Pattern.ofItems?, Option.some.injEq] at e; subst e; rfl
  | r :: rs, xs, e => by
    simp only [Pattern.ofItems?, bind_some, pure_some] at e
    obtain ⟨_, h, _, hs, rfl⟩ := e
    simp [Pattern.raws, Pattern.only _ h, Pattern.items_only _ hs]
termination_by rs => (sizeOf rs, 0)

theorem Stmt.items_only : ∀ (rs : List Raw) {xs : List Stmt}, Stmt.ofItems? rs = some xs → Stmt.raws xs = rs
  | [], xs, e => by simp only [Stmt.ofItems?, Option.some.injEq] at e; subst e; rfl
  | r :: rs, xs, e => by
    simp only [Stmt.ofItems?, bind_some, pure_some] at e
    obtain ⟨_, h, _, hs, rfl⟩ := e
    simp [Stmt.raws, Stmt.only _ h, Stmt.items_only _ hs]
termination_by rs => (sizeOf rs, 0)

theorem MatchBranch.items_only : ∀ (rs : List Raw) {xs : List MatchBranch}, MatchBranch.ofItems? rs = some xs → MatchBranch.raws xs = rs
  | [], xs, e => by simp only [MatchBranch.ofItems?, Option.some.injEq] at e; subst e; rfl
  | r :: rs, xs, e => by
    simp only [MatchBranch.ofItems?, bind_some, pure_some] at e
    obtain ⟨_, h, _, hs, rfl⟩ := e
    simp [MatchBranch.raws, MatchBranch.only _ h, MatchBranch.items_only _ hs]
termination_by rs => (sizeOf rs, 0)

theorem Expr.slot_only : ∀ (r : Option Raw) {x : Option Expr}, Expr.ofSlot? r = some x → Expr.raw? x = r
  | none, x, e => by simp only [Expr.ofSlot?, Option.some.injEq] at e; subst e; rfl
  | some r, x, e => by
    simp only [Expr.ofSlot?, bind_some, pure_some] at e
    obtain ⟨_, h, rfl⟩ := e
    simp [Expr.raw?, Expr.only _ h]
termination_by r => (sizeOf r, 0)

theorem Pattern.slot_only : ∀ (r : Option Raw) {x : Option Pattern}, Pattern.ofSlot? r = some x → Pattern.raw? x = r
  | none, x, e => by simp only [Pattern.ofSlot?, Option.some.injEq] at e; subst e; rfl
  | some r, x, e => by
    simp only [Pattern.ofSlot?, bind_some, pure_some] at e
    obtain ⟨_, h, rfl⟩ := e
    simp [Pattern.raw?, Pattern.only _ h]
termination_by r => (sizeOf r, 0)

theorem Param.part_only : ∀ (r : Raw) {x : Part (List Param)}, Param.partOfRaw? r = some x → Param.rawPart x = r
  | r, x, e => by
    unfold Param.partOfRaw? at e
    split at e <;> simp only [bind_some, pure_some, exactly_ok] at e
    · obtain ⟨_, ha, _, h, rfl⟩ := e
      simp [Param.rawPart, listed, Param.items_only _ h, ha, attributes]
    · obtain ⟨_, h, rfl⟩ := e
      exact missing_only h
termination_by r => (sizeOf r, 0)

theorem Pattern.part_only : ∀ (r : Raw) {x : Part (List Pattern)}, Pattern.partOfRaw? r = some x → Pattern.rawPart x = r
  | r, x, e => by
    unfold Pattern.partOfRaw? at e
    split at e <;> simp only [bind_some, pure_some, exactly_ok] at e
    · obtain ⟨_, ha, _, h, rfl⟩ := e
      simp [Pattern.rawPart, listed, Pattern.items_only _ h, ha, attributes]
    · obtain ⟨_, h, rfl⟩ := e
      exact missing_only h
termination_by r => (sizeOf r, 0)

theorem Stmt.part_only : ∀ (r : Raw) {x : Part (List Stmt)}, Stmt.partOfRaw? r = some x → Stmt.rawPart x = r
  | r, x, e => by
    unfold Stmt.partOfRaw? at e
    split at e <;> simp only [bind_some, pure_some, exactly_ok] at e
    · obtain ⟨_, ha, _, h, rfl⟩ := e
      simp [Stmt.rawPart, listed, Stmt.items_only _ h, ha, attributes]
    · obtain ⟨_, h, rfl⟩ := e
      exact missing_only h
termination_by r => (sizeOf r, 0)

theorem MatchBranch.part_only : ∀ (r : Raw) {x : Part (List MatchBranch)}, MatchBranch.partOfRaw? r = some x → MatchBranch.rawPart x = r
  | r, x, e => by
    unfold MatchBranch.partOfRaw? at e
    split at e <;> simp only [bind_some, pure_some, exactly_ok] at e
    · obtain ⟨_, ha, _, h, rfl⟩ := e
      simp [MatchBranch.rawPart, listed, MatchBranch.items_only _ h, ha, attributes]
    · obtain ⟨_, h, rfl⟩ := e
      exact missing_only h
termination_by r => (sizeOf r, 0)

theorem ConstructorPart.part_only : ∀ (r : Raw) {x : Part (List ConstructorPart × Option Loc)}, ConstructorPart.partOfRaw? r = some x → ConstructorPart.rawPart x = r
  | r, x, e => by
    unfold ConstructorPart.partOfRaw? at e
    split at e <;> simp only [bind_some, pure_some, exactly_ok] at e
    · obtain ⟨_, ha, _, h, rfl⟩ := e
      simp [ConstructorPart.rawPart, listed, ConstructorPart.rest_only _ h, ha, attributes]
    · obtain ⟨_, h, rfl⟩ := e
      exact missing_only h
termination_by r => (sizeOf r, 0)

theorem Pattern.rest_only : ∀ (rs : List Raw) {x : List Pattern × Option Loc}, Pattern.ofRest? rs = some x →
    Pattern.raws x.1 ++ restRaw x.2 = rs
  | [], x, e => by simp only [Pattern.ofRest?, Option.some.injEq] at e; subst e; rfl
  | r :: rs, x, e => by
    unfold Pattern.ofRest? at e
    split at e
    · rename_i h
      cases e
      exact rest_only h
    · simp only [bind_some, pure_some] at e
      obtain ⟨_, h, ⟨_, _⟩, hs, rfl⟩ := e
      simp [Pattern.raws, Pattern.only _ h, ← Pattern.rest_only _ hs]
termination_by rs => (sizeOf rs, 0)

theorem DictPatternEntry.rest_only : ∀ (rs : List Raw) {x : List DictPatternEntry × Option Loc}, DictPatternEntry.ofRest? rs = some x →
    DictPatternEntry.raws x.1 ++ restRaw x.2 = rs
  | [], x, e => by simp only [DictPatternEntry.ofRest?, Option.some.injEq] at e; subst e; rfl
  | r :: rs, x, e => by
    unfold DictPatternEntry.ofRest? at e
    split at e
    · rename_i h
      cases e
      exact rest_only h
    · simp only [bind_some, pure_some] at e
      obtain ⟨_, h, ⟨_, _⟩, hs, rfl⟩ := e
      simp [DictPatternEntry.raws, DictPatternEntry.only _ h, ← DictPatternEntry.rest_only _ hs]
termination_by rs => (sizeOf rs, 0)

theorem ConstructorPart.rest_only : ∀ (rs : List Raw) {x : List ConstructorPart × Option Loc}, ConstructorPart.ofRest? rs = some x →
    ConstructorPart.raws x.1 ++ restRaw x.2 = rs
  | [], x, e => by simp only [ConstructorPart.ofRest?, Option.some.injEq] at e; subst e; rfl
  | r :: rs, x, e => by
    unfold ConstructorPart.ofRest? at e
    split at e
    · rename_i h
      cases e
      exact rest_only h
    · simp only [bind_some, pure_some] at e
      obtain ⟨_, h, ⟨_, _⟩, hs, rfl⟩ := e
      have := ConstructorPart.rest_only _ hs
      dsimp only at this
      simp only [ConstructorPart.raws, ConstructorPart.only _ h, List.cons_append, this]
termination_by rs => (sizeOf rs, 0)

end

end Syntax
