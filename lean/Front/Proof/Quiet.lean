import Front.Input
import Front.Quiet

/-
The calls that work out headers are quiet, and an answer that has not failed
stays as it is when an error elsewhere is repaired. So a repair of what an item
rests on is again a repair (`DeclView.Mends`) for whatever rests on the item.
-/

namespace Front
open Types
variable {v w : DeclView}

/-! ## What the facts alone decide -/

section Facts
variable (f : v.fact = w.fact)
include f

theorem decl_same (d : DeclId) : v.decl? d = w.decl? d := by simp [DeclView.decl?, f]

theorem arity_same (d : DeclId) : v.arity d = w.arity d := by simp [DeclView.arity, decl_same f]

theorem around_same (d : DeclId) : v.around d = w.around d := by
  induction n : d.path.toNat using Nat.strongRecOn generalizing d with
  | _ n ih =>
    conv => lhs; rw [DeclView.around]
    conv => rhs; rw [DeclView.around]
    rw [← decl_same f]
    rcases v.decl? d with _ | ⟨_, _ | p, _⟩ <;> try rfl
    simp only
    split
    · rename_i lt
      rw [ih p.path.toNat (n ▸ UInt32.lt_iff_toNat_lt.mp lt) p rfl]
    · rfl

theorem scopeArgs_same (d : DeclId) : v.scopeArgs d = w.scopeArgs d := by
  simp [DeclView.scopeArgs, around_same f, arity_same f]

theorem substAt_same (d : DeclId) (args : List Ty) : v.substAt d args = w.substAt d args := by
  simp [DeclView.substAt, around_same f, arity_same f]

theorem classNamed_same (c : ClassRef) : v.classNamed c = w.classNamed c := by
  simp [DeclView.classNamed, decl_same f]

theorem name_same (s : String) : v.name s = w.name s := by simp [DeclView.name, f]

theorem hostMeaning_same (find : Find) (h : HostRef) (n : NameId) :
    v.hostMeaning find h n = w.hostMeaning find h n := by
  simp only [DeclView.hostMeaning, f]

theorem globalMeaning_same (find : Find) (n : NameId) : v.globalMeaning find n = w.globalMeaning find n := by
  simp only [DeclView.globalMeaning, f, classNamed_same f]

theorem walkBound_same : v.walkBound = w.walkBound := by simp [DeclView.walkBound, f]

omit f in
theorem scene_same : v.hier.scene = w.hier.scene := rfl

theorem put_same (at_ : UInt32) (x : Named) (args : List Ty) : v.put at_ x args = w.put at_ x args := by
  unfold DeclView.put
  simp only [arity_same f, decl_same f]
  rfl

theorem whole_same (void : Bool) (at_ : UInt32) (x : Named) : v.whole void at_ x = w.whole void at_ x := by
  simp [DeclView.whole, put_same f]

theorem takesArgs_same (x : Named) : v.takesArgs x = w.takesArgs x := by
  cases x <;> simp [DeclView.takesArgs, arity_same f]

end Facts

/-! ## Lookups -/

/-- A lookup that met an answer that failed, or gives the same in `w`. -/
def Known (a b : Option Meaning) : Prop := (∃ r, a = some (.failed r)) ∨ a = b

theorem Known.orElse {a b : Option Meaning} {c d : Option Meaning} (h : Known a b) (k : Known c d) :
    Known (a <|> c) (b <|> d) := by
  rcases h with ⟨r, rfl⟩ | rfl
  · exact .inl ⟨r, rfl⟩
  · cases a with
    | none => simpa using k
    | some x => exact .inr rfl

theorem orElse_none {α : Type} {a b : Option α} (h : (a <|> b) = none) : a = none ∧ b = none := by
  cases a <;> simp_all

theorem Known.findSome {α : Type} {g k : α → Option Meaning} (l : List α) (h : ∀ x ∈ l, Known (g x) (k x)) :
    Known (l.findSome? g) (l.findSome? k) := by
  induction l with
  | nil => exact .inr rfl
  | cons x xs ih =>
    have hx := h x (.head _)
    have hs := ih fun y m => h y (.tail _ m)
    simp only [List.findSome?_cons]
    rcases hx with ⟨r, e⟩ | e
    · exact .inl ⟨r, by simp [e]⟩
    · rw [e]; cases k x with
      | none => exact hs
      | some y => exact .inr rfl

variable (h : v.Mends w)
include h

theorem ownMeaning_known (under : Option DeclId) (find : Find) (d : DeclId) (args : List Ty) (n : NameId) :
    Known (v.ownMeaning under find d args n) (w.ownMeaning under find d args n) := by
  simp only [DeclView.ownMeaning, ← h.facts]
  refine Known.findSome _ fun m _ => ?_
  rw [← decl_same h.facts]
  split
  any_goals exact .inr rfl
  · rcases h.items (.alias m under) with r | r
    · left
      cases e : v.item (.alias m under) <;> simp [e, Item.failed] at r
      exact ⟨_, rfl⟩
    · rw [← r, substAt_same h.facts]; exact .inr rfl

theorem inherited_known (under : Option DeclId) (find : Find) (n : NameId) :
    ∀ k d args seen, Known (v.inherited under find n k d args seen) (w.inherited under find n k d args seen)
  | 0, d, _, _ => .inl ⟨_, rfl⟩
  | k + 1, d, args, seen => by
    unfold DeclView.inherited
    split
    · exact .inr rfl
    split
    · exact .inl ⟨_, rfl⟩
    · rcases h.items (.base d) with r | r
      · left
        cases e : v.item (.base d) <;> simp [e, Item.failed] at r
        exact ⟨_, rfl⟩
      · rw [← r]
        split
        · exact .inl ⟨_, rfl⟩
        · simp only [← decl_same h.facts, ← substAt_same h.facts, ← hostMeaning_same h.facts]
          split
          · exact (ownMeaning_known h ..).orElse (inherited_known under find n k ..)
          · exact .inr rfl
        · rw [hostMeaning_same h.facts]; exact .inr rfl

theorem classMeaning_known (under : Option DeclId) (find : Find) (d : DeclId) (args : List Ty) (n : NameId) :
    Known (v.classMeaning under find d args n) (w.classMeaning under find d args n) := by
  unfold DeclView.classMeaning
  rw [← walkBound_same h.facts]
  exact (ownMeaning_known h ..).orElse (inherited_known h ..)

omit h in
theorem Known.beside {p a b : Option Meaning} (h : Known a b) :
    Known (DeclView.beside p a) (DeclView.beside p b) := by
  rcases h with ⟨r, rfl⟩ | rfl
  · exact .inl ⟨r, rfl⟩
  · exact .inr rfl

theorem levelMeaning_known (under : Option DeclId) (find : Find) (n : NameId) (d : DeclId) :
    Known (v.levelMeaning under find n d) (w.levelMeaning under find n d) := by
  unfold DeclView.levelMeaning
  rw [← decl_same h.facts, ← scopeArgs_same h.facts]
  split
  · exact .inr rfl
  · dsimp only
    split
    · exact .inr rfl
    · refine Known.beside ?_
      split
      · exact classMeaning_known h ..
      · exact .inr rfl

theorem aroundMeaning_known (under : Option DeclId) (n : NameId) :
    ∀ find ds, Known (v.aroundMeaning under find n ds) (w.aroundMeaning under find n ds)
  | _, [] => .inr rfl
  | find, d :: ds => by
    unfold DeclView.aroundMeaning
    simp only [← decl_same h.facts]
    exact (levelMeaning_known h ..).orElse (aroundMeaning_known under n _ ds)

theorem meaning_known (sc : Scope) (find : Find) (n : NameId) :
    Known (v.meaning sc find n) (w.meaning sc find n) := by
  unfold DeclView.meaning
  rw [← around_same h.facts, ← globalMeaning_same h.facts]
  exact Known.orElse (.inr rfl) ((aroundMeaning_known h ..).orElse (.inr rfl))

theorem typeMeaning_known (under : Option DeclId) (find : Find) (t : Ty) (n : NameId) :
    Known (v.typeMeaning under find t n) (w.typeMeaning under find t n) := by
  unfold DeclView.typeMeaning
  simp only [← decl_same h.facts, ← hostMeaning_same h.facts]
  split
  · split
    · exact classMeaning_known h ..
    · exact .inr rfl
  all_goals exact .inr rfl

/-! ## Names that are nowhere -/

theorem inherited_none {under : Option DeclId} {find : Find} {n : NameId} :
    ∀ k d args seen, v.inherited under find n k d args seen = none → v.chain under k d = w.chain under k d
  | 0, _, _, _, _ => rfl
  | k + 1, d, args, seen, e => by
    unfold DeclView.inherited at e
    unfold DeclView.chain
    rw [← decl_same h.facts]
    split at e
    · simp [*]
    split at e
    · cases e
    · rename_i hu _
      split
      · rfl
      · split at e
        · cases e
        · rename_i b as hb
          have r : v.item (.base d) = w.item (.base d) := by
            rcases h.items (.base d) with r | r
            · simp [hb, Item.failed] at r
            · exact r
          rw [← r, hb]
          simp only at e ⊢
          split at e
          · have e := (orElse_none e).2
            rw [inherited_none k b _ _ e]
          · -- a class of the host ends the chain in both
            rename_i nd
            cases k with
            | zero => rfl
            | succ k =>
              have : v.decl? b = none := by simpa using nd
              simp [DeclView.chain, ← decl_same h.facts, this]
        · rename_i c _ as hb
          have r : v.item (.base d) = w.item (.base d) := by
            rcases h.items (.base d) with r | r
            · simp [hb, Item.failed] at r
            · exact r
          rw [← r, hb]
          cases c with
          | script b => exact absurd rfl (as b)
          | engine c => rfl

theorem classMeaning_none {under : Option DeclId} {find : Find} {n : NameId} {d : DeclId} {args : List Ty}
    (e : v.classMeaning under find d args n = none) :
    v.chain under v.walkBound d = w.chain under w.walkBound d := by
  rw [← walkBound_same h.facts]
  exact inherited_none h _ _ _ _ (orElse_none e).2

theorem levelMeaning_none {under : Option DeclId} {find : Find} {n : NameId} {d : DeclId}
    (e : v.levelMeaning under find n d = none) :
    v.chain under v.walkBound d = w.chain under w.walkBound d := by
  by_cases c : (v.decl? d).any (·.kind == .cls) = true
  · unfold DeclView.levelMeaning at e
    split at e
    · simp_all
    · rename_i x hx
      simp only [hx, Option.any_some] at c
      simp only [c, ite_true] at e
      split at e
      · rename_i p
        simp [e] at p
      · refine classMeaning_none h (find := find) (n := n) (args := v.scopeArgs d) ?_
        unfold DeclView.beside at e
        split at e
        · cases e
        · cases e
        · exact (orElse_none e).2
  · have c' : (w.decl? d).any (·.kind == .cls) = false := by rw [← decl_same h.facts]; simpa using c
    have c : (v.decl? d).any (·.kind == .cls) = false := by simpa using c
    simp [DeclView.walkBound, DeclView.chain, c, c']

theorem aroundMeaning_none {under : Option DeclId} {n : NameId} :
    ∀ find ds, v.aroundMeaning under find n ds = none →
      ∀ d ∈ ds, v.chain under v.walkBound d = w.chain under w.walkBound d
  | _, [], _, _, m => by cases m
  | find, d :: ds, e, x, m => by
    unfold DeclView.aroundMeaning at e
    have e := orElse_none e
    rcases List.mem_cons.mp m with rfl | m
    · exact levelMeaning_none h e.1
    · exact aroundMeaning_none _ ds e.2 x m

theorem hidden_same {under : Option DeclId} {ds : List DeclId}
    (e : ∀ d ∈ ds, v.chain under v.walkBound d = w.chain under w.walkBound d) :
    v.hidden under ds = w.hidden under ds := by
  unfold DeclView.hidden
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.findSome?_cons, e d (.head _), decl_same h.facts] at ih ⊢
    rw [ih fun x m => e x (.tail _ m)]

/-! ## Types -/

omit h

/-- A result that rests on an answer that failed, or is the same in `w`. -/
def Stays {α : Type} (a b : DeclView.Res α) : Prop := (∃ r, a = .error (.quiet r)) ∨ a = b

theorem Stays.rfl {α : Type} {a : DeclView.Res α} : Stays a a := .inr _root_.rfl

theorem Stays.bind {α β : Type} {a b : DeclView.Res α} {f g : α → DeclView.Res β} (h : Stays a b)
    (k : ∀ x, Stays (f x) (g x)) : Stays (a >>= f) (b >>= g) := by
  rcases h with ⟨r, rfl⟩ | rfl
  · exact .inl ⟨r, _root_.rfl⟩
  · cases a with
    | error e => exact .rfl
    | ok x => exact k x

include h

theorem meaning_none {sc : Scope} {find : Find} {n : NameId} (e : v.meaning sc find n = none) :
    v.nowhere sc = w.nowhere sc := by
  unfold DeclView.nowhere
  rw [← around_same h.facts, ← h.facts,
    hidden_same h (aroundMeaning_none h _ _ (orElse_none (orElse_none e).2).1)]

theorem typeMeaning_none {under : Option DeclId} {find : Find} {n : NameId} {d : DeclId} {args : List Ty}
    (e : v.typeMeaning under find (.cls (.script d) args) n = none) :
    v.chain under v.walkBound d = w.chain under w.walkBound d := by
  unfold DeclView.typeMeaning at e
  simp only at e
  split at e
  · exact classMeaning_none h e
  · rename_i nd
    have c : v.decl? d = none := by simpa using nd
    have c' : w.decl? d = none := decl_same h.facts d ▸ c
    simp [DeclView.walkBound, DeclView.chain, c, c']

theorem memberOf_stays (sc : Scope) (find : Find) (at_ : UInt32) (x : Named) (n : NameId) :
    Stays (v.memberOf sc find at_ x n) (w.memberOf sc find at_ x n) := by
  unfold DeclView.memberOf
  rw [← whole_same h.facts]
  refine .bind .rfl fun t => ?_
  rcases typeMeaning_known h sc.under find t n with ⟨r, e⟩ | e
  · exact .inl ⟨r, by simp only [e]⟩
  · simp only [← e]
    cases m : v.typeMeaning sc.under find t n with
    | some x => cases x <;> exact .rfl
    | none =>
      refine .inr (congrArg (fun r => Except.error (DeclView.notFound find at_ r (.noMember n t)))
        (hidden_same h fun d hd => ?_))
      split at hd
      · cases List.mem_singleton.mp hd
        exact typeMeaning_none h (by assumption)
      · cases hd

mutual

theorem resolve_stays (sc : Scope) (find : Find) : ∀ x, Stays (v.resolve sc find x) (w.resolve sc find x)
  | .name at_ n => by
    unfold DeclView.resolve
    rcases meaning_known h sc find n with ⟨r, e⟩ | e
    · exact .inl ⟨r, by simp only [e]⟩
    · simp only [← e]
      cases m : v.meaning sc find n with
      | some x => cases x <;> exact .rfl
      | none => simp only [meaning_none h m]; exact .rfl
  | .preload at_ path => by
    unfold DeclView.resolve
    simp only [← h.facts, ← classNamed_same h.facts]
    exact .rfl
  | .member at_ x n => by
    unfold DeclView.resolve
    exact (resolve_stays sc find x).bind fun y => memberOf_stays h ..
  | .apply at_ x args => by
    unfold DeclView.resolve
    refine (resolve_stays sc find x).bind fun y => ?_
    rw [← takesArgs_same h.facts]
    split
    · exact .rfl
    · exact (types_stays sc _ args).bind fun ts => by rw [← put_same h.facts]; exact .rfl
  | .option at_ x => by
    unfold DeclView.resolve
    exact (resolve_stays sc find x).bind fun y => by rw [← whole_same h.facts]; exact .rfl
  | .func at_ async req opt rest ret => by
    unfold DeclView.resolve
    refine (types_stays sc _ req).bind fun a => (types_stays sc _ opt).bind fun b => ?_
    refine Stays.bind ?_ fun c => Stays.bind ?_ fun d => .rfl
    · cases rest with
      | none => exact .rfl
      | some r => exact (resolve_stays sc .types r).bind fun y => by rw [← whole_same h.facts]; exact .rfl
    · cases ret with
      | none => exact .rfl
      | some r => exact (resolve_stays sc .types r).bind fun y => by rw [← whole_same h.facts]; exact .rfl
  | .value _ => by unfold DeclView.resolve; exact .rfl
  | .hole _ => by unfold DeclView.resolve; exact .rfl

theorem types_stays (sc : Scope) (void : Bool) : ∀ xs, Stays (v.types sc void xs) (w.types sc void xs)
  | [] => by unfold DeclView.types; exact .rfl
  | x :: xs => by
    unfold DeclView.types
    refine (resolve_stays sc .types x).bind fun y => ?_
    rw [← whole_same h.facts]
    exact Stays.rfl.bind fun t => (types_stays sc void xs).bind fun ts => .rfl

end

theorem symbol_stays (sc : Scope) (find : Find) (t : Written) : Stays (v.symbol sc find t) (w.symbol sc find t) := by
  have of {a b : Option Meaning} (k : Known a b) : Stays (DeclView.symbol.of a) (DeclView.symbol.of b) := by
    rcases k with ⟨r, rfl⟩ | rfl
    · exact .inl ⟨r, _root_.rfl⟩
    · exact .rfl
  unfold DeclView.symbol
  split
  · exact of (meaning_known h ..)
  · refine .bind (resolve_stays h sc find _) fun x => ?_
    rw [← whole_same h.facts]
    exact .bind .rfl fun t => of (typeMeaning_known h ..)
  · rw [h.facts]; exact .rfl
  · exact .rfl

theorem typeAt_stays (sc : Scope) (void : Bool) (x : Written) : Stays (v.typeAt sc void x) (w.typeAt sc void x) := by
  unfold DeclView.typeAt
  exact (resolve_stays h sc .types x).bind fun y => by rw [← whole_same h.facts]; exact .rfl

/-! ## The calls -/

theorem alias_quiet (k : DeclId) (under : Option DeclId) (x : Written) :
    (∀ e ∈ (v.solveAlias k under x).2.errors, e ∈ (w.solveAlias k under x).2.errors) ∧
    ((v.solveAlias k under x).1 ≠ .failed → (v.solveAlias k under x).1 = (w.solveAlias k under x).1) := by
  unfold DeclView.solveAlias
  rcases resolve_stays h { decl := k, under } .all x with ⟨r, e⟩ | e
  · simp [e, DeclView.Fail.report]
  · simp [e]

theorem base_quiet (c : DeclId) (x : Option Written) :
    (∀ e ∈ (v.solveBase c x).2.errors, e ∈ (w.solveBase c x).2.errors) ∧
    ((v.solveBase c x).1 ≠ none → (v.solveBase c x).1 = (w.solveBase c x).1) := by
  unfold DeclView.solveBase
  cases x with
  | none => simp
  | some x =>
    simp only [← decl_same h.facts]
    rcases typeAt_stays h { decl := c, under := some c } false x with ⟨r, e⟩ | e
    · simp [e, DeclView.Fail.report]
    · simp [e]

theorem type_quiet (d : DeclId) (p : Part) (x : Written) :
    (∀ e ∈ (v.solveType d p x).2.errors, e ∈ (w.solveType d p x).2.errors) ∧
    ((v.solveType d p x).1 ≠ none → (v.solveType d p x).1 = (w.solveType d p x).1) := by
  unfold DeclView.solveType
  have rest : v.isRest d p = w.isRest d p := by unfold DeclView.isRest; rw [decl_same h.facts]
  have stays : Stays (v.partAt d p x) (w.partAt d p x) := by
    unfold DeclView.partAt
    rw [← rest]
    exact (typeAt_stays h { decl := d } (p == .result) x).bind fun _ => .rfl
  rcases stays with ⟨r, e⟩ | e
  · simp [e, DeclView.Fail.report]
  · simp [e]

theorem bound_stays (d : DeclId) (b : Bound) (x : Written) :
    Stays (v.solveBound d b x) (w.solveBound d b x) := by
  unfold DeclView.solveBound
  rcases resolve_stays h { decl := d } .types x with ⟨r, e⟩ | e
  · exact .inl ⟨r, by simp only [e]⟩
  · simp only [← e, ← whole_same h.facts]; exact .rfl

theorem ifaces_quiet (d : DeclId) (xs : List Written) :
    (∀ e ∈ (v.solveIfaces d xs).2.2.errors, e ∈ (w.solveIfaces d xs).2.2.errors) ∧
    ((v.solveIfaces d xs).2.1 = false → v.solveIfaces d xs = w.solveIfaces d xs) := by
  unfold DeclView.solveIfaces
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons]
    generalize List.foldr _ _ xs = a at ih ⊢
    generalize List.foldr _ _ xs = b at ih ⊢
    obtain ⟨is, fault, r⟩ := a
    obtain ⟨is', fault', r'⟩ := b
    simp only at ih ⊢
    rcases typeAt_stays h { decl := d } false x with ⟨q, e⟩ | e
    · simp only [e]
      refine ⟨fun y m => ?_, by simp⟩
      have m : y ∈ r.errors := m
      split
      · exact ih.1 y m
      · exact List.mem_append_right _ (ih.1 y m)
      · exact List.mem_append_right _ (ih.1 y m)
    · rw [← e]
      split
      · exact ⟨ih.1, fun f => by simpa using ih.2 f⟩
      · refine ⟨fun y m => ?_, by simp⟩
        rcases List.mem_append.mp m with m | m
        · exact List.mem_append_left _ m
        · exact List.mem_append_right _ (ih.1 y m)
      · refine ⟨fun y m => ?_, by simp⟩
        rcases List.mem_append.mp m with m | m
        · exact List.mem_append_left _ m
        · exact List.mem_append_right _ (ih.1 y m)

omit h in
/-- Whether a constraint has an error does not depend on those before it. -/
theorem bound_cases (v : DeclView) (d : DeclId) (x : Written) :
    (∃ e, ∀ b, v.solveBound d b x = .error e) ∨ ∃ f : Bound → Bound, ∀ b, v.solveBound d b x = .ok (f b) := by
  unfold DeclView.solveBound
  cases v.resolve { decl := d } .types x with
  | error e => exact .inl ⟨e, fun _ => rfl⟩
  | ok y =>
    have other : (∃ e, ∀ b : Bound, (do
        match ← v.whole false x.at_ y with
        | .cls c args => .ok { b with uppers := b.uppers ++ [.cls ⟨c, args⟩] }
        | .iface i args => .ok { b with uppers := b.uppers ++ [.iface ⟨i, args⟩] }
        | t => .error (.error x.at_ (.notBound t)) : Except DeclView.Fail Bound) = .error e) ∨
        ∃ f : Bound → Bound, ∀ b : Bound, (do
        match ← v.whole false x.at_ y with
        | .cls c args => .ok { b with uppers := b.uppers ++ [.cls ⟨c, args⟩] }
        | .iface i args => .ok { b with uppers := b.uppers ++ [.iface ⟨i, args⟩] }
        | t => .error (.error x.at_ (.notBound t)) : Except DeclView.Fail Bound) = .ok (f b) := by
      cases v.whole false x.at_ y with
      | error e => exact .inl ⟨e, fun _ => rfl⟩
      | ok t =>
        cases t
        case cls c args => exact .inr ⟨_, fun _ => rfl⟩
        case iface i args => exact .inr ⟨_, fun _ => rfl⟩
        all_goals exact .inl ⟨_, fun _ => rfl⟩
    cases y
    case cap c => exact .inr ⟨_, fun _ => rfl⟩
    all_goals exact other

abbrev BoundState := Bound × Bool × DeclView.Report

/-- `b` reports what `a` does, and is the same if nothing in `a` failed. -/
def Follows (a b : BoundState) : Prop :=
  (∀ e ∈ a.2.2.errors, e ∈ b.2.2.errors) ∧ (a.2.1 = false → a = b)

theorem bounds_follow (d : DeclId) (xs : List Written) (a b : BoundState) (i : Follows a b) :
    Follows
      (xs.foldl (init := a) fun (b, fault, r) x =>
        match v.solveBound d b x with | .ok b => (b, fault, r) | .error e => (b, true, r ++ e.report))
      (xs.foldl (init := b) fun (b, fault, r) x =>
        match w.solveBound d b x with | .ok b => (b, fault, r) | .error e => (b, true, r ++ e.report)) := by
  induction xs generalizing a b with
  | nil => exact i
  | cons x xs ih =>
    simp only [List.foldl_cons]
    refine ih _ _ ?_
    obtain ⟨a, f, r⟩ := a
    obtain ⟨b, f', r'⟩ := b
    simp only [Follows] at i ⊢
    rcases bound_cases v d x with ⟨e, he⟩ | ⟨g, hg⟩
    · rw [he]
      refine ⟨fun y m => ?_, by simp⟩
      rcases bound_stays h d {} x with ⟨q, hq⟩ | hq
      · cases (he {}).symm.trans hq
        have m : y ∈ r.errors := by simpa [DeclView.Fail.report] using (List.mem_append.mp m)
        split
        · exact i.1 y m
        · exact List.mem_append_left _ (i.1 y m)
      · rcases bound_cases w d x with ⟨e', he'⟩ | ⟨g, hg⟩
        · rw [he', ← show e = e' from Except.error.inj ((he {}).symm.trans (hq.trans (he' {})))]
          rcases List.mem_append.mp m with m | m
          · exact List.mem_append_left _ (i.1 y m)
          · exact List.mem_append_right _ m
        · cases (he {}).symm.trans (hq.trans (hg {}))
    · rw [hg]
      refine ⟨fun y m => ?_, fun hf => ?_⟩
      · split
        · exact i.1 y m
        · exact List.mem_append_left _ (i.1 y m)
      · cases i.2 hf
        rcases bound_stays h d a x with ⟨q, hq⟩ | hq
        · cases (hg a).symm.trans hq
        · rw [← hq, hg]

theorem params_quiet (d : DeclId) (xss : List (List Written)) :
    (∀ e ∈ (v.solveParams d xss).2.errors, e ∈ (w.solveParams d xss).2.errors) ∧
    ((v.solveParams d xss).1.fault = false → (v.solveParams d xss).1 = (w.solveParams d xss).1) := by
  unfold DeclView.solveParams
  induction xss with
  | nil => simp
  | cons xs xss ih =>
    have one := bounds_follow h d xs ({}, false, {}) ({}, false, {}) ⟨fun _ m => m, fun _ => rfl⟩
    simp only [List.map_cons, List.foldr_cons, List.any_cons, Bool.or_eq_false_iff, Header.mk.injEq] at ih ⊢
    refine ⟨fun y m => ?_, fun f => ?_⟩
    · rcases List.mem_append.mp m with m | m
      · exact List.mem_append_left _ (one.1 y m)
      · exact List.mem_append_right _ (ih.1 y m)
    · have k := ih.2 f.2
      have o := one.2 f.1
      exact ⟨by rw [k.1]; exact congrArg (·.1 :: _) o, by rw [k.2]; exact congrArg (·.2.1 || _) o⟩

/-! ### What stands above -/

theorem iface_same {i : DeclId} (f : (v.item (.iface i)).fault = false) :
    v.item (.iface i) = w.item (.iface i) := by
  rcases h.items (.iface i) with r | r
  · simp [Item.failed, f] at r
  · exact r

theorem depthOver_same (is : List IfaceApp) (f : v.ifacesFault is = []) :
    v.depthOver is = w.depthOver is ∧ w.ifacesFault is = [] := by
  unfold DeclView.depthOver DeclView.ifacesFault at *
  induction is with
  | nil => simp
  | cons i is ih =>
    simp only [List.filter_cons] at f ⊢
    split at f
    · simp at f
    · rename_i nf
      have nf : (v.item (.iface i.iface)).fault = false := by simpa using nf
      have s := iface_same h nf
      have ih := ih f
      have nf' : (w.item (.iface i.iface)).fault = false := s ▸ nf
      refine ⟨?_, by simpa [nf'] using ih.2⟩
      simp only [List.foldr_cons, ih.1, show v.ifaceDepth i.iface = w.ifaceDepth i.iface by
        simp [DeclView.ifaceDepth, s]]

theorem above_same (c : ClassRef) (f : v.classFault c = []) :
    v.classDepth c = w.classDepth c ∧ w.classFault c = [] := by
  unfold DeclView.classDepth DeclView.classFault at *
  cases c with
  | engine n => simp [h.facts]
  | script d =>
    simp only [← decl_same h.facts, ← h.facts] at f ⊢
    by_cases p : (v.decl? d).isSome = true
    · simp only [p, Bool.true_and, ite_true] at f ⊢
      split at f
      · simp at f
      · rename_i nf
        have nf : (v.item (.cls d)).fault = false := by simpa using nf
        have s : v.item (.cls d) = w.item (.cls d) := by
          rcases h.items (.cls d) with r | r
          · simp [Item.failed, nf] at r
          · exact r
        rw [← s]
        simp [nf]
    · simp [p]

theorem iface_quiet (i : DeclId) (xs : List Written) :
    (∀ e ∈ (v.solveIface i xs).2.errors, e ∈ (w.solveIface i xs).2.errors) ∧
    ((v.solveIface i xs).1.fault = false → (v.solveIface i xs).1 = (w.solveIface i xs).1) := by
  have q := ifaces_quiet h i xs
  unfold DeclView.solveIface
  refine ⟨fun y m => ?_, fun f => ?_⟩
  · have m : y ∈ (v.solveIfaces i xs).2.2.errors := by simpa using List.mem_append.mp m
    exact List.mem_append_left _ (q.1 y m)
  · simp only [Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff] at f
    have s := q.2 f.1
    have o := depthOver_same h _ f.2
    simp only [← s, o.1, o.2, f.2]

theorem cls_quiet (c : DeclId) (xs : List Written) :
    (∀ e ∈ (v.solveCls c xs).2.errors, e ∈ (w.solveCls c xs).2.errors) ∧
    ((v.solveCls c xs).1.fault = false → (v.solveCls c xs).1 = (w.solveCls c xs).1) := by
  have q := ifaces_quiet h c xs
  unfold DeclView.solveCls
  refine ⟨fun y m => ?_, fun f => ?_⟩
  · have m : y ∈ (v.solveIfaces c xs).2.2.errors := by simpa using List.mem_append.mp m
    exact List.mem_append_left _ (q.1 y m)
  · simp only [Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff, List.append_eq_nil_iff] at f
    obtain ⟨f1, f2, f3⟩ := f
    have s := q.2 f1
    have b : v.item (.base c) = w.item (.base c) := by
      rcases h.items (.base c) with r | r
      · simp only [Item.failed] at r
        simp [r] at f2
      · exact r
    have o := depthOver_same h _ f3
    split at f2
    · simp at f2
    · rename_i nb
      have a := above_same h _ f2
      simp only [← s, ← b, nb, f2, f3, o.1, o.2]
      cases g : v.item (.base c) with
      | none => simp [g] at nb
      | some x => simp only [g, Option.getD_some] at a ⊢; simp [a.1, a.2]

/-- **What a call for a header reports it reports too once an error elsewhere is
repaired, and if its answer has not failed, it stays.** -/
theorem header_quiet (i : Item) (x : i.Source) (a b : i.Ans) (r s : DeclView.Report)
    (hv : v.header? i x = some (a, r)) (hw : w.header? i x = some (b, s)) :
    (∀ e ∈ r.errors, e ∈ s.errors) ∧ (i.failed a = false → a = b) := by
  have use {p q : i.Ans × DeclView.Report} (hv : v.header? i x = some p) (hw : w.header? i x = some q)
      (k : (∀ e ∈ p.2.errors, e ∈ q.2.errors) ∧ (i.failed p.1 = false → p.1 = q.1)) :
      ∀ {a b r s}, v.header? i x = some (a, r) → w.header? i x = some (b, s) →
        (∀ e ∈ r.errors, e ∈ s.errors) ∧ (i.failed a = false → a = b) := by
    intro a b r s ha hb
    cases Option.some.inj (hv.symm.trans ha)
    cases Option.some.inj (hw.symm.trans hb)
    exact k
  cases i with
  | alias k under =>
    have q := alias_quiet h k under (.ofExpr Word.preload x)
    refine use rfl rfl ⟨q.1, fun f => q.2 fun e => ?_⟩ hv hw
    simp only [e, Item.failed] at f
    cases f
  | base c =>
    refine use rfl rfl ⟨(base_quiet h ..).1, fun f => (base_quiet h ..).2 fun e => ?_⟩ hv hw
    simp [Item.failed, e] at f
  | params d => exact use rfl rfl (params_quiet h ..) hv hw
  | cls c => exact use rfl rfl (cls_quiet h ..) hv hw
  | iface i => exact use rfl rfl (iface_quiet h ..) hv hw
  | type d p =>
    cases x with
    | written t =>
      refine use rfl rfl ⟨(type_quiet h ..).1, fun f => (type_quiet h ..).2 fun e => ?_⟩ hv hw
      simp [Item.failed, e] at f
    | _ => cases hv
  | _ => cases hv

end Front
