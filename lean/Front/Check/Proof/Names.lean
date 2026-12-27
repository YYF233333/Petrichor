module

public import Front.Check.Here
public import Front.Proof.Hier
import all Front.Decls
import all Front.Resolve
import all Front.Ok
import all Front.Judge
import all Front.Check.State
import all Front.Check.Names
import all Front.Check.Here

public section

/-
The lookups of `Front.Check.Names` and `Front.Check.Here` find what the relations of the first say.
-/

namespace Check
open Out Types
open Front (DeclView FactsOk ItemsOk Item)

theorem subset_length {α : Type} [DecidableEq α] : ∀ (as bs : List α), as.Nodup → (∀ a ∈ as, a ∈ bs) → as.length ≤ bs.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, bs, n, h => by
    have n' := List.nodup_cons.mp n
    have : as.length ≤ (bs.erase a).length := subset_length as _ n'.2 fun x m =>
      (List.mem_erase_of_ne (by rintro rfl; exact n'.1 m)).mpr (h x (.tail _ m))
    rw [List.length_erase_of_mem (h a (.head _))] at this
    have : 0 < bs.length := List.length_pos_of_mem (h a (.head _))
    simp only [List.length_cons]; omega

theorem run_bind {α β : Type} (j : Judge St α) (k : α → Judge St β) (v : DeclView) (s : St) (a : α)
    (h : j.run v s = (.ok a, [])) : (j >>= k).run v s = (k a).run v s := by
  show (Judge.bind j k).run v s = _
  simp [Judge.bind, h]

/-- `c` and the scripts' classes above it have their bases. -/
def Based (v : DeclView) (c : ClassRef) : Prop := ∀ c', c = .script c' → ∀ d e, Derives v d c' → v.decl? d = some e →
  e.kind = .cls → v.item (.base d) = some (v.item (.cls d)).says.base

private theorem host_total {v : DeclView} (s : St) (n : NameId) (c : ClassRef) (args : List View)
    (no : ∀ d, c = .script d → v.decl? d = none) :
    ∃ x, (inherited.hostOf (σ := St) n c).run v s = (.ok x, []) ∧
      match x with
      | some m => Inherits v n c args m
      | none => ∀ m, ¬ Inherits v n c args m := by
  unfold inherited.hostOf
  cases h : v.fact (.hostMember (.cls c) n) with
  | none =>
    refine ⟨none, ?_, fun m i => ?_⟩
    · show (Judge.bind _ _).run v s = _
      simp [Judge.bind, Judge.fact, h, pure, Judge.pure]
    · cases i with
      | own a => simp [no _ rfl] at a
      | up a => simp [no _ rfl] at a
      | host _ a => simp [h] at a
  | some om =>
    obtain ⟨o, m⟩ := om
    refine ⟨some (.host (o.getD c) m), ?_, .host no h⟩
    show (Judge.bind _ _).run v s = _
    simp [Judge.bind, Judge.fact, h, pure, Judge.pure]

/-! ## Up the bases -/

section
variable {α β : Type} {v : DeclView} {s : St} {look : α → DeclId → Front.Decl → Judge St (Ascent α β)}
  {next : α → DeclId → List Ty → Judge St α} {top : α → ClassRef → Judge St β}

/-- What a search comes to on its way up from a class. -/
inductive Ascends (v : DeclView) (s : St) (look : α → DeclId → Front.Decl → Judge St (Ascent α β))
    (next : α → DeclId → List Ty → Judge St α) (top : α → ClassRef → Judge St β) : α → ClassRef → β → Prop where
  | top {a : α} {c : ClassRef} {b : β} :
      (∀ d, c = .script d → v.decl? d = none) → (top a c).run v s = (.ok b, []) → Ascends v s look next top a c b
  | done {a : α} {d : DeclId} {e : Front.Decl} {b : β} :
      v.decl? d = some e → (look a d e).run v s = (.ok (.done b), []) → Ascends v s look next top a (.script d) b
  | up {a a' a'' : α} {d : DeclId} {e : Front.Decl} {up : ClassApp} {b : β} :
      v.decl? d = some e → (look a d e).run v s = (.ok (.on a'), []) → v.item (.base d) = some up →
      (next a' d up.args).run v s = (.ok a'', []) → Ascends v s look next top a'' up.cls b →
      Ascends v s look next top a (.script d) b

private theorem ascend_from (items : ItemsOk v) {ds : List DeclId}
    (len : ds.length ≤ (v.fact .counts).classes) (all : ∀ d e, v.decl? d = some e → e.kind = .cls → d ∈ ds)
    (looks : ∀ a d e, ∃ r, (look a d e).run v s = (.ok r, []))
    (nexts : ∀ a d as, ∃ r, (next a d as).run v s = (.ok r, []))
    (tops : ∀ a c, (∀ d, c = .script d → v.decl? d = none) → ∃ r, (top a c).run v s = (.ok r, [])) :
    ∀ k a c (seen : List DeclId), v.declared c → Based v c → seen.Nodup →
      (∀ d ∈ seen, d ∈ ds ∧ ∀ e, v.cls? c = some e → ∀ e', v.cls? (.script d) = some e' → e.depth < e'.depth) →
      v.walkBound ≤ k + seen.length →
      ∃ b, (ascend look next top k a c seen).run v s = (.ok b, []) ∧ Ascends v s look next top a c b := by
  intro k
  induction k with
  | zero =>
    intro a c seen dc good nd below fuel
    have := subset_length seen ds nd fun d m => (below d m).1
    simp only [DeclView.walkBound] at fuel
    omega
  | succ k ih =>
    intro a c seen dc good nd below fuel
    cases c with
    | engine c =>
      have no : ∀ d, ClassRef.engine c = .script d → v.decl? d = none := by intro d h; cases h
      obtain ⟨b, run⟩ := tops a _ no
      exact ⟨b, by unfold ascend; exact run, .top no run⟩
    | script d =>
      have fresh : d ∉ seen := fun m => by
        obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp dc
        exact Nat.lt_irrefl _ ((below d m).2 e he e he)
      have q : (decl? (σ := St) d).run v s = (.ok (v.decl? d), []) := rfl
      unfold ascend
      simp only [List.contains_eq_mem, fresh, decide_false, Bool.false_eq_true, ↓reduceIte]
      simp only [run_bind _ _ v s _ q]
      cases hd : v.decl? d with
      | none =>
        have no : ∀ x, ClassRef.script d = .script x → v.decl? x = none := by intro x h; cases h; exact hd
        obtain ⟨b, run⟩ := tops a _ no
        exact ⟨b, run, .top no run⟩
      | some e =>
        have kind : e.kind = .cls := by
          simp only [DeclView.declared, DeclView.cls?, hd] at dc
          by_cases h : e.kind = .cls
          · exact h
          · simp [h] at dc
        obtain ⟨r, first⟩ := looks a d e
        simp only [run_bind _ _ v s _ first]
        cases r with
        | done b => exact ⟨b, rfl, .done hd first⟩
        | on a' =>
          have hb := good d rfl d e .refl hd kind
          obtain ⟨_, _, up, hup, deep⟩ := items.cls d e hd kind
          generalize hbb : (v.item (.cls d)).says.base = b at hb hup
          have here : v.cls? (.script d) = some ⟨v.env d, some b, (v.item (.cls d)).says.implements, (v.item (.cls d)).says.depth⟩ := by
            simp [DeclView.cls?, hd, kind, hbb]
          have base : (Judge.item (σ := St) (.base d)).run v s = (.ok (some b), []) := by
            show (v.answers _, _) = _
            simp [DeclView.answers, hb, Item.failed]
          obtain ⟨a'', step⟩ := nexts a' d b.args
          obtain ⟨x, run, says⟩ := ih a'' b.cls (d :: seen) (by simp [DeclView.declared, hup])
            (by
              intro b' eb x ex dx
              obtain ⟨bc, ba⟩ := b
              cases eb
              exact good d rfl x ex (.up hb dx))
            (List.nodup_cons.mpr ⟨fresh, nd⟩) (by
              intro x m
              rcases List.mem_cons.mp m with rfl | m
              · refine ⟨all _ e hd kind, fun e1 h1 e2 h2 => ?_⟩
                rw [hup] at h1; cases h1
                rw [here] at h2; cases h2
                exact deep
              · refine ⟨(below x m).1, fun e1 h1 e2 h2 => ?_⟩
                rw [hup] at h1; cases h1
                have := (below x m).2 _ here _ h2
                simp only at this
                omega) (by simp only [List.length_cons]; omega)
          simp only [run_bind _ _ v s _ base, run_bind _ _ v s _ step]
          exact ⟨x, run, .up hd first hb step says⟩

/-- Every search comes to an answer, where the classes above have their bases. -/
theorem ascend_iff (facts : FactsOk v) (items : ItemsOk v)
    (looks : ∀ a d e, ∃ r, (look a d e).run v s = (.ok r, []))
    (nexts : ∀ a d as, ∃ r, (next a d as).run v s = (.ok r, []))
    (tops : ∀ a c, (∀ d, c = .script d → v.decl? d = none) → ∃ r, (top a c).run v s = (.ok r, []))
    (a : α) {c : ClassRef} (dc : v.declared c) (based : Based v c) :
    ∃ b, (ascend look next top v.walkBound a c []).run v s = (.ok b, []) ∧ Ascends v s look next top a c b := by
  obtain ⟨ds, len, all⟩ := facts.classes
  exact ascend_from items len all looks nexts tops _ a c [] dc based .nil (fun _ m => nomatch m) (by simp)
end

theorem ownMember_eq (v : DeclView) (s : St) (d : DeclId) (n : NameId) :
    (ownMember d n).run v s =
      (.ok ((v.fact (.named d n)).head?.bind fun x => (v.decl? x).map (x, ·)), []) := by
  unfold ownMember
  rw [run_bind _ _ v s (v.fact (.named d n)) rfl]
  cases v.fact (.named d n) <;> rfl

private theorem inherited_look (v : DeclView) (s : St) (n : NameId) (args : List View) (d : DeclId) (e : Front.Decl) :
    (inherited.look n args d e).run v s = (.ok (
      match (v.fact (.named d n)).head?.bind fun x => (v.decl? x).map (x, ·) with
      | some (m, e) => .done (some (.script m e args))
      | none => .on args), []) := by
  unfold inherited.look
  rw [run_bind _ _ v s _ (ownMember_eq v s d n)]
  split <;> rename_i h <;> simp only [h] <;> rfl

/-- `inherited` ends, and finds the member that `Inherits` says, or none. -/
theorem inherited_iff {v : DeclView} (facts : FactsOk v) (items : ItemsOk v) (s : St) (n : NameId) {c : ClassRef}
    (args : List View) (dc : v.declared c) (based : Based v c) :
    ∃ x, (inherited (σ := St) n v.walkBound c args).run v s = (.ok x, []) ∧
      match x with
      | some m => Inherits v n c args m
      | none => ∀ m, ¬ Inherits v n c args m := by
  obtain ⟨x, run, way⟩ := ascend_iff (look := inherited.look n) (next := baseArgs) (top := fun _ => inherited.hostOf n)
    facts items (fun a d e => ⟨_, inherited_look v s n a d e⟩) (fun _ _ _ => ⟨_, rfl⟩)
    (fun a c no => let ⟨x, run, _⟩ := host_total s n c a no; ⟨x, run⟩) args dc based
  refine ⟨x, run, ?_⟩
  clear run dc based
  induction way with
  | @top a c b no run =>
    obtain ⟨y, run', says⟩ := host_total s n c a no
    rw [run] at run'
    cases run'
    exact says
  | @done a d e b hd run =>
    rw [inherited_look] at run
    cases hn : v.fact (.named d n) with
    | nil => simp [hn] at run
    | cons m rest =>
      obtain ⟨me, _, hm, _⟩ := (facts.named d n m).mp (by simp [hn])
      simp only [hn, List.head?_cons, Option.bind_some, hm, Option.map_some, Prod.mk.injEq, Except.ok.injEq,
        Ascent.done.injEq, and_true] at run
      subst run
      exact .own hd (by simp [hn]) hm
  | @up a a' a'' d e b x hd run hb next _ ih =>
    rw [inherited_look] at run
    cases hn : v.fact (.named d n) with
    | cons m rest =>
      obtain ⟨me, _, hm, _⟩ := (facts.named d n m).mp (by simp [hn])
      simp [hn, hm] at run
    | nil =>
      simp only [hn, List.head?_nil, Option.bind_none, Prod.mk.injEq, Except.ok.injEq, Ascent.on.injEq, and_true] at run
      subst run
      have : through (v.scopeIds d) a b.args = a'' := by
        have p : (baseArgs (σ := St) a d b.args).run v s = (.ok (through (v.scopeIds d) a b.args), []) := rfl
        rw [p] at next
        simpa using next
      subst this
      cases x with
      | some m => exact .up hd hn hb ih
      | none =>
        intro m i
        cases i with
        | own _ a => simp [hn] at a
        | up _ _ a r => rw [hb] at a; cases a; exact ih _ r
        | host no => simp [no d rfl] at hd

variable {v : DeclView} {n : NameId} {d : DeclId} {e : Front.Decl}

/-! ## Uniqueness, even without assumptions on the view -/

theorem Inherits.unique {c : ClassRef} {args : List View} {m m' : Member}
    (h : Inherits v n c args m) (h' : Inherits v n c args m') : m = m' := by
  induction h generalizing m' with
  | own hd hn hm =>
    cases h' with
    | own => grind
    | up _ empty => simp [empty] at hn
    | host no => simp [no _ rfl] at hd
  | up hd empty hb _ ih =>
    cases h' with
    | own _ hn => simp [empty] at hn
    | up _ _ hb' h => rw [hb] at hb'; cases hb'; exact ih h
    | host no => simp [no _ rfl] at hd
  | host no hm =>
    cases h' with
    | own hd | up hd => simp [no _ rfl] at hd
    | host _ hm' => rw [hm] at hm'; cases hm'; rfl

theorem MemberOf.unique {m m' : Member} (h : MemberOf v n d e m) (h' : MemberOf v n d e m') :
    m = m' := by
  unfold MemberOf at h h'
  split at h <;> simp_all only
  · exact h.unique h'
  · grind

theorem Has.unique {l : Scope} {f g : Found} (h : Has v n l f) (h' : Has v n l g) : f = g := by
  cases h <;> cases h' <;> grind [MemberOf.unique]

/-- The first scope that offers a name decides, even when the use will fail. -/
def First (v : DeclView) (n : NameId) (ls : List Scope) (f : Found) : Prop :=
  ∃ before l after, ls = before ++ l :: after ∧ Has v n l f ∧ ∀ k ∈ before, ∀ g, ¬ Has v n k g

private theorem first_cons {l : Scope} {ls : List Scope} {f : Found} :
    First v n (l :: ls) f ↔ Has v n l f ∨ (∀ g, ¬ Has v n l g) ∧ First v n ls f := by
  constructor
  · rintro ⟨_ | ⟨k, ks⟩, i, rest, eq, h, no⟩
    · cases eq
      exact .inl h
    · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      exact .inr ⟨no _ (.head _), ks, i, rest, rfl, h, fun j m => no j (.tail _ m)⟩
  · rintro (h | ⟨no, ks, k, rest, rfl, h, earlier⟩)
    · exact ⟨[], l, ls, rfl, h, by simp⟩
    · refine ⟨l :: ks, k, rest, rfl, h, fun j m => ?_⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact no
      · exact earlier _ m

theorem First.unique {ls : List Scope} {f g : Found} (h : First v n ls f) (h' : First v n ls g) :
    f = g := by
  induction ls with
  | nil => simp [First] at h
  | cons l ls ih =>
    rcases first_cons.mp h with a | ⟨no, a⟩ <;> rcases first_cons.mp h' with b | ⟨no', b⟩
    · exact a.unique b
    · exact absurd a (no' _)
    · exact absurd b (no _)
    · exact ih a b

/-! ## Access through a base class -/

private theorem run_decl (s : St) (d : DeclId) :
    (decl? d).run v s = (.ok (v.decl? d), []) := rfl

private theorem run_base (s : St) {b : ClassApp} (hb : v.item (.base d) = some b) :
    (Judge.item (.base d)).run v s = (.ok (some b), []) := by
  show (v.answers _, _) = _
  simp [DeclView.answers, hb, Item.failed]

private theorem run_bound (v : DeclView) (s : St) : walkBound.run v s = (.ok v.walkBound, []) := rfl

private theorem run_around (v : DeclView) (s : St) (d : DeclId) :
    (around d).run v s = (.ok (v.around d), []) := rfl

theorem Based.up {b : DeclId} {args : List Ty} (good : Based v (.script d))
    (hb : v.item (.base d) = some ⟨.script b, args⟩) : Based v (.script b) := by
  intro c h x o hx
  cases h
  exact good d rfl x o (.up hb hx)

/-- `test` gives `f` and reports nothing. -/
def Tests (v : DeclView) (s : St) (test : DeclId → Judge St Bool) (f : DeclId → Bool) : Prop :=
  ∀ c, (test c).run v s = (.ok (f c), [])

private theorem climb_way (items : ItemsOk v) {s : St} {test : DeclId → Judge St Bool} {f : DeclId → Bool}
    (gives : Tests v s test f) {top : Unit → ClassRef → Judge St Bool} (none : ∀ c, (top () c).run v s = (.ok false, []))
    {u : Unit} {c : ClassRef} {b : Bool}
    (way : Ascends v s (fun _ d _ => do return if ← test d then Ascent.done true else .on ()) (fun _ _ _ => pure ()) top u c b) :
    match c with
    | .engine _ => b = false
    | .script d => ∀ e, v.decl? d = some e → e.kind = .cls → Based v (.script d) →
      (b = true ↔ ∃ m, Derives v m d ∧ f m = true) := by
  have looks (d : DeclId) : (do return if ← test d then Ascent.done true else .on () : Judge St (Ascent Unit Bool)).run v s =
      (.ok (if f d then .done true else .on ()), []) := run_bind _ _ v s _ (gives d)
  induction way with
  | @top _ c b no run =>
    rw [none] at run
    cases run
    cases c with
    | engine => rfl
    | script d => intro e hd; rw [no d rfl] at hd; cases hd
  | @done _ d _ b hd run =>
    intro _ _ _ _
    rw [looks] at run
    split at run
    · next h => cases run; exact iff_of_true rfl ⟨_, .refl, h⟩
    · cases run
  | @up _ _ _ d e a b hd run hb _ _ ih =>
    intro x hx kind good
    rw [looks] at run
    split at run
    · cases run
    · next here =>
      obtain ⟨c, args⟩ := a
      cases c with
      | engine c =>
        cases ih
        refine iff_of_false (by decide) ?_
        rintro ⟨m, h, t⟩
        cases h with
        | refl => exact here t
        | up h => rw [hb] at h; cases h
      | script c =>
        rw [hd] at hx; cases hx
        have hb' := good d rfl d e .refl hd kind
        obtain ⟨base, _, up, hup, _⟩ := items.cls d e hd kind
        rw [← Option.some.inj (hb.symm.trans hb')] at base hup
        obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (base.2 c rfl)
        have kc : o.kind = .cls := by
          by_cases kc : o.kind = .cls
          · exact kc
          · simp [DeclView.cls?, ho, kc] at hup
        refine (ih o ho kc (good.up hb)).trans ⟨fun ⟨m, h, t⟩ => ⟨m, .up hb h, t⟩, ?_⟩
        rintro ⟨m, h, t⟩
        cases h with
        | refl => exact absurd t here
        | up h r => rw [hb] at h; cases h; exact ⟨m, r, t⟩

theorem climb_iff (facts : FactsOk v) (items : ItemsOk v) (s : St) {test : DeclId → Judge St Bool} {f : DeclId → Bool}
    (gives : Tests v s test f) (hd : v.decl? d = some e) (kind : e.kind = .cls) (good : Based v (.script d)) :
    ∃ b, (climb test v.walkBound d).run v s = (.ok b, []) ∧ (b = true ↔ ∃ m, Derives v m d ∧ f m = true) := by
  have looks (a : Unit) (d : DeclId) (_ : Front.Decl) :
      (do return if ← test d then Ascent.done true else .on () : Judge St (Ascent Unit Bool)).run v s =
        (.ok (if f d then .done true else .on ()), []) := run_bind _ _ v s _ (gives d)
  obtain ⟨b, run, way⟩ := ascend_iff (look := fun _ d _ => do return if ← test d then .done true else .on ())
    (next := fun _ _ _ => pure ()) (top := fun _ _ => pure false) facts items (fun a d e => ⟨_, looks a d e⟩)
    (fun _ _ _ => ⟨_, rfl⟩) (fun _ _ _ => ⟨_, rfl⟩) () (c := .script d) (by simp [DeclView.declared, DeclView.cls?, hd, kind]) good
  exact ⟨b, run, climb_way items gives (fun _ => rfl) way e hd kind good⟩

private theorem derives_iff (facts : FactsOk v) (items : ItemsOk v) (s : St) (p : Site)
    (good : ∀ c ∈ v.around p.decl, Based v (.script c)) (m : DeclId) :
    ∃ b, (mayUse.derives p m).run v s = (.ok b, []) ∧
      (b = true ↔ ∃ c, classOf v p = some c ∧ Derives v m c) := by
  unfold mayUse.derives
  rw [run_bind _ _ v s (classOf v p) rfl]
  cases hc : classOf v p with
  | none => exact ⟨false, rfl, by simp⟩
  | some c =>
    have mem := List.mem_of_find?_eq_some hc
    have test := List.find?_some hc
    obtain ⟨e, he, kind⟩ : ∃ e, v.decl? c = some e ∧ e.kind = .cls := by
      simpa [Option.any_eq_true] using test
    obtain ⟨b, run, spec⟩ := climb_iff facts items s (test := fun x => pure (x == m)) (f := (· == m))
      (fun _ => rfl) he kind (good c mem)
    exact ⟨b, run, by simpa using spec⟩

/-- `e`, a member of the class `m`, overrides a public method. -/
private def Overrides (v : DeclView) (e : Front.Decl) (m : DeclId) : Prop :=
  e.kind = .func ∧ ∃ n, e.name = some n ∧ n ≠ Front.Word._init ∧ ∃ b, Derives v b m ∧ publicHere v n b = true

private theorem overrides_iff (facts : FactsOk v) (items : ItemsOk v) (s : St) (e : Front.Decl) {m : DeclId}
    {o : Front.Decl} (hm : v.decl? m = some o) (kind : o.kind = .cls) (good : e.kind = .func → Based v (.script m)) :
    ∃ b, (mayUse.overrides (some e) m).run v s = (.ok b, []) ∧ (b = true ↔ Overrides v e m) := by
  by_cases func : e.kind = .func
  · cases name : e.name with
    | none =>
      refine ⟨false, ?_, by simp [Overrides, name]⟩
      cases e; cases func; cases name; rfl
    | some n =>
      by_cases init : n = Front.Word._init
      · refine ⟨false, ?_, by simp [Overrides, name, init]⟩
        cases e; cases func; cases name
        unfold mayUse.overrides
        simp [init]; rfl
      · obtain ⟨b, run, spec⟩ := climb_iff facts items s
          (test := fun c => ofFacts (publicHere · n c) fun _ _ f => by simp only [publicHere, DeclView.decl?, f])
          (f := publicHere v n) (fun _ => rfl) hm kind (good func)
        refine ⟨b, ?_, spec.trans (by simp [Overrides, func, name, init])⟩
        cases e; cases func; cases name
        unfold mayUse.overrides
        simp only [beq_iff_eq, init, ↓reduceIte]
        exact run
  · refine ⟨false, ?_, by simp [Overrides, func]⟩
    unfold mayUse.overrides
    split
    · rename_i h; cases h; exact absurd rfl func
    · rfl

/-- The classes above the one that declares the method `d` have their bases. -/
def AboveBased (v : DeclView) (d : DeclId) : Prop :=
  ∀ e m, v.decl? d = some e → e.kind = .func → e.parent = some m → Based v (.script m)

private theorem mayUse_go (facts : FactsOk v) (items : ItemsOk v) (s : St) (p : Site)
    (good : ∀ c ∈ v.around p.decl, Based v (.script c)) (d : DeclId) (e : Front.Decl)
    (above : AboveBased v d) (hd : v.decl? d = some e) (other : d.file ≠ p.decl.file) :
    ∃ b, (mayUse.go p (v.around d)).run v s = (.ok b, []) ∧ (b = true ↔ MayUse v p d) := by
  cases parent : e.parent with
  | none =>
    have top : v.around d = [d] := Front.around_top (by grind)
    refine ⟨true, ?_, iff_of_true rfl (.top hd parent)⟩
    rw [top, mayUse.go, run_bind _ _ v s _ (run_decl s d), hd]
    split <;> rfl
  | some m =>
    obtain ⟨file, lt, o, ho, inside⟩ := facts.parent _ _ _ hd parent
    obtain ⟨ds, tail⟩ : ∃ ds, v.around m = m :: ds := by
      rw [DeclView.around]
      split <;> try split
      all_goals exact ⟨_, rfl⟩
    rw [Front.around_cons facts hd parent, tail, mayUse.go, run_bind _ _ v s _ (run_decl s d), hd]
    cases pub : e.pub with
    | true => exact ⟨true, by simp [pub]; rfl, iff_of_true rfl (.pub hd pub)⟩
    | false =>
      simp only [Option.any, pub, Bool.false_eq_true, ↓reduceIte, run_bind _ _ v s _ (run_decl s m), ho]
      by_cases kind : o.kind = .cls
      · obtain ⟨b, run, spec⟩ := derives_iff facts items s p good m
        simp only [kind, beq_self_eq_true, ↓reduceIte, run_bind _ _ v s _ run]
        cases b with
        | true =>
          obtain ⟨c, hc, up⟩ := spec.mp rfl
          exact ⟨true, rfl, iff_of_true rfl (.derived hd parent ho kind hc up)⟩
        | false =>
          obtain ⟨b, run, spec'⟩ := overrides_iff facts items s e ho kind fun func => above e m hd func parent
          refine ⟨b, by simpa using run, spec'.trans ⟨?_, ?_⟩⟩
          · rintro ⟨func, n, name, init, x, up, pub⟩
            exact .overrides hd func name init parent ho kind up pub
          · have no : ¬ ∃ c, classOf v p = some c ∧ Derives v m c := fun h => by simpa using spec.mpr h
            intro h
            unfold Overrides
            cases h <;> grind
      · have notFunc : o.kind ≠ .func := by
          intro h
          rw [h] at inside
          cases e.kind <;> simp [Front.DeclKind.inside] at inside
        obtain ⟨b, run, spec⟩ := mayUse_go facts items s p good m o
          (fun o' _ h f _ => absurd (by rw [ho] at h; cases h; exact f) notFunc) ho (file ▸ other)
        rw [tail] at run
        refine ⟨b, by simpa [kind] using run, spec.trans ⟨.part hd parent ho kind, ?_⟩⟩
        intro h
        cases h <;> grind
termination_by d.path.toNat
decreasing_by exact UInt32.lt_iff_toNat_lt.mp lt

/-- It needs the bases of the caller's class, and of the class of `d` if `d` is a method. -/
theorem mayUse_iff (facts : FactsOk v) (items : ItemsOk v) (s : St) (p : Site) (d : DeclId)
    (good : ∀ c ∈ v.around p.decl, Based v (.script c)) (above : AboveBased v d) (hd : (v.decl? d).isSome = true) :
    ∃ b, (mayUse p d).run v s = (.ok b, []) ∧ (b = true ↔ MayUse v p d) := by
  unfold mayUse
  simp only [beq_iff_eq]
  split
  · next h => exact ⟨true, rfl, iff_of_true rfl (.file h)⟩
  · next h =>
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hd
    rw [run_bind _ _ v s _ (run_around v s d)]
    exact mayUse_go facts items s p good d e above he h

/-! ## One declaration in the search for a bare name -/

private theorem bind_member {s : St} {β : Type} {j : Judge St (Option Member)}
    {k : Option Member → Judge St β} {P : Except Reason β × List Diag → Prop} (Q : Member → Prop)
    (lookup : ∃ x, j.run v s = (.ok x, []) ∧ match x with
      | some m => Q m
      | none => ∀ m, ¬ Q m)
    (hit : ∀ m, Q m → P ((k (some m)).run v s))
    (miss : (∀ m, ¬ Q m) → P ((k none).run v s)) : P ((j >>= k).run v s) := by
  obtain ⟨x, run, spec⟩ := lookup
  rw [run_bind _ _ v s _ run]
  cases x with
  | some m => exact hit m spec
  | none => exact miss spec

/-- On a miss the second component records whether a member needed an outer instance. -/
def Level (v : DeclView) (n : NameId) (inner : Bool) (d : DeclId) (e : Front.Decl)
    (r : Except Reason (Option (Member ⊕ TypeParamId) × Bool) × List Diag) : Prop :=
  let l := if inner then Scope.own d else Scope.outer d
  ∃ x other, r = (.ok (x, other), []) ∧ match x with
    | some (.inl m) => Has v n l (.member m)
    | some (.inr a) => Has v n l (.param a)
    | none => (∀ f, ¬ Has v n l f) ∧ (other = true ↔ ∃ m, MemberOf v n d e m)

/-! What `here` has worked out. -/

private theorem here_site (v : DeclView) (p : Site) : (here v p).site = p := rfl
private theorem here_levels (v : DeclView) (p : Site) : (here v p).levels = levelsOf v (v.around p.decl) := rfl
private theorem here_around (v : DeclView) (p : Site) : (here v p).around = v.around p.decl := rfl
private theorem here_bound (v : DeclView) (p : Site) : (here v p).bound = v.walkBound := rfl

private theorem level_param {inner other : Bool} {args : List View} (hd : v.decl? d = some e)
    (blocked : ∀ m, MemberOf v n d e m → (inner || m.static) = false)
    (present : other = true ↔ ∃ m, MemberOf v n d e m) :
    Level v n inner d e (.ok (levelOf.param n ⟨d, e, args⟩, other), []) := by
  refine ⟨_, _, rfl, ?_⟩
  unfold levelOf.param
  dsimp only
  cases param : e.typeParams.idxOf? n with
  | some i =>
    cases inner with
    | true => exact Has.ownParam hd (by simpa using blocked) param
    | false => exact Has.outerParam hd (by simpa using blocked) param
  | none =>
    refine ⟨?_, present⟩
    cases inner <;> intro f h <;> cases h <;> grind

theorem levelOf_iff (facts : FactsOk v) (items : ItemsOk v) (s : St) (p : Site) (n : NameId) (inner : Bool)
    (hd : v.decl? d = some e) (good : Based v (.script d)) :
    Level v n inner d e ((levelOf (here v p) n inner ⟨d, e, (v.scopeIds d).map .param⟩).run v s) := by
  unfold levelOf
  dsimp only
  rw [here_bound]
  apply bind_member (MemberOf v n d e)
  · split
    · next kind =>
      obtain ⟨x, run, says⟩ := inherited_iff facts items s n
        (c := .script d) ((v.scopeIds d).map .param) (by simp [DeclView.declared, DeclView.cls?, hd, kind]) good
      exact ⟨x, run, by cases x <;> simpa only [MemberOf, kind] using says⟩
    · next kind =>
      rw [run_bind _ _ v s _ (ownMember_eq v s d n)]
      cases named : (v.fact (.named d n)).head? with
      | none => exact ⟨none, rfl, by simp [MemberOf, kind, named]⟩
      | some x =>
        simp only [Option.bind_some]
        cases ho : v.decl? x with
        | none => exact ⟨none, rfl, by simp [MemberOf, kind, named, ho]⟩
        | some o =>
          refine ⟨some (.script x o ((v.scopeIds d).map .param)), rfl, ?_⟩
          simp [MemberOf, kind, named, ho]
    · next nc ns =>
      refine ⟨none, rfl, fun m h => ?_⟩
      unfold MemberOf at h
      split at h <;> contradiction
  · intro m hm
    dsimp only
    split
    · next visible =>
      refine ⟨_, _, rfl, ?_⟩
      cases inner with
      | true => exact Has.own hd hm
      | false => exact Has.outer hd hm (by simpa using visible)
    · next hidden =>
      apply level_param hd _ (iff_of_true rfl ⟨m, hm⟩)
      intro m' hm'
      rw [hm'.unique hm]
      simpa using hidden
  · intro no
    exact level_param hd (fun m h => absurd h (no m)) (by simp [no])

/-! ## What the first match decides -/

private theorem Inherits.decl {c : ClassRef} {args as : List View}
    (h : Inherits v n c args (.script d e as)) : v.decl? d = some e := by
  generalize hm : Member.script d e as = m at h
  induction h with
  | own _ _ hd => cases hm; exact hd
  | up _ _ _ _ ih => exact ih hm
  | host => cases hm

private theorem MemberOf.decl {x : DeclId} {o : Front.Decl} {args : List View}
    (h : MemberOf v n x o (.script d e args)) : v.decl? d = some e := by
  unfold MemberOf at h
  split at h
  · exact h.decl
  · grind
  · contradiction

private theorem Has.decl {l : Scope} {args : List View}
    (has : Has v n l (.member (.script d e args))) : v.decl? d = some e := by
  cases has with
  | case _ hd => exact hd
  | own _ hm | outer _ hm => exact hm.decl

def Reports (r : Except Reason Thing × List Diag) (i : Issue) (at_ : Place) : Prop :=
  ∃ also, r = (.error (.here at_), [⟨i, .code at_, also⟩])

theorem Member.use_iff (facts : FactsOk v) (items : ItemsOk v) (s : St) (p : Site)
    (at_ : UInt32) (n : NameId) (args : List View) (good : ∀ c ∈ v.around p.decl, Based v (.script c))
    (above : AboveBased v d) (hd : v.decl? d = some e) :
    let r := ((Member.script d e args).use p at_ n).run v s
    (MayUse v p d → r = (thingOf d e args).run v s) ∧
    (¬ MayUse v p d → Reports r (.notPub n) ⟨p.piece, .name at_⟩) := by
  obtain ⟨b, run, spec⟩ := mayUse_iff facts items s p d good above (by simp [hd])
  have named : (mayName_2_4_1 p at_ n d e).run v s =
      if b then (.ok (), []) else (.error (.here ⟨p.piece, .name at_⟩),
        [⟨.notPub n, .code ⟨p.piece, .name at_⟩, [.code ⟨.decl d, if e.name.isSome then .name 0 else .node 0⟩]⟩]) := by
    rw [mayName_2_4_1, run_bind _ _ v s _ run]
    cases b <;> rfl
  constructor
  · intro h
    rw [spec.mpr h] at named
    simp only [Member.use, run_bind _ _ v s _ named]
  · intro h
    rw [Bool.eq_false_iff.mpr (mt spec.mp h)] at named
    refine ⟨[.code ⟨.decl d, if e.name.isSome then .name 0 else .node 0⟩], ?_⟩
    show (Judge.bind _ _).run v s = _
    simp [Judge.bind, named]

private theorem Based.derives {c m : DeclId} (good : Based v (.script c)) (h : Derives v m c) : Based v (.script m) := by
  induction h with
  | refl => exact good
  | up hb _ ih => exact ih (good.up hb)

/-- A method that a class has comes from it or from a class above it. -/
private theorem Inherits.above (facts : FactsOk v) {c : ClassRef} {args as : List View} (good : Based v c)
    (h : Inherits v n c args (.script d e as)) : AboveBased v d := by
  generalize hm : Member.script d e as = m at h
  induction h with
  | own hc head hd =>
    cases hm
    intro e' m' he func parent
    obtain ⟨o, p, ho, _, hp, where_⟩ := (facts.named _ _ _).mp (List.mem_of_head? head)
    rw [he] at ho
    cases ho
    rw [parent] at hp
    cases hp
    rcases where_ with rfl | ⟨case, _⟩
    · exact good
    · rw [func] at case; cases case
  | up _ _ hb _ ih =>
    refine ih ?_ hm
    intro b eq
    rename_i b' _ _ _ _
    obtain ⟨bc, bargs⟩ := b'
    cases eq
    exact good.up hb b rfl
  | host => cases hm

/-- The declaration whose scope it is. -/
private def Scope.of : Scope → DeclId
  | .cases d | .own d | .outer d => d

/-- What stands before a case in its enum are cases. -/
private theorem case_kind (facts : FactsOk v) {c m : DeclId} (mem : m ∈ v.casesBefore c) (hm : v.decl? m = some e) :
    e.kind = .case := by
  unfold DeclView.casesBefore at mem
  split at mem
  · rename_i hc
    obtain ⟨o, ho, parent⟩ := (facts.members _ m).mp (List.takeWhile_subset _ mem)
    rw [hm] at ho
    cases ho
    obtain ⟨_, _, a, ha, ka⟩ := facts.parent _ _ _ hc rfl
    obtain ⟨_, _, b, hb, kb⟩ := facts.parent _ _ _ hm parent
    rw [ha] at hb
    cases hb
    have enum : a.kind = .enum_ := by
      cases h : a.kind <;> simp [h, Front.DeclKind.inside] at ka ⊢
    rw [enum] at kb
    cases h : e.kind <;> simp [h, Front.DeclKind.inside] at kb ⊢
  · cases mem

private theorem Has.above (facts : FactsOk v) {l : Scope} {args : List View} (good : Based v (.script (Scope.of l)))
    (has : Has v n l (.member (.script d e args))) : AboveBased v d := by
  have member {x : DeclId} {o : Front.Decl} (g : Based v (.script x)) (hx : v.decl? x = some o)
      (h : MemberOf v n x o (.script d e args)) : AboveBased v d := by
    unfold MemberOf at h
    split at h
    · exact h.above facts g
    · rename_i kind
      obtain ⟨y, o', head, ho, eq⟩ := h
      cases eq
      intro e' m' he func parent
      obtain ⟨o'', p, ho', _, hp, where_⟩ := (facts.named _ _ _).mp (List.mem_of_head? head)
      rw [he] at ho'
      cases ho'
      rw [parent] at hp
      cases hp
      rcases where_ with rfl | ⟨case, _⟩
      · exact g
      · rw [func] at case; cases case
    · contradiction
  cases has with
  | case found hd =>
    intro e' m' he func parent
    rename_i c
    have mem := List.mem_of_find?_eq_some found
    have kind : e'.kind = .case := case_kind facts mem he
    rw [func] at kind
    cases kind
  | own hx hm => exact member good hx hm
  | outer hx hm => exact member good hx hm

/-- The match decides whether a receiver is needed before checking visibility. -/
def BareAnswer (v : DeclView) (s : St) (p : Site) (at_ : UInt32) (n : NameId)
    (r : Except Reason Thing × List Diag) : Found → Prop
  | .param x => r = (.ok (.type (.type (.param x))), [])
  | .member m =>
    if m.static || p.self then
      match m with
      | .script d e args =>
        (MayUse v p d → r = (thingOf d e args).run v s) ∧
        (¬ MayUse v p d → Reports r (.notPub n) ⟨p.piece, .name at_⟩)
      | .host .. => r = (m.use p at_ n).run v s
    else Reports r .noSelf ⟨p.piece, .node at_⟩

/-! ## Outside every declaration -/

/-- The parser skipped nothing in this declaration or its script bases. -/
def Unskipped (v : DeclView) (d : DeclId) : Prop :=
  ∀ x e, Derives v x d → v.decl? x = some e → e.skipped = false

private theorem hidden_up (facts : FactsOk v) (items : ItemsOk v) (s : St) (d : DeclId) (good : Based v (.script d))
    (whole : Unskipped v d) :
    (hidden.up v.walkBound d).run v s = (.ok none, []) := by
  have way : ∀ {u c b}, Ascends v s hidden.look (fun _ _ _ => pure ()) (fun _ _ => pure none) u c b →
      (∀ d, c = .script d → Unskipped v d) → b = none := by
    intro u c b way
    induction way with
    | top _ run => intro _; cases run; rfl
    | @done _ d e _ hd run =>
      intro whole
      simp only [hidden.look, whole d rfl d e .refl hd, Bool.false_eq_true, ↓reduceIte] at run
      split at run <;> cases run
      rfl
    | @up _ _ _ d e a _ hd _ hb _ _ ih =>
      intro whole
      refine ih fun x hx y o h => whole d rfl y o (.up (c := d) (args := a.args) ?_ h)
      rw [hb, ← hx]
  by_cases kind : ∃ e, v.decl? d = some e ∧ e.kind = .cls
  · obtain ⟨e, hd, kind⟩ := kind
    obtain ⟨b, run, h⟩ := ascend_iff (s := s) (look := hidden.look) (next := fun _ _ _ => pure ()) (top := fun _ _ => pure none)
      facts items (fun _ _ _ => ⟨_, rfl⟩) (fun _ _ _ => ⟨_, rfl⟩) (fun _ _ _ => ⟨_, rfl⟩) () (c := .script d)
      (by simp [DeclView.declared, DeclView.cls?, hd, kind]) good
    rw [way h fun x hx => by cases hx; exact whole] at run
    exact run
  · show (ascend _ _ _ ((v.fact .counts).classes + 1) () (.script d) []).run v s = _
    rw [ascend]
    simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, run_bind _ _ v s _ (run_decl s d)]
    cases hd : v.decl? d with
    | none => rfl
    | some e =>
      have other : e.kind ≠ .cls := fun h => kind ⟨e, hd, h⟩
      have first : (hidden.look (σ := St) () d e).run v s = (.ok (.done none), []) := by
        simp [hidden.look, whole d e .refl hd, other]
        rfl
      simp only [run_bind _ _ v s _ first]
      rfl

theorem hidden_eq (facts : FactsOk v) (items : ItemsOk v) (s : St) (ds : List DeclId) (good : ∀ d ∈ ds, Based v (.script d))
    (whole : ∀ d ∈ ds, Unskipped v d) :
    (hidden ds).run v s = (.ok ((v.fact .headless).map .syntax), []) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have up := hidden_up facts items s d (good d (.head _)) (whole d (.head _))
    have tail := ih (fun x m => good x (.tail _ m)) (fun x m => whole x (.tail _ m))
    rw [hidden, List.forIn_cons]
    simp only [Judge.bind, bind, run_bound, up]
    exact tail

/-- A global wins even when an enclosing class has an instance member of the same name. One of which
the project says no more than that it has the name, or whose name is disputed, ends the search
too: `global` says why, and nothing is said of the name being undeclared. -/
def Outside (v : DeclView) (s : St) (p : Site) (at_ : UInt32) (n : NameId)
    (instances : Prop) (r : Except Reason Thing × List Diag) : Prop :=
  (∀ t, (global ⟨p.piece, .node at_⟩ n).run v s = (.ok (some t), []) → r = (.ok t, [])) ∧
  (∀ why ds, (global ⟨p.piece, .node at_⟩ n).run v s = (.error why, ds) → r = (.error why, ds)) ∧
  ((global ⟨p.piece, .node at_⟩ n).run v s = (.ok none, []) → v.fact .headless = none →
    (instances → Reports r .noSelf ⟨p.piece, .node at_⟩) ∧
    (¬ instances → Reports r (.undeclared n) ⟨p.piece, .name at_⟩))

private theorem outside (facts : FactsOk v) (items : ItemsOk v) (s : St) (p : Site) (at_ : UInt32) (n : NameId)
    (good : ∀ d ∈ v.around p.decl, Based v (.script d))
    (whole : ∀ d ∈ v.around p.decl, Unskipped v d)
    (inner seen : Bool) :
    Outside v s p at_ n (seen = true) ((bare.go (here v p) at_ n inner seen []).run v s) := by
  rw [bare.go, here_site, here_around]
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    rw [run_bind _ _ v s _ ht]
    rfl
  · intro why ds stop
    show (Judge.bind _ _).run v s = _
    simp only [Judge.bind, stop]
  · intro none clear
    have clean := hidden_eq facts items s _ good whole
    rw [clear] at clean
    rw [run_bind _ _ v s _ none]
    simp only [run_bind _ _ v s _ clean, Option.map_none]
    constructor
    · intro h; rw [ite_eq_left h]; exact ⟨_, rfl⟩
    · intro h; rw [ite_eq_right h]; exact ⟨_, rfl⟩

/-! ## From one scope to the next -/

def HasMember (v : DeclView) (n : NameId) (ds : List DeclId) : Prop :=
  ∃ d ∈ ds, ∃ e m, v.decl? d = some e ∧ MemberOf v n d e m

/-- The flag carried out of the scopes matters only if all of them miss. -/
def Search (v : DeclView) (s : St) (p : Site) (at_ : UInt32) (n : NameId) (ls : List Scope)
    (instances : Prop) (r : Except Reason Thing × List Diag) : Prop :=
  (∀ f, First v n ls f → BareAnswer v s p at_ n r f) ∧
  ((∀ f, ¬ First v n ls f) → Outside v s p at_ n instances r)

variable {s : St} {p : Site} {at_ : UInt32} {l : Scope} {ls : List Scope}
    {instances : Prop} {r : Except Reason Thing × List Diag}

private theorem Search.hit {f : Found} (h : Has v n l f) (a : BareAnswer v s p at_ n r f) :
    Search v s p at_ n (l :: ls) instances r := by
  have first : First v n (l :: ls) f := first_cons.mpr (.inl h)
  exact ⟨fun _ h' => first.unique h' ▸ a, fun no => absurd first (no _)⟩

private theorem Search.skip (no : ∀ f, ¬ Has v n l f) (tail : Search v s p at_ n ls instances r) :
    Search v s p at_ n (l :: ls) instances r := by
  simpa only [Search, first_cons, no, not_false_eq_true, implies_true, true_and, false_or] using tail

private theorem bare_go (facts : FactsOk v) (items : ItemsOk v) (s : St) (p : Site) (at_ : UInt32)
    (n : NameId) (good : ∀ d ∈ v.around p.decl, Based v (.script d))
    (whole : ∀ d ∈ v.around p.decl, Unskipped v d)
    (ds : List DeclId) (sub : ds ⊆ v.around p.decl) (inner seen : Bool) :
    Search v s p at_ n (scopesIn v inner ds) (seen = true ∨ HasMember v n ds)
      ((bare.go (here v p) at_ n inner seen (levelsOf v ds)).run v s) := by
  induction ds generalizing inner seen with
  | nil =>
    refine ⟨by simp [scopesIn, First], fun _ => ?_⟩
    simpa [HasMember, levelsOf] using outside facts items s p at_ n good whole inner seen
  | cons d ds ih =>
    have tail := ih (fun _ m => sub (.tail _ m))
    rw [scopesIn, levelsOf]
    cases hd : v.decl? d with
    | none =>
      apply Search.skip
      · cases inner <;> intro f h <;> cases h <;> grind
      · simpa [HasMember, hd] using tail inner seen
    | some e =>
      obtain ⟨x, other, run, spec⟩ := levelOf_iff facts items s p n inner hd (good d (sub (.head _)))
      dsimp only
      rw [bare.go, here_site]
      simp only [run_bind _ _ v s _ run]
      cases x with
      | some f =>
        cases f with
        | inl m =>
          apply Search.hit spec
          simp only [BareAnswer]
          split
          · next haveSelf =>
            rw [ite_eq_right (by grind)]
            cases m with
            | host => rfl
            | script x o args =>
              exact Member.use_iff facts items s p at_ n args good
                (Has.above facts (by cases inner <;> exact good d (sub (.head _))) spec) (Has.decl spec)
          · next lack =>
            rw [ite_eq_left (by simpa using lack)]
            exact ⟨_, rfl⟩
        | inr a => exact Search.hit spec rfl
      | none =>
        obtain ⟨no, other_iff⟩ := spec
        apply Search.skip no
        have owner : (e.kind == .cls || e.kind == .struct_) = (e.kind matches .cls | .struct_) := by
          cases e.kind <;> rfl
        have instances : (seen = true ∨ HasMember v n (d :: ds)) ↔
            ((seen || other) = true ∨ HasMember v n ds) := by
          simp [HasMember, hd, other_iff, or_assoc]
        rw [instances]
        simp only [Option.any, owner]
        exact tail _ _

/-! ## A name in the number of an enum case -/

def LaterCase (v : DeclView) (d : DeclId) (n : NameId) : Prop :=
  ∃ e t, v.decl? d = some e ∧ e.kind = .case ∧ e.parent = some t ∧
    (∀ m ∈ v.casesBefore d, isNamed v n m = false) ∧ ∃ m ∈ v.fact (.members t), isNamed v n m = true

private theorem case_answer (facts : FactsOk v) (s : St) (p : Site) (at_ : UInt32) (n : NameId)
    {t m : DeclId} (hd : v.decl? p.decl = some e) (kind : e.kind = .case) (ht : e.parent = some t)
    (earlier : (v.casesBefore p.decl).find? (isNamed v n) = some m) :
    Search v s p at_ n (.cases p.decl :: ls) instances (.ok (.decl m ((v.scopeIds m).map .param)), []) := by
  have mem := List.mem_of_find?_eq_some earlier
  have before : v.casesBefore p.decl = (v.fact (.members t)).takeWhile (· != p.decl) := by
    cases e; cases kind; cases ht
    simp [DeclView.casesBefore, hd]
  rw [before] at mem
  obtain ⟨o, ho, parent⟩ := (facts.members t m).mp (List.takeWhile_subset _ mem)
  obtain ⟨file, _, a, ha, ka⟩ := facts.parent _ _ _ hd ht
  obtain ⟨file', _, a', ha', ko⟩ := facts.parent _ _ _ ho parent
  rw [ha] at ha'
  cases ha'
  have enum : a.kind = .enum_ := by
    rw [kind] at ka
    cases h : a.kind <;> simp [h, Front.DeclKind.inside] at ka ⊢
  have km : o.kind = .case := by
    rw [enum] at ko
    cases h : o.kind <;> simp [h, Front.DeclKind.inside] at ko ⊢
  have access : MayUse v p m := .file (file'.symm.trans file)
  apply Search.hit (Has.case earlier ho)
  simp [BareAnswer, Member.static, km, access, thingOf]
  rfl

/-- **What the check of a body finds for a name alone**, with the place worked out once. The case check precedes the search
through the enclosing declarations. -/
theorem bare_iff (facts : FactsOk v) (items : ItemsOk v) (s : St) (p : Site) (at_ : UInt32)
    (n : NameId) (good : ∀ d ∈ v.around p.decl, Based v (.script d))
    (whole : ∀ d ∈ v.around p.decl, Unskipped v d)
    (hp : (v.decl? p.decl).isSome = true) :
    (LaterCase v p.decl n → Reports ((bare (here v p) at_ n).run v s) (.laterCase n) ⟨p.piece, .name at_⟩) ∧
    (¬ LaterCase v p.decl n → Search v s p at_ n (scopes v p) (HasMember v n (v.around p.decl))
      ((bare (here v p) at_ n).run v s)) := by
  have rest := bare_go facts items s p at_ n good whole (v.around p.decl) (List.Subset.refl _) true false
  simp only [Bool.false_eq_true, false_or] at rest
  obtain ⟨e, hd⟩ := Option.isSome_iff_exists.mp hp
  unfold bare
  rw [here_site, here_levels]
  by_cases kind : e.kind = .case
  · rw [ite_eq_left (show (here v p).isCase = true by simp [here, hd, kind])]
    obtain ⟨t, ht⟩ : ∃ t, e.parent = some t := by
      cases h : e.parent with
      | none => have := facts.top _ _ hd h; grind
      | some t => exact ⟨t, rfl⟩
    have later : LaterCase v p.decl n ↔
        (v.casesBefore p.decl).find? (isNamed v n) = none ∧
        ((v.fact (.members t)).find? (isNamed v n)).isSome = true := by
      simp [LaterCase, hd, kind, ht, List.find?_eq_none, List.find?_isSome]
    have run : (caseBefore p.decl n).run v s = (.ok
        (match (v.casesBefore p.decl).find? (isNamed v n) with
        | some m => some (.ok m)
        | none => ((v.fact (.members t)).find? (isNamed v n)).map .error), []) := by
      cases e; cases kind; cases ht
      simp only [caseBefore, ofFacts, hd]
      rfl
    simp only [run_bind _ _ v s _ run, later, scopes, hd, Option.any, kind, beq_self_eq_true,
      ↓reduceIte, List.cons_append, List.nil_append]
    cases earlier : (v.casesBefore p.decl).find? (isNamed v n) with
    | some m =>
      exact ⟨by simp, fun _ => case_answer facts s p at_ n hd kind ht earlier⟩
    | none =>
      cases named : (v.fact (.members t)).find? (isNamed v n) with
      | some m => exact ⟨fun _ => ⟨_, rfl⟩, by simp⟩
      | none =>
        refine ⟨by simp, fun _ => Search.skip ?_ rest⟩
        intro f h
        cases h with
        | case eq => rw [earlier] at eq; cases eq
  · rw [ite_eq_right (show ¬ (here v p).isCase = true by simp [here, hd, kind]), run_bind _ _ v s none rfl]
    simp [LaterCase, scopes, hd, kind]
    exact rest

end Check
