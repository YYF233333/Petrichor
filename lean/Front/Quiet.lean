import Front.Judge

/-
The non-cascading property for judgements over a fixed set of declarations.
A missing input can withhold a report without creating a new one.

A judgement asks for answers: of items, and of the parts of the code that it is
about. Some of them are not there, because an error stands in their way.

- A judgement that needs one of those has no result either. It reports nothing
  and passes the reason on, of the first answer that it lacks. So one mistake
  gives one error, however much rests on it.
- A judgement that does not need it goes on. `a == b` is a `bool` whatever `b`
  is, a call of a declared function has its result whatever is wrong with an
  argument, and the statements after a wrong one are checked as ever.
- So a judgement may ask only for what decides it, as for the order of work
  (`Front.Solve`), and what it does with an answer that is not there is the same
  for all of them: `Run.given`.

Then whatever it reports, it reports too once the error is repaired, however that
is done (`given_mono`): it never read anything that the repair changes. And its
reason is always that of an answer it asked for (`given_error`).

`reports_quiet` proves this for independent queries of firm items. Stateful body checks do not require this proof.

What follows for the cases that are not a missing answer:

- **Flow.** Behind a gap (`Out.Code.gap`) control goes on, and everything the
  gap could have done may have happened: every local in scope counts as
  assigned. Whether control gets there at all is not known, so nothing is
  reported that rests on it: no missing `return`, no local unassigned at the end.
- **Locals.** A local whose initial value or written type has an error is
  declared, and assigned, with a type that is not known. Reading it asks for
  that type.
- **Names.** Where the parser skipped something in a scope, a declaration may be
  missing. A name that is not found then has the reason `Reason.syntax`. The same holds for
  a class of which an answer says `fault` (`Front.Header`), since what stands
  there in place of its base has fewer members.
- **Members.** Whether two types exclude each other rests on their members. One
  that has an error is there with its name and its `pub`, and agrees with every
  other (`MemberKind.unknown`, `Front.mayMeet`).
- **Inference.** A source without a type says nothing, so a group with such a
  source (§3.2.3) has no common type and no conflict: with that source a
  `Variant`, two others that exclude each other would fit.
- **Bodies.** A body with an error has a summary that makes no error elsewhere
  (`Summary.le`), so others go on without a reason to stop.
- **Warnings.** The same rule. An ignored warning that did not come up is
  reported as unused only where nothing in its reach has an error.
-/

namespace Front

variable {Q : Type} {A : Q → Type} {R : Type}

/-- The result of a judgement on the answers there are, or the reason why the
first one that it lacks is not there. -/
def Run.given {α : Type} (s : (q : Q) → Except R (A q)) : Run Q A α → Except R α
  | .done a => .ok a
  | .ask q k =>
    match s q with
    | .ok a => (k a).given s
    | .error r => .error r

/-- Only what `p` allows is ever asked. -/
def Run.only {α : Type} (p : Q → Bool) : Run Q A α → Prop
  | .done _ => True
  | .ask q k => p q = true ∧ ∀ a, (k a).only p

theorem Run.given_mono {α : Type} {s t : (q : Q) → Except R (A q)} {p : Q → Bool}
    (h : ∀ q a, p q = true → s q = .ok a → t q = .ok a) {r : Run Q A α} (o : r.only p) {a : α}
    (d : r.given s = .ok a) : r.given t = .ok a := by
  induction r with
  | done b => exact d
  | ask q k ih =>
    simp only [Run.given] at d ⊢
    cases e : s q with
    | error x => simp [e] at d
    | ok b => simp only [e, h q b o.1 e] at d ⊢; exact ih b (o.2 b) d

theorem Run.given_error {α : Type} {s : (q : Q) → Except R (A q)} {r : Run Q A α} {x : R}
    (d : r.given s = .error x) : ∃ q, s q = .error x := by
  induction r with
  | done b => simp [Run.given] at d
  | ask q k ih =>
    simp only [Run.given] at d
    cases e : s q with
    | error y => simp only [e, Except.error.injEq] at d; exact ⟨q, d ▸ e⟩
    | ok b => simp only [e] at d; exact ih b d

/-! ## Repairs -/

/-- `t` could be the summary of a body once its errors are repaired, if `s` was
given for it with them. -/
def Summary.le (s t : Summary) : Prop :=
  (∀ d ∈ t.assigns, d ∈ s.assigns) ∧ (t.superInit = true → s.superInit = true) ∧
  (∀ d ∈ s.reads, d ∈ t.reads) ∧ (∀ l ∈ s.loads, l ∈ t.loads) ∧
  ∀ c ∈ s.creations, ∃ c' ∈ t.creations, c'.node = c.node ∧ c'.cls = c.cls ∧ ∀ d ∈ c'.given, d ∈ c.given

/-- `b` could be the answer in place of `a` once errors are repaired. Of `legal`
this says nothing: it demands things of types, and where one of these has an
error, a yes can turn into a no (`DeclView.partTy`). -/
def Item.repaired : (i : Item) → i.Ans → i.Ans → Prop
  | .body _, a, b => Summary.le a b
  | .legal _, _, _ => True
  | .required _, a, b => ∀ d ∈ a, d ∈ b
  | i, a, b => i.failed a = true ∨ a = b

/-- A header without a fault stands below others without one: the calls pass on
the faults of the headers that theirs names (`solveCls_upwards`,
`solveIface_upwards`). So whether anything above a class is only a substitute
shows at the class itself. -/
structure DeclView.Upwards (v : DeclView) : Prop where
  cls : ∀ c, (v.item (.cls c)).fault = false →
    v.classFault (v.item (.cls c)).says.base.cls = [] ∧ v.ifacesFault (v.item (.cls c)).says.implements = []
  iface : ∀ i, (v.item (.iface i)).fault = false → v.ifacesFault (v.item (.iface i)).says.parents = []
  /-- No class of the host extends one of this language (`FactsOk.hostUp`,
  `FactsOk.hostScript`). -/
  host : ∀ c e b, v.fact (.hostClass c) = some e → e.base = some b → v.classFault b = []

/-- The answers `w` after errors have been repaired in the declarations that `v`
speaks of. Nothing is said of how: an answer that had failed can be any. The
declarations and their names are the same. A repair that adds or renames one is
not of this kind, and a name that is missing has its own rule above. -/
structure DeclView.Mends (v w : DeclView) : Prop where
  facts : v.fact = w.fact
  above : v.Upwards
  /-- Both are answers of the front end (`Front.hier_shaped`). -/
  shaped : Types.Shaped v.hier ∧ Types.Shaped w.hier
  items : ∀ i : Item, i.repaired (v.item i) (w.item i)

theorem DeclView.solveCls_upwards (v : DeclView) (c : Types.DeclId) (xs : List Written)
    (f : (v.solveCls c xs).1.fault = false) :
    v.classFault (v.solveCls c xs).1.says.base.cls = [] ∧ v.ifacesFault (v.solveCls c xs).1.says.implements = [] := by
  unfold DeclView.solveCls at f ⊢
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff, List.append_eq_nil_iff] at f
  refine ⟨?_, f.2.2⟩
  have f := f.2.1
  split at f
  · cases f
  · exact f

theorem DeclView.solveIface_upwards (v : DeclView) (i : Types.DeclId) (xs : List Written)
    (f : (v.solveIface i xs).1.fault = false) : v.ifacesFault (v.solveIface i xs).1.says.parents = [] := by
  unfold DeclView.solveIface at f ⊢
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff] at f
  exact f.2

end Front

namespace Out
open Front (DeclView Item Run)

/-- The non-cascading property. A report made with an error elsewhere is also
made without it, for repairs that satisfy `DeclView.Mends`. Types and names in the report may
differ. -/
def Quiet (call : DeclView → List Diag) : Prop :=
  ∀ v w, v.Mends w → ∀ d ∈ call v, ∃ e ∈ call w, e.key = d.key

/-- The items whose successful answers a repair preserves. -/
def firm (i : Item) : Bool := !(i matches .body _ | .required _ | .legal _)

/-- What `f` gives rests on the items `reads` alone: if none of them has failed,
no repair elsewhere changes it. They may follow from their own answers, as on the
way through the fields of a struct. -/
structure ReadsOnly {α : Type} (reads : DeclView → List Item) (f : DeclView → α) : Prop where
  firm : ∀ v, ∀ i ∈ reads v, firm i = true
  same : ∀ {v w}, v.Mends w → (∀ i ∈ reads v, i.failed (v.item i) = false) → reads v = reads w ∧ f v = f w

/-- What a list of judgements reports. One without a result reports nothing. -/
def reports (js : List (Run Item Item.Ans (List Diag))) (v : DeclView) : List Diag :=
  js.flatMap fun j => match j.given v.answers with | .ok ds => ds | .error _ => []

theorem answers_mono {v w : DeclView} (h : v.Mends w) (i : Item) (a : i.Ans) (f : firm i = true)
    (e : v.answers i = .ok a) : w.answers i = .ok a := by
  have r := h.items i
  simp only [DeclView.answers] at e ⊢
  split at e
  · cases e
  · rename_i ok
    cases e
    have same : v.item i = w.item i := by
      cases i <;> simp_all [Front.Item.repaired, firm]
    rw [← same]
    simp [ok]

/-- A call made of judgements meets it, without a look at what they judge. -/
theorem reports_quiet {js : List (Run Item Item.Ans (List Diag))} (o : ∀ j ∈ js, j.only firm) :
    Quiet (reports js) := by
  intro v w h d m
  simp only [reports, List.mem_flatMap] at m ⊢
  obtain ⟨j, hj, m⟩ := m
  refine ⟨d, ⟨j, hj, ?_⟩, rfl⟩
  cases e : j.given v.answers with
  | error x => simp [e] at m
  | ok ds =>
    rw [Run.given_mono (answers_mono h) (o j hj) e]
    simpa [e] using m

/-- A judgement without a result names an item whose answer failed. -/
theorem reports_reason {v : DeclView} {j : Run Item Item.Ans (List Diag)} {x : Reason}
    (e : j.given v.answers = .error x) : ∃ i, x = .item i ∧ i.failed (v.item i) = true := by
  obtain ⟨i, h⟩ := Run.given_error e
  simp only [DeclView.answers] at h
  split at h
  · exact ⟨i, by cases h; rfl, by assumption⟩
  · cases h

end Out
