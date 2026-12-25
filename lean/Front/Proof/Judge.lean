import Front.Judge
import Front.OutSample
import Front.Proof.Reads
import Front.Proof.Sample

namespace Out.Trial
open Types
open Front (DeclView Item)
open Front.Sample (legal broken nameOf)

/-! ## `Broken` as a `Node`

`class Broken extends Nowhere` has an error at `Nowhere`. The view has `Object`
above it. If `Nowhere` was a misspelled `Node`, a `Broken` can go where a `Node`
is wanted. -/

def place : Place := ⟨.body code, .node 0⟩
where code : Front.BodyId := ⟨Front.Sample.dGet, .func⟩

def brokenTy : Ty := .cls (.script broken) []
def nodeTy : Ty := .cls (.engine (nameOf "Node")) []

def wrongClass : Diag := ⟨.notType none, .code place, []⟩

/-- A check that a `Broken` is a `Node`, on the answer as it stands. -/
def naive (v : DeclView) : List Diag :=
  if sub v.hier [] brokenTy nodeTy then [] else [wrongClass]

/-- The same, with the headers that the answer rests on. -/
def careful : Judge Unit Unit := do
  if ← Judge.rests (Front.orderReads [] brokenTy nodeTy) (fun v => sub v.hier [] brokenTy nodeTy) then
    pure ()
  else Judge.refuse (.notType none) place

/-- The view once `Nowhere` has been corrected. -/
def mended : DeclView :=
  { legal with item := fun
      | .cls d => if d = broken then Front.Sample.links (Front.Sample.app (Front.Sample.engine "Node")) 2
          else legal.item (.cls d)
      | i => legal.item i }

/-! The repaired view is one of the front end too: only the class differs, and
nothing extends that. -/

theorem env_mended (d : DeclId) : mended.env d = legal.env d := by
  unfold DeclView.env
  rw [Front.around_same (v := mended) (w := legal) rfl]
  rfl

theorem to_mended {Δ : Env} {t : Ty} (s : ShapedTy legal.hier Δ t) : ShapedTy mended.hier Δ t :=
  Front.shape_same (v := legal) (w := mended) rfl s

theorem free_mended {d : DeclId} (k : legal.free d) : mended.free d := by
  unfold DeclView.free at k ⊢
  rw [Front.around_same (v := mended) (w := legal) rfl]
  exact k

theorem top_mended {c : ClassRef} (k : legal.topClass c) : mended.topClass c := by
  refine ⟨?_, fun d e s => free_mended (k.2 d e s)⟩
  have o := k.1
  unfold DeclView.declared at o ⊢
  cases c with
  | engine n => exact o
  | script d =>
    simp only [DeclView.cls?, show mended.decl? d = legal.decl? d from rfl] at o ⊢
    cases x : legal.decl? d with
    | none => rw [x] at o; exact o
    | some e =>
      rw [x] at o
      simp only at o ⊢
      split at o
      · simp only [*, ite_true, Option.isSome_some]
      · cases o

theorem iface_mended (i : DeclId) : mended.iface? i = legal.iface? i := by
  simp only [DeclView.iface?, env_mended]
  rfl

/-- But for `Broken`, a class has the entry it had. -/
theorem cls_mended {c : ClassRef} (n : c ≠ .script broken) : mended.cls? c = legal.cls? c := by
  cases c with
  | engine n => rfl
  | script d =>
    have : mended.item (.cls d) = legal.item (.cls d) := by
      have : d ≠ broken := fun e => n (by rw [e])
      simp [mended, this]
    simp only [DeclView.cls?, env_mended, this]
    rfl

theorem mended_facts : Front.FactsOk mended := Front.Sample.facts_checked rfl (by decide +kernel)

theorem mended_items : Front.ItemsOk mended where
  names i s := by
    have k := Front.Sample.items_ok.names i s
    cases i with
    | alias a u =>
      cases x : legal.item (.alias a u) with
      | named n =>
        rw [x] at k
        show (Item.alias a u).Ok mended (legal.item (.alias a u))
        rw [x]
        cases n with
        | type t => show ShapedTy _ (mended.env a) t; rw [env_mended]; exact to_mended k
        | decl d outer =>
          refine ⟨k.1, by rw [env_mended]; exact k.2.1, fun x m => ?_⟩
          rw [env_mended]; exact to_mended (k.2.2 x m)
        | _ => trivial
      | _ => show (Item.alias a u).Ok mended (legal.item (.alias a u)); rw [x]; trivial
    | base c =>
      show (Item.base c).Ok mended (legal.item (.base c))
      cases x : legal.item (.base c) with
      | none => trivial
      | some b =>
        rw [x] at k
        exact ⟨env_mended c ▸ to_mended k.1, k.2⟩
    | _ => first | trivial | (simp [DeclView.stratum] at s; done) | (simp only [DeclView.stratum] at s; split at s <;> simp at s)
  params d b m u n := by
    rw [env_mended]; exact to_mended (Front.Sample.items_ok.params d b m u n)
  cls d e h k := by
    have old := Front.Sample.items_ok.cls d e h k
    by_cases b : d = broken
    · subst b
      have new : mended.item (.cls broken) =
          Front.Sample.links (Front.Sample.app (Front.Sample.engine "Node")) 2 := by decide +kernel
      rw [new]
      refine ⟨⟨?_, fun d e => ?_⟩, fun i m => ?_, { base := some (Front.Sample.app (Front.Sample.engine "Object")), depth := 1 }, ?_, ?_⟩
      · rw [env_mended]
        exact to_mended ((shapedTy_iff ..).mp (by decide +kernel))
      · cases e
      · cases m
      · decide +kernel
      · decide +kernel
    · have same : mended.item (.cls d) = legal.item (.cls d) := by simp [mended, b]
      rw [same]
      obtain ⟨⟨o₁, o₂⟩, o₃, x, o₄, o₅⟩ := old
      refine ⟨⟨env_mended d ▸ to_mended o₁, o₂⟩, fun i m => ?_, x, ?_, o₅⟩
      · obtain ⟨p, y, q, l⟩ := o₃ i m
        exact ⟨env_mended d ▸ to_mended p, y, iface_mended _ ▸ q, l⟩
      · rw [cls_mended]
        · exact o₄
        · have all : ∀ x ∈ Front.Sample.classes, x.2.says.base.cls ≠ .script broken := by decide +kernel
          show ((Front.Sample.classes.lookup d).getD ⟨default, true⟩).says.base.cls ≠ _
          cases l : Front.Sample.classes.lookup d with
          | none => simp only [Option.getD_none]; decide +kernel
          | some y => exact all _ (Front.Sample.mem_of_lookup l)
  iface _ _ _ _ _ m := nomatch m
  types d p := by
    have k := Front.Sample.items_ok.types d p
    show (Item.type d p).Ok mended (legal.item (.type d p))
    cases x : legal.item (.type d p) with
    | none => trivial
    | some t => rw [x] at k; exact k.imp id fun k => env_mended d ▸ to_mended k

theorem classes_above : (Front.Sample.classes.all fun (_, h) => h.fault ||
    ((legal.classFault h.says.base.cls).isEmpty && (legal.ifacesFault h.says.implements).isEmpty)) = true := by
  decide +kernel

theorem mends : legal.Mends mended where
  facts := rfl
  above :=
    { cls := fun c f => by
        have e : legal.item (.cls c) = (Front.Sample.classes.lookup c).getD ⟨default, true⟩ := rfl
        cases k : Front.Sample.classes.lookup c with
        | none => rw [e, k] at f; cases f
        | some h =>
          rw [e, k] at f ⊢
          have := List.all_eq_true.mp classes_above _ (Front.Sample.mem_of_lookup k)
          simp only [Option.getD_some] at f ⊢
          simpa [f] using this
      iface := fun _ _ => rfl
      host := Front.Sample.facts_ok.host_above }
  shaped := ⟨Front.Sample.shaped, Front.hier_shaped mended mended_facts mended_items⟩
  items i := by
    cases i with
    | cls d =>
      by_cases h : d = broken
      · subst h; exact .inl (by decide +kernel)
      · exact .inr (by simp [mended, h])
    | body b => exact ⟨fun _ m => m, fun h => h, fun _ m => m, fun _ m => m, fun c m => ⟨c, m, rfl, rfl, fun _ m => m⟩⟩
    | required d => exact fun _ m => m
    | legal d => trivial
    | _ => exact .inr rfl

/-- It reports a second error, which is none once the first is corrected. -/
theorem naive_not_quiet : ¬ Quiet naive := by
  intro h
  obtain ⟨e, m, _⟩ := h legal mended mends wrongClass (by decide +kernel)
  have : naive mended = [] := by decide +kernel
  simp [this] at m

#guard (careful.run legal ()).2 = []
#guard (careful.run mended ()).2 = []

/-- That a type is ordered and can be built, as `sort` and `S()` demand it. -/
def demands (t : Ty) : Judge Unit Unit := do
  Judge.demand (Front.mayHave [] .ord t) (.lacks t .ord) place
  Judge.demand (Front.mayBuild [] (fun _ => true) t) (.lacks t .finite) place

#guard ((demands (.struct_ Front.Sample.s [])).run legal ()).2 = []
#guard ((demands nodeTy).run legal ()).2.map (·.issue) = [.lacks nodeTy .ord]

/-! ## Two types of objects -/

section
open Front.Sample (base child d broken main app)

private def obj (d : DeclId) : Ty := .cls (.script d) []

/-- `[T: A & B]` -/
private def below (a b : DeclId) : Env := [⟨⟨main, 0⟩, { uppers := [.cls (app (.script a)), .cls (app (.script b))] }⟩]

#guard Front.meetOpen [] (obj d) (obj base) legal
#guard Front.mayMeet [] (obj d) (obj base) legal
#guard !Front.mayMeet [] (obj child) (obj base) legal
-- Nothing is said of `Broken`, whose base is not found.
#guard !Front.meetOpen [] (obj broken) (obj base) legal
#guard legal.known [] (.prop (obj d) none) matches .prop ..
#guard legal.known [] (.prop (obj broken) none) matches .unknown
-- `D extends Base`, but no object is a `Base` and a `Child`, so inside
-- `func f[T: Base & Child](x: T)` nothing is said of `x is D`.
#guard Front.meetOpen (below base d) (.param ⟨main, 0⟩) (obj d) legal
#guard !Front.meetOpen (below base child) (.param ⟨main, 0⟩) (obj d) legal

end

end Out.Trial
