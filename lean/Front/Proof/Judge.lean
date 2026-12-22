import Front.Judge
import Front.OutSample
import Front.Proof.Reads
import Front.Proof.Sample

/-
The form of `Front.Judge`, tried on the points where a checker could stop being
quiet:

- a relation between types that is used as it is makes a second error
  (`naive_not_quiet`), and with the headers that it rests on it does not
  (`careful_quiet`);
- a demand on a type may go through fields that have an error (`demands`);
- whether two types exclude each other is asked only where no error could be the
  reason;
- a checker of a small language with locals and branches is quiet as it is
  written (`check_quiet`).
-/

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

def wrongClass : Diag := ⟨.notType, .code place, []⟩

/-- A check that a `Broken` is a `Node`, on the answer as it stands. -/
def naive (v : DeclView) : List Diag :=
  if sub v.hier [] brokenTy nodeTy then [] else [wrongClass]

/-- The same, with the headers that the answer rests on. -/
def careful : Move (Table Unit Unit) :=
  .write (do
    if ← Judge.rests _ _ (Front.sub_reads [] brokenTy nodeTy) then pure () else Judge.refuse (α := Unit) .notType place)
    (fun _ s => s) (fun _ l => l)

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

theorem mended_facts : Front.FactsOk mended :=
  let ok := Front.Sample.facts_ok
  { fixed := ok.fixed, positional := ok.positional, texts := ok.texts, parent := ok.parent, top := ok.top
    generic := ok.generic, members := ok.members, named := ok.named, order := ok.order, payload := ok.payload
    hostUp := ok.hostUp, hostRoot := ok.hostRoot, hostEngine := ok.hostEngine, hostScript := ok.hostScript
    object := ok.object, core := ok.core
    global := fun n g m => by
      have k := ok.global n g m
      cases g with
      | decl d => exact ⟨k.1, free_mended k.2⟩
      | autoload c => cases c with | none => trivial | some c => exact top_mended k
      | host c => exact top_mended k
      | enum_ b => exact k
      | const t _ => exact to_mended k
      | utility f => exact fun t m => to_mended (k t m)
    hostMember := fun n m o x e => by
      have k := ok.hostMember n m o x e
      exact ⟨fun t m => to_mended (k.1 t m), k.2⟩
    resource := fun w p c k => top_mended (ok.resource w p c k)
    conversionError := ⟨nameOf "message", Front.Sample.message, by decide +kernel, by decide +kernel, by decide +kernel⟩
    cancelReason := ⟨nameOf "REQUESTED", nameOf "OWNER_FREED", nameOf "AWAITED_FREED", by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
    classes := ok.classes, datas := ok.datas }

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
        exact to_mended (Front.Sample.shaped_of _ (by decide +kernel))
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

theorem careful_quiet : Quiet fun v => (careful.run v fun _ => .ok ()).2 :=
  careful.is_quiet _ fun _ _ _ => Info.refl _

/-- That a type is ordered and can be built, as `sort` and `S()` demand it. -/
def demands (t : Ty) : Move (Table Unit Unit) :=
  .write (do
    Judge.demand (Front.mayHave [] .ord t) Front.mayHave_no (.lacks t .ord) place
    Judge.demand (Front.mayBuild [] (fun _ => true) t) Front.mayBuild_no (.lacks t .finite) place)
    (fun _ s => s) (fun _ l => l)

#guard ((demands (.struct_ Front.Sample.s [])).run legal fun _ => .ok ()).2 = []
#guard ((demands nodeTy).run legal fun _ => .ok ()).2.map (·.issue) = [.lacks nodeTy .ord]

/-! ## Two types of objects

`canMeet` has no definition yet (`lean/Types/Dec/Meet.lean`), so what is tried
here is when it is asked. -/

section
open Front.Sample (base child d broken main app)

private def obj (d : DeclId) : Ty := .cls (.script d) []

/-- `[T: A & B]` -/
private def below (a b : DeclId) : Env := [⟨⟨main, 0⟩, { uppers := [.cls (app (.script a)), .cls (app (.script b))] }⟩]

#guard Front.meetOpen [] (obj d) (obj base) legal
-- Nothing is said of `Broken`, whose base is not found.
#guard !Front.meetOpen [] (obj broken) (obj base) legal
#guard legal.known [] (.prop (obj d) none) matches .prop ..
#guard legal.known [] (.prop (obj broken) none) matches .unknown
-- `D extends Base`, but no object is a `Base` and a `Child`, so inside
-- `func f[T: Base & Child](x: T)` nothing is said of `x is D`.
#guard Front.meetOpen (below base d) (.param ⟨main, 0⟩) (obj d) legal
#guard !Front.meetOpen (below base child) (.param ⟨main, 0⟩) (obj d) legal

end

/-! ## A small language with state -/

inductive Toy where
  /-- `var x := d`, where `d` is a member. -/
  | var (x : Nat) (d : DeclId)
  /-- `x` is used at the node `at_` as a `want`. -/
  | use (at_ : UInt32) (x : Nat) (want : Ty)
  | both (a b : Toy)
  | branch (a b : Toy)

abbrev Locals := Table Nat Ty

/-- After two branches a local has the type that both left it with. -/
def join (s t : Locals) : Locals := fun x =>
  match s x, t x with
  | .ok a, .ok b => if a = b then .ok a else .error (.here place)
  | .error r, _ | _, .error r => .error r

theorem join_mono {a b c d : Locals} (h : Info.le a c) (k : Info.le b d) : Info.le (join a b) (join c d) := by
  intro x t e
  simp only [join] at e ⊢
  split at e
  · rename_i ha hb
    rw [h x _ ha, k x _ hb]; exact e
  · cases e
  · cases e

def check : Toy → Move Locals
  | .var x d =>
    .write (do
      match ← Judge.item (.type d .value) with
      | some t => return t.ty
      | none => Judge.stop (.item (.type d .value)))
      (fun t s y => if y = x then t else s y)
      (by
        intro t u s s' h l y a e
        by_cases c : y = x
        · simp only [c, ite_true] at e ⊢; exact h a e
        · simp only [c, ite_false] at e ⊢; exact l y a e)
  | .use at_ x want =>
    .write (do
      let t ← Judge.look (· x) fun l e => l x _ e
      if t = want then pure () else Judge.refuse (α := Unit) (.mismatch t want) ⟨.body place.code, .node at_⟩)
      (fun _ s => s) (fun _ l => l)
  | .both a b => (check a).andThen (check b)
  | .branch a b => (check a).fork (check b) join join_mono

/-- Nothing about the checks had to be shown but how the state is written, read
and joined. -/
theorem check_quiet (s : Toy) (start : Locals) : Quiet fun v => ((check s).run v start).2 :=
  (check s).is_quiet _ fun _ _ _ => Info.refl _

end Out.Trial
