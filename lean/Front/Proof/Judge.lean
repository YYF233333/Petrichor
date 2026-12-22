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
  items i := by
    cases i with
    | cls d =>
      by_cases h : d = broken
      · subst h; exact .inl (by decide +kernel)
      · exact .inr (by simp [mended, h])
    | body b => exact ⟨fun _ m => m, fun h => h, fun _ m => m, fun _ m => m, fun c m => ⟨c, m, rfl, rfl, fun _ m => m⟩⟩
    | required d => exact fun _ m => m
    | _ => exact .inr rfl

/-- It reports a second error, which is none once the first is corrected. -/
theorem naive_not_quiet : ¬ Quiet naive := by
  intro h
  obtain ⟨e, m, _⟩ := h legal mended mends wrongClass (by decide +kernel)
  have : naive mended = [] := by decide +kernel
  simp [this] at m

theorem careful_quiet : Quiet fun v => (careful.run v fun _ => .ok ()).2 :=
  careful.is_quiet _ fun _ _ _ => Info.refl _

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
