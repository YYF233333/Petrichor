import Front.Judge
import Front.OutSample
import Front.Proof.Hier

/-
The form of `Front.Judge`, tried on the points where a checker could stop being
quiet:

- a function of `DeclView.hier` that is used as it is makes a second error
  (`naive_not_quiet`), and with the items that it reads it does not
  (`nearest_reads`, `careful_quiet`);
- a checker of a small language with locals and branches is quiet as it is
  written (`check_quiet`).
-/

namespace Out.Trial
open Types
open Front (DeclView Item nativeBase nativeFrom)
open Front.Sample (legal broken nameOf)

/-! ## A relation of the declarations -/

/-- The class above `d`. -/
def up (v : DeclView) (d : DeclId) : Option ClassApp := (v.hier.cls? (.script d)).bind (·.base)

/-- The items of the class `c` and of those above it, up to the first class of
the engine. -/
def chain (v : DeclView) : Nat → ClassRef → List Item
  | 0, _ | _, .engine _ => []
  | k + 1, .script d =>
    (if (v.decl? d).isSome then [.cls d] else []) ++ (up v d).elim [] fun b => chain v k b.cls

def depthOf (v : DeclView) (d : DeclId) : Nat := (v.item (.cls d)).says.depth

/-- The nearest engine class of `d`, by its depth. -/
def nearest (d : DeclId) (v : DeclView) : NameId := nativeFrom v.hier (depthOf v d) (.script d)

def nearestReads (d : DeclId) (v : DeclView) : List Item := .cls d :: chain v (depthOf v d) (.script d)

theorem up_same {v w : DeclView} (f : v.fact = w.fact) (d : DeclId)
    (h : (v.decl? d).isSome = true → v.item (.cls d) = w.item (.cls d)) : up v d = up w d := by
  have fd : w.decl? d = v.decl? d := by simp [DeclView.decl?, f]
  simp only [up, DeclView.hier, DeclView.cls?, fd]
  cases e : v.decl? d with
  | none => simp [f]
  | some x =>
    have := h (by simp [e])
    simp only [this]
    split <;> rfl

theorem chain_same {v w : DeclView} (f : v.fact = w.fact) :
    ∀ k c, (∀ i ∈ chain v k c, v.item i = w.item i) →
      chain v k c = chain w k c ∧ nativeFrom v.hier k c = nativeFrom w.hier k c
  | 0, .engine _, _ | _ + 1, .engine _, _ => by simp [chain, nativeFrom]
  | 0, .script _, _ => by simp [chain, nativeFrom, DeclView.hier, DeclView.name, f]
  | k + 1, .script d, h => by
    have fd : w.decl? d = v.decl? d := by simp [DeclView.decl?, f]
    have u : up v d = up w d := up_same f d fun s => h _ (by simp [chain, s])
    have ih : ∀ b, up v d = some b → _ := fun b e =>
      chain_same f k b.cls fun i m => h i (by simp only [chain, e]; exact List.mem_append_right _ m)
    simp only [chain, nativeFrom, fd]
    simp only [show ∀ x : DeclView, (x.hier.cls? (.script d)).bind (·.base) = up x d from fun _ => rfl, ← u]
    cases e : up v d with
    | none => simp [DeclView.hier, DeclView.name, f]
    | some b => simp [ih b e]

theorem chain_firm (v : DeclView) : ∀ k c, ∀ i ∈ chain v k c, firm i = true
  | 0, _, _, h => by simp [chain] at h
  | _ + 1, .engine _, _, h => by simp [chain] at h
  | k + 1, .script d, i, h => by
    simp only [chain, List.mem_append] at h
    rcases h with h | h
    · split at h
      · cases List.mem_singleton.mp h; rfl
      · cases h
    · cases e : up v d with
      | none => simp [e] at h
      | some b => exact chain_firm v k b.cls i (by simpa [e] using h)

theorem nearest_reads (d : DeclId) : ReadsOnly (nearestReads d) (nearest d) where
  firm v i m := by
    rcases List.mem_cons.mp m with rfl | m
    · rfl
    · exact chain_firm v _ _ i m
  same v w f h := by
    have c := h _ (.head _)
    have dep : depthOf v d = depthOf w d := by simp [depthOf, c]
    have := chain_same f (depthOf v d) (.script d) fun i m => h i (.tail _ m)
    exact ⟨by simp only [nearestReads]; rw [this.1, dep], by simp only [nearest]; rw [this.2, dep]⟩

/-! ## `Broken` as a `Node`

`class Broken extends Nowhere` has an error at `Nowhere`. The view has `Object`
above it. If `Nowhere` was a misspelled `Node`, a `Broken` can go where a `Node`
is wanted. -/

def place : Place := ⟨.body code, .node 0⟩
where code : Front.BodyId := ⟨Front.Sample.dGet, .func⟩

def wrongClass : Diag := ⟨.notType, .code place, []⟩

/-- A check that a `Broken` is a `Node`, on the answer as it stands. -/
def naive (v : DeclView) : List Diag :=
  if nearest broken v = nameOf "Node" then [] else [wrongClass]

/-- The same, with the items that the answer rests on. -/
def careful : Move (Table Unit Unit) :=
  .write (do
    let n ← Judge.rests (nearestReads broken) (nearest broken) (nearest_reads broken)
    if n = nameOf "Node" then pure () else Judge.refuse (α := Unit) .notType place)
    (fun _ s => s) (fun _ l => l)

/-- The view once `Nowhere` has been corrected. -/
def mended : DeclView :=
  { legal with item := fun
      | .cls d => if d = broken then Front.Sample.links (Front.Sample.app (Front.Sample.engine "Node")) 2
          else legal.item (.cls d)
      | i => legal.item i }

theorem mends : legal.Mends mended where
  facts := rfl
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
