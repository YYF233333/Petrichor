import Front.Ok
import Front.Side
import Front.Judge

/-
What each call of the front end gives back, and what holds of it.

A call works out an item (`Answer`), checks the declarations of a file
(`FileOut`) or checks a scene (`SavedOut`). Bodies are checked as items.
C++ keeps the result while the answers to the call's questions stay the same.
When it lacks an answer it discards the result and works out that item first
(`Front.Solve`).

An error is reported by the call that finds it, and by nobody who only builds on
it. Whoever then has no result says why with a `Reason`, and following the
reasons leads to an error that somebody has reported (`leads`). The check of
`var x := e` may find the same error while inferring the type and while checking
the body `e`. C++ shows one report of each `Diag.key`.
-/

namespace Out
open Syntax (Raw)
open Types
open Front (DeclView BodyId Item Summary)

/-! ## Results -/

/-- The answer to an item. If it says that there is an error
(`Front.Item.failed`), the error is in `diags`, or `because` says why there is
none. -/
structure Answer (i : Item) where
  ans     : i.Ans
  diags   : List Diag := []
  because : List Reason := []
  deriving Inhabited

/-- The check of a declaration: what is wrong with it that decides no item. -/
structure DeclOut where
  diags : List Diag := []
  /-- The names in its types and other header parts. -/
  uses  : List Use := []
  /-- Pairs that keep one name, as one overrides the other or serves its
  interface: what stands in this class or is inherited, and the member above. -/
  same  : List (Symbol × Symbol) := []
  /-- Why some name in it could not be told, where nothing in `diags` does. -/
  because : List Reason := []
  deriving Inhabited

/-- A checked body. `summary` is the answer to `Item.body`. -/
structure BodyOut where
  diags   : List Diag := []
  uses    : List Use := []
  locals  : List Local := []
  summary : Summary := {}
  deriving Inhabited

structure FileOut where
  decls   : List (DeclId × DeclOut)
  /-- Each as its own call gives it. -/
  bodies  : List (BodyId × BodyOut)
  /-- What only shows once all bodies it depends on have been checked: a field
  that a creation leaves out. -/
  diags   : List Diag := []
  /-- Reasons that a declaration failed its check. -/
  why     : List Reason := []
  deriving Inhabited

/-- The check of a scene or resource file (§6.6.1, §7.1.2), or of the autoloads:
what it stores and names, against the scripts. -/
structure SavedOut where
  diags : List Diag := []
  uses  : List SavedName := []
  deriving Inhabited

def FileOut.allDiags (o : FileOut) : List Diag :=
  o.decls.flatMap (·.2.diags) ++ o.bodies.flatMap (·.2.diags) ++ o.diags

/-! ## Conditions

All of it is Lean's part: the checker's calls meet them. They rest on C++ for
this:

- it answers as `Front.FactsOk` says and hands items back unchanged;
- the trees are parts of one that the parser can make (`Syntax.Raw.Valid`), and
  the ids in those of one piece count from one node (`Front.Place`);
- `broken` are the files in which the parser has reported an error. A tree that
  is not whole (`Syntax.Raw.isWhole`) is in one, and so is a declaration with
  something skipped among its members.

Beside what is said here of one output, each call is `Quiet`: with its trees
fixed, as a function of the view. -/

/-- The reason holds: this call has reported an error at that place, the item's
answer failed, or the parser has reported one. -/
def Reason.holds (v : DeclView) (broken : UInt32 → Bool) (diags : List Diag) : Reason → Bool
  | .here s => diags.any fun d => d.isError && d.at_ == .code s
  | .internal s => diags.any fun d => d.issue matches .internal _ && d.at_ == .code s
  | .item i => i.failed (v.item i)
  | .syntax file => broken file

/-- What a call on the trees `rs` of the piece `p` reports. -/
structure DiagsOk (v : DeclView) (p : Piece) (rs : List Raw) (diags : List Diag) : Prop where
  /-- Each stands in the trees, or at another declaration by its name. -/
  places : diags.all (·.on v p rs) = true
  /-- Nothing is reported twice. -/
  once   : (diags.map Diag.key).Nodup

/-- `p` is the declaration of the item, or the body whose code tells the answer:
of an alias, a constant or an inferred type. -/
structure AnswerOk (v : DeclView) (broken : UInt32 → Bool) (p : Piece) (rs : List Raw) {i : Item}
    (o : Answer i) : Prop where
  diags  : DiagsOk v p rs o.diags
  /-- An answer that failed has an error or a reason. -/
  failed : i.failed o.ans = true → o.diags.any Diag.isError = true ∨ o.because ≠ []
  holds  : o.because.all (·.holds v broken o.diags) = true

structure DeclOk (v : DeclView) (broken : UInt32 → Bool) (d : DeclId) (rs : List Raw) (o : DeclOut) :
    Prop where
  diags  : DiagsOk v (.decl d) rs o.diags
  sorted : sorted (fun a b => a.mark.lt b.mark) o.uses = true
  uses   : ∀ u ∈ o.uses, u.True_ v (v.env d) rs []
  same   : ∀ p ∈ o.same, p.1.exists_ v rs = true ∧ p.2.exists_ v rs = true ∧
             p.1.name? v rs = p.2.name? v rs
  /-- Without an error or a reason every name in it is explained. -/
  covers : broken d.file = false → o.diags.any Diag.isError = false → o.because = [] →
             covers rs o.uses = true
  holds  : o.because.all (·.holds v broken o.diags) = true

structure BodyOk (v : DeclView) (b : BodyId) (rs : List Raw) (o : BodyOut) : Prop where
  diags  : DiagsOk v (.body b) rs o.diags
  sorted : sorted (fun a b => a.mark.lt b.mark) o.uses = true ∧
             sorted (fun a b => a.node < b.node) o.locals = true
  uses   : ∀ u ∈ o.uses, u.True_ v (v.env b.owner) rs o.locals
  locals : ∀ l ∈ o.locals, l.True_ v (v.env b.owner) rs
  places : (o.summary.loads.map (·.2) ++ o.summary.creations.map (·.node)).all
             (fun id => (Raw.find rs id).isSome) = true

/-- `rs` gives the trees of each piece of the file. -/
structure FileOk (v : DeclView) (broken : UInt32 → Bool) (file : UInt32) (rs : Piece → List Raw)
    (o : FileOut) : Prop where
  decls  : ∀ x ∈ o.decls, DeclOk v broken x.1 (rs (.decl x.1)) x.2
  bodies : ∀ x ∈ o.bodies, BodyOk v x.1 (rs (.body x.1)) x.2
  /-- They were given when the bodies were worked out as items. -/
  summaries : ∀ x ∈ o.bodies, v.item (.body x.1) = x.2.summary
  diags  : (o.diags.map Diag.key).Nodup ∧ o.diags.all (·.on v (.decl ⟨file, 0⟩) []) = true
  why    : o.why.all (·.holds v broken o.allDiags) = true

/-! ## Reasons lead to an error -/

/-- The items worked out so far, the last one first: each reason that names an
item names one worked out before, whose answer failed. That is how C++ works,
since a call only gets answers that there are. The one exception is a class on a
circle of `extends`, which a lookup finds before its `cls` is worked out
(`Front.DeclView.inherited`). Such a `cls` has its own error, so it can stand first. -/
inductive Worked : List ((i : Item) × Answer i) → Prop where
  | nil : Worked []
  | cons {i : Item} {a : Answer i} {done : List ((i : Item) × Answer i)} :
      Worked done → (i.failed a.ans = true → a.diags.any Diag.isError = true ∨ a.because ≠ []) →
      (∀ w ∈ a.because, match w with
        | .item j => ∃ b, ⟨j, b⟩ ∈ done ∧ j.failed b.ans = true
        | .here s | .internal s => ∃ d ∈ a.diags, d.isError = true ∧ d.at_ = .code s
        | .syntax _ => True) →
      Worked (⟨i, a⟩ :: done)

/-- From one answer to the next by its reasons. -/
inductive Leads (done : List ((i : Item) × Answer i)) : Item → Item → Prop where
  | refl (i : Item) : Leads done i i
  | step {i j k : Item} {a : Answer i} :
      ⟨i, a⟩ ∈ done → .item j ∈ a.because → Leads done j k → Leads done i k

theorem Leads.weaken {x : (i : Item) × Answer i} {done : List ((i : Item) × Answer i)} {i j : Item}
    (h : Leads done i j) : Leads (x :: done) i j := by
  induction h with
  | refl i => exact .refl i
  | step m b _ ih => exact .step (.tail _ m) b ih

/-- Whoever has no result because an item failed can follow the reasons from that
item to a call that has reported an error, or to an error of the parser. -/
theorem leads {done : List ((i : Item) × Answer i)} (h : Worked done) :
    ∀ x ∈ done, x.1.failed x.2.ans = true → ∃ y ∈ done, Leads done x.1 y.1 ∧
      ((∃ d ∈ y.2.diags, d.isError = true) ∨ ∃ f, .syntax f ∈ y.2.because) := by
  induction h with
  | nil => simp
  | @cons i a done _ failed holds ih =>
    intro x m f
    rcases List.mem_cons.mp m with e | m
    · subst e
      rcases failed f with e | ne
      · obtain ⟨d, hd, he⟩ := List.any_eq_true.mp e
        exact ⟨_, .head _, .refl _, .inl ⟨d, hd, he⟩⟩
      · obtain ⟨w, ws, e⟩ := List.exists_cons_of_ne_nil ne
        have hw := holds w (by simp [e])
        cases w with
        | here s | internal s =>
          obtain ⟨d, hd, he, _⟩ := hw
          exact ⟨_, .head _, .refl _, .inl ⟨d, hd, he⟩⟩
        | «syntax» f => exact ⟨_, .head _, .refl _, .inr ⟨f, by simp [e]⟩⟩
        | item j =>
          obtain ⟨b, hb, fb⟩ := hw
          obtain ⟨y, hy, l, r⟩ := ih ⟨j, b⟩ hb fb
          exact ⟨y, .tail _ hy, .step (.head _) (by simp [e]) l.weaken, r⟩
    · obtain ⟨y, hy, l, r⟩ := ih x m f
      exact ⟨y, .tail _ hy, l.weaken, r⟩

/-! ## Circles

C++ finds items that wait for each other (`Front.Solve`), and this reports them,
with what `Front.DeclView.onCycle` answers for each. -/

/-- Where the file `from_` waits for `to`: `bodies` are those of the file. -/
def loadPlaces (v : DeclView) (bodies : List BodyId) (to : UInt32) : List Stand :=
  bodies.flatMap fun b => ((v.item (.body b)).loads.filter (·.1 == to)).map fun l =>
    .code ⟨.body b, .node l.2⟩

/-- One error at each declaration of a circle, which points to the next one, or
to where the file waits for the next. `items` are in the order of the waiting. -/
def cycleDiags (v : DeclView) (bodies : UInt32 → List BodyId) (items : List Item) : List Diag :=
  let next := items.drop 1 ++ items.take 1
  let all := (items.zip next).map fun (i, j) =>
    let also := match i, j with
      | .loaded f, .loaded g => loadPlaces v (bodies f) g
      | _, _ => if j.owner = i.owner then [] else [.code (declPlace v j.owner)]
    (⟨.cycle items, .code (declPlace v i.owner), also⟩ : Diag)
  all.foldr (init := []) fun d rest => d :: rest.filter (·.key != d.key)

end Out
