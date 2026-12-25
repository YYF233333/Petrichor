import Front.Check.Body
import Front.Check.SlotReads

/-
What an object has to have before it is handed over, and what its construction leaves empty (§5.1.2).

- `bodyAnswer` checks a body, and says of it what is asked here: what an `_init` does for the fields, and which slots
  an accessor reads.
- `asks` says whether a class makes a variable one that has to have a value. `required(C)` is what `C` and the
  classes above it ask for, taken together. The run time looks at all of these.
- `Item.required` is what is left of them behind `_init` (`requiredItem`). It is for the places that make an
  object: a scene, and `C.new(...)`. What it has is missing for certain. Why it may lack one is in
  `Answer.because`.

**A variable with a getter is asked for by whoever reads its slot (§2.2 point 4).** That can be a class below the
one that declares it, by a method that overrides the accessor. Then only objects of that class have to have it, and
those of a class beside it need not.

What an `_init` does for the fields is read off its checked tree and the state behind it, as
`Front.Check.Constant` does for the value of a constant. A field once assigned stays so, and that makes one
way through a loop enough.
-/

namespace Check
open Types Out Syntax
open Front (DeclView BodyId Item Summary)

/-! ## The variables -/

/-- Where the first value of a variable of an object comes from (§5.1.1, §2.2.3). -/
inductive FirstValue where
  | written
  /-- Its type has one. -/
  | default
  /-- Nothing gives it one, and its slot stays empty. -/
  | missing
  /-- `@onready` -/
  | ready
  /-- `@late` -/
  | late
  deriving DecidableEq, Repr, Inhabited

/-- `d` is a variable of a class, not a static one. -/
def firstValue (v : DeclView) (d : DeclId) : Except Reason FirstValue := do
  let some e := v.decl? d | .error (.syntax d.file)
  if e.annotations.contains (v.name "late") then return .late
  if e.annotations.contains (v.name "onready") then return .ready
  if e.init then return .written
  let some t := v.item (.type d .value) | .error (.item (.type d .value))
  let Δ ← ((scopeEnv (σ := Unit) d).run v ()).1
  let has ← ((hasDefault Δ t).run v {}).1
  return if has then .default else .missing

/-- The variables that the class `c` itself declares. -/
def variablesOf (v : DeclView) (c : DeclId) (static : Bool := false) : List DeclId :=
  if !(v.decl? c).any (·.kind == .cls) then [] else
  (v.fact (.members c)).filter fun d => (v.decl? d).any fun e => e.kind == .var && e.static == static

/-- The class `c` and those of scripts above it, the nearest first, and why there may be more. `k` is above their
number. -/
def classesFrom (v : DeclView) : (k : Nat) → (c : DeclId) → (seen : List DeclId) → List DeclId × List Reason
  | 0, c, _ => ([], [.item (.cls c)])
  | k + 1, c, seen =>
    if seen.contains c then ([], [.item (.cls c)]) else
    match v.decl? c, v.item (.base c) with
    | none, _ => ([], [])
    | some _, none => ([c], [.item (.base c)])
    | some _, some b => match b.cls with
      | .engine _ => ([c], [])
      | .script b =>
        let (cs, why) := classesFrom v k b (c :: seen)
        (c :: cs, why)

/-! ## Who asks for a value -/

/-- The bodies in the class `k` that are code of an accessor of `d`, with the defaults of their parameters. -/
def accessorsIn (v : DeclView) (d k : DeclId) : List BodyId :=
  match v.decl? d with
  | none => []
  | some e =>
    let written (a : Option Front.Accessor) (inline : BodyId) : List BodyId := match a with
      | none => []
      | some .inline => if e.parent == some k then [inline] else []
      | some (.named n) => (v.fact (.named k n)).flatMap fun f => match v.decl? f with
        | none => []
        | some x => (if x.body then [⟨f, .func⟩] else []) ++
            x.params.zipIdx.filterMap fun (p, i) => if p.default then some ⟨f, .default i⟩ else none
    ((written e.getter ⟨d, .getter⟩ ++ written e.setter ⟨d, .setter⟩).eraseDups).filter fun b =>
      ((accessorFor (σ := Unit) b d).run v ()).1 matches .ok true

/-- The answers for the bodies. None for one that nobody has worked out: an empty summary would say that it reads nothing. -/
abbrev Bodies := (b : BodyId) → Option (Answer (.body b))

/-- Its check has come to an end, so its summary has everything. -/
def isWhole {b : BodyId} (a : Answer (.body b)) : Bool := a.because.isEmpty && !a.diags.any (·.isError)

/-- The class `k` makes the variable `d`, its own or one of a class above it, one whose slot has to have a value: when an
object of `k` or of a class below is handed over (§5.1.2 point 2), or for a static one when its class is set up (§5.2.2
point 1). It declares `d` without a getter, or has code of an accessor that reads the slot (§2.2 point 4). -/
def asks (v : DeclView) (bodies : Bodies) (k d : DeclId) : Except Reason Bool := do
  let some e := v.decl? d | .error (.syntax d.file)
  let own := e.parent == some k
  -- A class is set up by itself, whether or not anybody ever uses one below it.
  if e.static && !own then return false
  let code := if e.getter.isSome then accessorsIn v d k else []
  if (if e.getter.isSome then code.isEmpty else !own) then return false
  if (← firstValue v d) != .missing then return false
  if e.getter.isNone || code.any fun b => (bodies b).any (·.ans.reads.contains d) then return true
  match code.find? fun b => !(bodies b).any isWhole with
  | some b => .error (.item (.body b))
  | none => return false

/-- The variables of its objects that the class `k` asks for and no class above it does, from the base on and in the order of
the source, and why there may be more. -/
def asksOf (v : DeclView) (bodies : Bodies) (k : DeclId) : List DeclId × List Reason :=
  let above := (classesFrom v v.walkBound k []).1.tail
  -- What the parser has passed over can have an accessor.
  let gaps : List Reason := if (v.decl? k).any (·.skipped) then [.syntax k.file] else []
  let (ds, why) := ((k :: above).reverse.flatMap (variablesOf v)).foldr (init := ([], [])) fun d (ds, why) =>
    let asked : Bool := above.any fun c => asks v bodies c d matches .ok true
    match asks v bodies k d with
    | .ok true => (if asked then ds else d :: ds, why)
    | .ok false => (ds, why)
    | .error r => (ds, if asked then why else r :: why)
  (ds, gaps ++ why)

/-- The bodies whose answers decide what the class `k` asks for, of its objects and of itself. -/
def askedBodies (v : DeclView) (k : DeclId) : List BodyId :=
  let above := (classesFrom v v.walkBound k []).1.flatMap (variablesOf v)
  ((above ++ variablesOf v k (static := true)).filter fun d =>
    (v.decl? d).any (·.getter.isSome) && (firstValue v d matches .ok .missing)).flatMap (accessorsIn v · k) |>.eraseDups

/-! ## What an `_init` does -/

namespace Construct

/-- What has happened on every way to a point of the code. -/
structure Done where
  /-- These have been assigned whole. -/
  fields : List DeclId := []
  /-- `super(...)` has returned. -/
  above  : Bool := false

/-- Where ways meet. `none` is a point that nothing gets to. -/
def meet : Option Done → Option Done → Option Done
  | none, d | d, none => d
  | some a, some b => some { fields := a.fields.filter b.fields.contains, above := a.above && b.above }

/-- The points at which code goes on: behind it, behind the loop around it, at the next round, and behind the
function. -/
structure After where
  next   : Option Done := none
  break_ : Option Done := none
  again  : Option Done := none
  out    : Option Done := none

def After.join (a b : After) : After :=
  { next := meet a.next b.next, break_ := meet a.break_ b.break_, again := meet a.again b.again, out := meet a.out b.out }

/-- A call of the `_init` above (§2.6.3 point 3). -/
def callsAbove : Expr → Bool
  | .paren _ e => callsAbove e
  | .postfix _ (.super _) (.call .. :: _) => true
  | .postfix _ (.super _) (.member _ (some x) :: .call .. :: _) => x.name == Front.Word._init
  | _ => false

/-- The variable of `self` whose slot an assignment to `target` fills. With a setter it is a call. -/
def filled (target : Expr) : Judge St (Option DeclId) := do
  let [{ node, on := none, indexed := false }] := Place.segs target | return none
  let .decl d _ ← look (.thing node) | return none
  let some e ← decl? d | return none
  return if e.kind == .var && !e.static && e.setter.isNone then some d else none

/-- How the condition at `n` comes out, if the check has found that it does so only (§3.7.1 point 5). -/
def known (n : UInt32) : Judge St (Option Bool) := do
  let (yes, no) ← look (.outcome n)
  return if yes == no then none else some yes

/-- Whether `for` finds an item in `e`, as `Walk.stmt` asks it (§3.7.3 point 3). -/
def anyItem (c : Cx) (e : Expr) : Judge St (Option Bool) :=
  match e with
  | .postfix _ (.name _ Front.Word.range) [.call _ [.value last]] => Each.someIn c none last none
  | .postfix _ (.name _ Front.Word.range) [.call _ [.value first, .value last]] => Each.someIn c (some first) last none
  | .postfix _ (.name _ Front.Word.range) [.call _ [.value first, .value last, .value step]] =>
    Each.someIn c (some first) last (some step)
  | e => Each.some? c e

mutual

/-- `d` has been done before it. -/
def stmt (c : Cx) (d : Done) : Stmt → Judge St After
  | .expr _ e => return { next := some (if callsAbove e then { d with above := true } else d) }
  | .assign _ _ target _ => do return { next := some { d with fields := (← filled target).toList ++ d.fields } }
  | .return_ .. => return { out := some d }
  | .break_ _ => return { break_ := some d }
  | .continue_ _ => return { again := some d }
  | .if_ _ bs last => do
    let last ← match last with
      | some (.mk _ b) => block c d b
      | none => pure { next := some d }
    ifs c d last bs
  | .while_ _ e b => do
    let known ← known e.id
    let body ← if known == some false then pure {} else block c d b
    return { next := meet body.break_ (if known == some true then none else some d), out := body.out }
  | .for_ _ _ _ e b => do
    let any ← anyItem c e
    let body ← if any == some false then pure {} else block c d b
    let past := if any == some true then meet body.next body.again else some d
    return { next := meet past body.break_, out := body.out }
  | .match_ l .. => unwritten "patterns" (c.at_ l.id)
  | .var .. | .const .. | .assert .. | .pass _ | .breakpoint _ | .annotation _ | .skipped _ | .hole .. =>
    return { next := some d }

/-- `last` is what comes of it where no condition holds. -/
def ifs (c : Cx) (d : Done) (last : After) : List IfBranch → Judge St After
  | [] => return last
  | .mk _ e b :: bs => do
    let known ← known e.id
    let yes ← if known == some false then pure {} else block c d b
    let no ← if known == some true then pure {} else ifs c d last bs
    return yes.join no

def block (c : Cx) (d : Done) : Syntax.Block → Judge St After
  | .present _ ss => stmts c d ss
  | .missing _ => return { next := some d }

def stmts (c : Cx) (d : Done) : List Stmt → Judge St After
  | [] => return { next := some d }
  | s :: ss => do
    let now ← stmt c d s
    match now.next with
    | none => return now
    | some d => return { now with next := none }.join (← stmts c d ss)

end

end Construct

/-- What is certain of the fields behind the `_init` with the code `t`, which its check has found to be right. None if it
never returns: then nobody gets the object. -/
def Construct.done (c : Cx) (t : Syntax.Block) : Judge St (Option Done) := do
  let a ← block c {} t
  return meet a.next a.out

/-! ## The answer for a body -/

/-- Where the compiler lacks a check. -/
def gapsIn (ds : List Diag) : List Reason := ds.filterMap fun d => match d.issue, d.at_ with
  | .internal _, .code p => some (.internal p)
  | _, _ => none

/-- The answer for the body `b`: what one run of its check says, and what others need to know of it. If the check does not come
to an end without an error, the summary has all that an `_init` can have done, and of the slots only those that are read for
certain (`Front.Summary.le`). -/
def bodyAnswer (v : DeclView) (b : BodyId) (t : b.role.Tree) : Answer (.body b) :=
  let init : Bool := b.role == .func && (v.decl? b.owner).any (·.isInit)
  -- Whatever a class asks for, an `_init` can have filled it. Whether one does is not known yet, nor needed.
  let all : Summary := if !init then {} else
    let owner := ((v.decl? b.owner).bind (·.parent)).getD b.owner
    { superInit := true
      assigns := ((classesFrom v v.walkBound owner []).1.flatMap (variablesOf v)).filter (firstValue v · matches .ok .missing) }
  match v.decl? b.owner, ((scopeEnv (σ := Unit) b.owner).run v ()).1 with
  | none, _ => { ans := all, because := [.syntax b.owner.file] }
  | _, .error r => { ans := all, because := [r] }
  | some e, .ok Δ =>
    let c := Cx.ofBody v b Δ
    let (t, s) := runIn c v b e t
    let diags := bodyReports.once false s.reports.reverse
    let all := { all with reads := slotReads v b t s }
    let code : Option Syntax.Block := match b.role, t with
      | .func, t => if init then some t else none
      | _, _ => none
    match (if diags.any (·.isError) then none else code) with
    | none => { ans := all, diags, because := (gapsIn diags).take 1 }
    | some t => match (Construct.done c t).run v s with
      | (.error r, ds) => { ans := all, diags := diags ++ ds, because := [r] }
      | (.ok none, _) => { ans := all, diags }
      | (.ok (some done), _) => { ans := { all with assigns := done.fields.eraseDups, superInit := done.above }, diags }

/-! ## What the construction leaves empty -/

/-- What the nearest `_init` gives a value to, with those above that it calls, and why that is not certain. `classes`
are the class and those above it, each with those of its variables that have to have one. -/
def filledBy (v : DeclView) (bodies : Bodies) :
    (classes : List (DeclId × List DeclId)) → List DeclId × List Reason
  | [] => ([], [])
  | (c, slots) :: above =>
    let all := slots ++ above.flatMap (·.2)
    -- An `_init` can be among what the parser has passed over.
    if (v.decl? c).any (·.skipped) then (all, []) else
    match (v.fact (.named c Front.Word._init)).find? fun d => (v.decl? d).any (·.isInit) with
    | none => filledBy v bodies above
    | some d => match (bodies ⟨d, .func⟩).filter isWhole with
      | none => (all, [.item (.body ⟨d, .func⟩)])
      | some a =>
        let (more, why) := if a.ans.superInit then filledBy v bodies above else ([], [])
        (a.ans.assigns ++ more, why)

/-- The answer for `Item.required c`: from the base on, in the order of the source. `bodies` has the answers for every
`_init` and for the `askedBodies`. -/
def requiredItem (v : DeclView) (bodies : Bodies) (c : DeclId) : Answer (.required c) :=
  let (cs, above) := classesFrom v v.walkBound c []
  let found := cs.map (asksOf v bodies)
  let why := above ++ found.flatMap (·.2)
  let asked := found.flatMap (·.1)
  -- An `_init` can fill what stands above it, whichever class asks for that.
  let slots := cs.map fun c => (c, (variablesOf v c).filter asked.contains)
  match slots.reverse.flatMap (·.2) with
  | [] => { ans := [], because := why }
  | needs =>
    let (filled, more) := filledBy v bodies slots
    { ans := needs.filter (!filled.contains ·), because := why ++ more }

/-- What the construction of `c` leaves empty and `given` does not have. -/
def owed (c : DeclId) (given : List DeclId) (v : DeclView) : Option (Issue × List Stand) :=
  match (v.item (.required c)).filter (!given.contains ·) with
  | [] => none
  | ds => some (.missingFields (ds.filterMap fun d => (v.decl? d).bind (·.name)), ds.map fun d => .code (declPlace v d))

theorem owed_no {c : DeclId} {given : List DeclId} {v w : DeclView} (h : v.Mends w) (x : Issue × List Stand)
    (k : owed c given v = some x) : ∃ y, owed c given w = some y ∧ y.1.code = x.1.code := by
  unfold owed at k ⊢
  split at k
  · cases k
  · rename_i ds ne
    cases k
    split
    · rename_i none_
      exfalso
      obtain ⟨d, m⟩ := List.exists_mem_of_ne_nil _ ne
      obtain ⟨m, l⟩ := List.mem_filter.mp m
      have more : ∀ d ∈ v.item (.required c), d ∈ w.item (.required c) := h.items (.required c)
      have := List.mem_filter (p := fun d => !given.contains d).mpr ⟨more d m, l⟩
      rw [none_] at this
      cases this
    · exact ⟨_, rfl, rfl⟩

/-- §5.1.2.2d2a: `C.new(...)`, whose arguments stand at `at_` and set `given` by name, gives what the construction
leaves empty. `Item.required` comes after every body (`DeclView.stratum`), so no step of a body can ask this. -/
def filled_5_1_2_2 {σ : Type} [Info σ] (at_ : Place) (c : DeclId) (given : List DeclId) : Judge σ Unit :=
  .refuted (owed c given) (fun h => owed_no h) at_

end Check
