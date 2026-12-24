import Front.Check.Flow
import Front.Check.Operator

/-
What is assigned to (§3.5.5, §4.3.2).

An assignment needs the target type before it checks the value (`Judge.after`).
A field update replaces the enclosing value. The checker follows each replacement
back to a writable location, including a property that yields a copy.
-/

namespace Check

/-- What `j` finds, where somebody else reports why it finds nothing. -/
def _root_.Out.Judge.silent {α : Type} (j : Out.Judge St α) : Out.Judge St α where
  run v s := ((j.run v s).1, [])
  known h l e := j.known h l e
  quiet _ _ := .refl _

/-- What `j` finds behind `m`, of which nothing stays, no error either. -/
def _root_.Out.Judge.after {α : Type} (m : Step) (j : Out.Judge St α) : Out.Judge St α where
  run v s := ((j.run v (m.run v s)).1, [])
  known h l e := j.known h (m.keeps h l) e
  quiet _ _ := .refl _

/-! ## Errors at another place -/

section
variable (p q : Out.Place)

def placed (x : Out.Place) : Out.Place := if x = p then q else x

def placedWhy : Out.Reason → Out.Reason
  | .here x => .here (placed p q x)
  | r => r

def placedDiag (d : Out.Diag) : Out.Diag := { d with at_ := match d.at_ with | .code x => .code (placed p q x) | x => x }

theorem placedDiag_key {d e : Out.Diag} (h : d.key = e.key) : (placedDiag p q d).key = (placedDiag p q e).key := by
  simp only [Out.Diag.key, Prod.mk.injEq] at h
  simp only [Out.Diag.key, placedDiag, h.1, h.2]

/-- `j`, whose errors at the place `p` stand at `q`. -/
def _root_.Out.Judge.moved {α : Type} (j : Out.Judge St α) : Out.Judge St α where
  run v s := let r := j.run v s; (r.1.mapError (placedWhy p q), r.2.map (placedDiag p q))
  known {v w s t a} h l e := by
    dsimp only at e ⊢
    cases k : (j.run v s).1 with
    | error r => simp [k, Except.mapError] at e
    | ok b => rw [k] at e; rw [j.known h l k]; exact e
  quiet {v w s t} h l := by
    show Out.fewer (List.map _ _) (List.map _ _)
    intro d m
    obtain ⟨e, i, rfl⟩ := List.mem_map.mp m
    obtain ⟨f, n, k⟩ := j.quiet h l e i
    exact ⟨_, List.mem_map.mpr ⟨f, n, rfl⟩, placedDiag_key p q k⟩

end

namespace Place
open Types CoreK Out
open Front (DeclView)
/-- A name, a member or an element on the left side. -/
structure Seg where
  node  : UInt32
  /-- What stands before the dot or the bracket. -/
  on    : Option UInt32 := none
  /-- The expression in the brackets. -/
  indexed : Bool := false
  deriving Inhabited

/-! ## What a step finds -/

/-- How a change to an element affects the enclosing value (§4.3.2). -/
inductive Update where
  | inside
  | replace
  | readonly

structure Element where
  key : Ty
  type : View
  update : Update

/-- What stands in the brackets behind a `t`, which the node `base` gives. `key` reports it if nothing
can, and all others ask silently. -/
def element (c : Cx) (t : View) (base : UInt32) : Judge St Element := do
  match Builtin.index t.ty with
  | some i =>
    let v : View := match t with | .array v | .dict _ v => v | _ => i.value.unnamed
    return { key := i.key, type := v, update := if i.write.isSome then .inside else .readonly }
  | none =>
    if let .builtin b := t then
      if let some r := (← .fact (.builtin b)).index then
        if (Builtin.Host.items b).isSome then
          return { key := .builtin .int, type := r, update := .replace }
    .refuse (.notIterable t.ty .subscript) (c.at_ base)

/-- The value is one of several parts, which nobody shares. `copied`: it comes from a property of
the engine, whose packed arrays are copies. -/
def isWhole (copied : Bool) : View → Bool
  | .struct_ .. => true
  | .builtin b => match b with
    | .bool | .int | .float | .string | .stringName | .nodePath | .rid
    | .bareArray | .bareDict | .bareCallable | .bareSignal => false
    | b => copied || b.elem?.isNone
  | _ => false

/-- It can be a copy: a method of the engine gives it, or an interface, whose property can be one of the
engine. -/
def isCopy : {t : View} → Read.Source t → Bool
  | _, .of _ | _, .property => true
  | _, _ => false

def usesKey (g : Seg) : Judge St Bool := do
  if g.indexed then return false
  return (← look (.thing g.node)) matches .key _

/-- The element that `g` is, with its index or the text that is its key. -/
def elementOf (c : Cx) (g : Seg) : Judge St (Option Element) := do
  let some on := g.on | return none
  if !g.indexed && !(← usesKey g) then return none
  some <$> (element c (← look (.type on)) on).silent

/-- How a text becomes a key of the type `t`. -/
def asKey (c : Cx) (n : UInt32) (t : Ty) : Judge St (How (.builtin .string) t) := do
  let string : Ty := .builtin .string
  match ← convert { at_ := c.at_ n, Δ := c.Δ, is := string, wants := t } string t with
  | some h => return h
  | none => .refuse (.mismatch string t) (c.at_ n)

/-- What is read at the name or member `g`. Of a constant only the type is asked for: it cannot be
written, and `replaces` says so. -/
def found (c : Cx) (g : Seg) : Judge St (Option Read.Found) := do
  let t ← look (.thing g.node)
  if ← usesKey g then
    let some e ← elementOf c g | return none
    let _ ← asKey c g.node e.key
    return some { type := e.type }
  if let .decl d args := t then
    if (← decl? d).any (·.kind == .const) then return some { type := ← Read.typeAt d .value args }
  Read.valueOf c g.node t g.on

/-- The name or member `g`, whose meaning is known. With `last`, it is what is assigned to. Its value
is read here only if something is written in it. -/
def step (c : Cx) (g : Seg) (last : Bool) : Step :=
  Step.maybe g.node do
    let f ← if last then found c g else Read.valueOf c g.node (← look (.thing g.node)) g.on
    return f.map fun f => (f.type, f.trace)

/-- An update to a copy must propagate back to the property that supplied it. -/
def needsWriteBack (c : Cx) (g : Seg) : Judge St Bool := do
  if (← elementOf c g).isSome then return isWhole false (← look (.type g.node))
  let some f ← Read.valueOf c g.node (← look (.thing g.node)) g.on | return false
  return isWhole (isCopy f.source) f.type

/-- The type that the index of `g` wants. -/
def key (c : Cx) (on : UInt32) : Judge St (Option View) := do return some (← element c (← look (.type on)) on).key.unnamed

/-- The element `g`. -/
def item (c : Cx) (n on index : UInt32) : Step :=
  Step.maybe n do
    let e ← (element c (← look (.type on)) on).silent
    let _ ← look (.type index)
    return some (e.type, {})

/-- The place at the node `n` cannot be written. -/
def refuse {α : Type} (c : Cx) (n : UInt32) (why : Out.Fixed) : Judge St α := .refuse (.notWritable why) (c.at_ n)

/-- What the node `n` gives is part of a constant, one of a script or of this function. What a variable
got from one is not, though changing it fails when the program runs (§3.5.5 point 1). -/
def isConst (n : UInt32) : Judge St Bool := return (← look (.trace n)).const

/-- Why the local `x` cannot be assigned, if it cannot (§3.5.5). -/
def fixed (x : LocalId) : Judge St (Option Out.Fixed) := do
  let some d := (← look .locals)[x]? | return none
  match d.kind with
  | .const => return some .const
  | .captured | .self => return some .captured
  | _ => return none

/-- Does this assignment replace the enclosing value too? -/
def replaces (c : Cx) (g : Seg) (n : UInt32) (parent : Option Seg) : Judge St Bool := do
  if let (some e, some on) := (← elementOf c g, g.on) then
    if ← isConst on then refuse c on .const
    match e.update with
    | .inside => return ← parent.elim (pure false) (needsWriteBack c)
    | .replace => return true
    | .readonly => refuse c n .string
  match ← look (.thing g.node) with
  | .local x =>
    if let some why ← fixed x then refuse c n why
    return false
  | .decl d _ =>
    let some e ← decl? d | .stop (.syntax n)
    match e.kind with
    | .field =>
      if g.on.isNone then refuse c n .structSelf
      return true
    | .var =>
      let some k := e.parent | .stop (.syntax n)
      let some o ← decl? k | .stop (.syntax n)
      if o.kind == .iface && e.annotations.contains Front.Word.readonly then refuse c n .readonly
      return false
    | _ => refuse c n .const
  | .host (.builtin _) _ (.prop ..) => return true
  | .host (.cls _) _ (.prop _ none ..) => refuse c n .readonly
  | .host (.cls (.engine _)) _ (.prop _ (some _) ..) => return false
  | .host (.cls _) _ (.prop ..) => Check.unwritten "engine" (c.at_ n)
  | _ => refuse c n .const

/-- The type that a value has to have to be assigned to `g`. If there is none, `chain` reports that at
`n`. -/
def wants (c : Cx) (g : Seg) (n : UInt32) : Judge St View := do
  if let some e ← elementOf c g then return e.type
  if let .host _ _ (.prop t w ..) := ← look (.thing g.node) then return w.getD t
  let some f ← (found c g).silent | .stop (.here (c.at_ n))
  return f.type

/-- Check each update from the last link back to the first writable owner. -/
def chain (c : Cx) (n : UInt32) : List Seg → Judge St Unit
  | [] => refuse c n .temporary
  | g :: gs => do
    if ← replaces c g n gs.head? then chain c n gs

/-- What is known once the path `root` has a value of which `held` is known. -/
def behind (root : Option Path) (held : Known Trace) (f : Flow) : Flow :=
  match root with
  | none => f
  | some p =>
    let g := f.forget fun q => q.local_ == p.local_ && p.fields.isPrefixOf q.fields
    if p.fields.isEmpty then g.give p.local_ { empty := .ok false, held } else g

/-- The result of `op=` at `n` as the type that the target takes. A wrong one stands at the value on the
right, the node `e` (§3.5.5 point 3). -/
def result (c : Cx) (n e : UInt32) : Step :=
  .typed n (Step.resolve n fun s goal => (·.1) <$> (decide c.where_ s goal).moved (c.at_ n) (c.at_ e))

/-- The value of the node `value` goes where `gs` leads, whose whole stands at `n`. `root` is the path
of what is written, if it can stand in a local. -/
def store (c : Cx) (n value : UInt32) (gs : List Seg) (root : Option Path) : Step where
  run v s :=
    let ds := ((chain c n gs.reverse).run v s).2
    (s.mapFlow (behind root (Step.heldOf s value))).say ds
  keeps {_ _ s t} h l := by
    refine St.Le.say (l.mapFlow fun k => ?_) ((chain c n gs.reverse).quiet h l)
    unfold behind
    split
    · exact k
    · split
      · exact (k.forget _).give _ (a := { empty := .ok false, held := Step.heldOf s value }) (b := { empty := .ok false, held := Step.heldOf t value })
          (fun _ e => e) (Step.heldOf_mono l value)
      · exact k.forget _

end Place

open Syntax in
/-- The steps of what is assigned to, from the outside in. What stands before a call is read. -/
def Place.segs : Expr → List Seg
  | .paren _ e => segs e
  | .name l _ => [{ node := l.id }]
  | .postfix _ (.name b _) ls => go b.id [{ node := b.id }] ls
  | .postfix _ (.self _) (.member l _ :: ls) => go l.id [{ node := l.id }] ls
  | .postfix _ base ls => go base.id [] ls
  | _ => []
where
  go (on : UInt32) (before : List Seg) : List Link → List Seg
    | [] => before.reverse
    | .member l _ :: ls => go l.id ({ node := l.id, on := some on } :: before) ls
    | .subscript l _ :: ls => go l.id ({ node := l.id, on := some on, indexed := true } :: before) ls
    | k :: ls => go k.id [] ls

namespace Place
open Types CoreK Out
open Front (DeclView)

/-! ## Methods that change what they are called on (§4.3.2 point 3) -/

/-- The method that the next links call. -/
def calls : List Syntax.Link → Option NameId
  | .member _ (some x) :: .call .. :: _ => some x.name
  | _ => none

/-- The method `x` changes the container `t` that it is called on, as the engine describes it. The language
gives them no method of its own that does. -/
def changes (t : View) (x : NameId) : Judge St Bool := do
  let kind : Option Builtin := match t with
    | .array _ | .builtin .bareArray => some .bareArray
    | .dict .. | .builtin .bareDict => some .bareDict
    | .builtin b => if b.elem?.isSome then some b else none
    | _ => none
  let some b := kind | return false
  match ← .fact (.hostMember (.builtin b) x) with
  | some (_, .method f) => return f.changes
  | _ => return false

/-- The method `x` changes a copy that `g` gives. -/
def changesCopy (c : Cx) (g : Seg) (x : NameId) : Judge St Bool := do
  let some f ← Read.valueOf c g.node (← look (.thing g.node)) g.on | return false
  if isCopy f.source && Builtin.isPacked f.type.ty then changes f.type x else return false

/-- Behind the call of the method `x` on `on`: nobody changes a constant (§3.5.5 point 1). -/
def unchanged (c : Cx) (on : UInt32) (x : NameId) : Step := .report do
  if ← isConst on then if ← changes (← look (.type on)) x then refuse c on .const

/-- A mutating method on a copy needs a writable receiver. -/
def back (c : Cx) (g : Seg) (x : NameId) : Step := .report do
  if ← changesCopy c g x then chain c g.node [g]

end Place

/-- The operator of `op=`. -/
def Place.operator : SyntaxKinds.AssignOp → Option SyntaxKinds.BinaryOp
  | .equal => none
  | .plusEqual => some .add
  | .minusEqual => some .subtract
  | .starEqual => some .multiply
  | .starStarEqual => some .power
  | .slashEqual => some .divide
  | .percentEqual => some .modulo
  | .ampersandEqual => some .bitAnd
  | .pipeEqual => some .bitOr
  | .caretEqual => some .bitXor
  | .shiftLeftEqual => some .shiftLeft
  | .shiftRightEqual => some .shiftRight

end Check
