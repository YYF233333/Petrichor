import Front.Check.Names
import Front.Proof.Meet

/-
What is wrong with a declaration (`Out.DeclOut`), beside what the calls for its items
and the checks of its bodies find.

Each function here is one rule and has its number in the spec, as a line of
tests/front/diagnostics.txt has it. It gets the declaration, and reports at a name or
a node of its tree, or at another declaration by its name.

Not here, though the table has it for a declaration: what the tree alone shows. The
parser reports that: a body that is missing or too much, a `pub` or an annotation where
none can stand.
-/

namespace Check
open Out Types
open Front (DeclView Decl DeclKind Head)

/-- What the source has before the bodies of a declaration.

`params` and `accessors` stand here until `Front.Head` has them. Then this is the head. -/
structure Source where
  head      : Head := {}
  /-- The parameters of a function or a signal, without their defaults. -/
  params    : List Syntax.Param := []
  /-- Those that name a method. -/
  accessors : List Syntax.Accessor := []
  deriving Inhabited

section
variable {σ : Type} [Info σ]

/-! ## Places -/

/-- The declaration `d`, at its name where it has one. -/
def placeOf (d : DeclId) : J σ Place := ofFacts (declPlace · d)
  fun _ _ f => by simp only [declPlace, Front.decl_same f]

/-- A node in the tree of `d`, at the name that it writes. -/
def nameIn (d : DeclId) (node : UInt32) : Place := ⟨.decl d, .name node⟩

/-- The signature of the function `d`, or the first part of it that has an error. -/
def sigOf (d : DeclId) : J σ Front.SigView :=
  .walk (fun v => match v.sigView? d with
    | some s => .ok s
    | none =>
      let parts := (v.decl? d).elim [] Decl.parts
      .error (((parts.map (Front.Item.type d)).find? fun i => i.failed (v.item i)).getD (.type d .result)))
    fun m h => by
      split at h
      · rename_i s e; rw [Front.sigView_same m e]; exact h
      · cases h

def text (n : NameId) : J σ String := .fact (.text n)

def named (n : NameId) (s : String) : J σ Bool := do return (← text n) == s

/-! ## Names in one scope -/

/-- The declaration among whose members `d` counts. The cases of an enum without a name
are members of the class around it (§2.1.4 point 1). -/
def scopeOf (e : Decl) : J σ (Option DeclId) := do
  let some p := e.parent | return none
  match ← decl? p with
  | some { kind := .enum_, name := none, parent := some c, .. } => return some c
  | _ => return some p

/-- §2.2.1, §2.1.2.1, §2.1.4, §2.1.4.2: each name once, among the members of a class, a
struct or an interface, the cases of an enum and the fields of a case. -/
def unique_2_2_1 (d : DeclId) (e : Decl) : J σ Unit := do
  let some n := e.name | return
  let some p ← scopeOf e | return
  match ← .fact (.named p n) with
  | [] => return
  | first :: _ =>
    if first != d then .refuse (.duplicate n) (← placeOf d) [.code (← placeOf first)]

/-- §2.1.1.2: the constructors of the sums of the language, which a `class_name` would hide
in the whole project. `languageType` has the types and the constraints. -/
def sums : List String := ["Some", "Ok", "Err", "Finished", "Cancelled"]

/-- §2.1.1.2, §7.3.2.1: a `class_name` is the only meaning that the project, the engine and
the language give the name. Two files that share one both get the error. An enum, a constant
or a function of the engine is no reason: the point has the list. -/
def taken_2_1_1_2 (d : DeclId) (e : Decl) : J σ Unit := do
  let some n := e.name | return
  if e.parent.isSome then return
  let at_ ← placeOf d
  let s ← text n
  if (Front.languageType s).isSome || sums.contains s || ofPrelude s then .refuse (.taken n) at_
  let others := (← .fact (.global n)).filter fun
    | .decl o => o != d
    | .autoload _ | .host _ => true
    | .enum_ _ | .const .. | .utility _ => false
  if others.isEmpty then return
  let mut also := []
  for o in others do
    match o with
    | .decl o => also := also ++ [.code (← placeOf o)]
    | .autoload _ => also := also ++ [.autoload n]
    | _ => pure ()
  .refuse (.taken n) at_ also
where
  /-- The two types that the language declares itself (§2.6.1). No file of the project shows
  them, so nothing points there. -/
  ofPrelude (s : String) : Bool := s == "ConversionError" || s == "CancelReason"

/-- It is a type or names one: a nested type, or an alias (§2.3.7). -/
def isType (d : DeclId) (e : Decl) : J σ Bool := do
  if e.kind matches .cls | .struct_ | .iface | .enum_ then return true
  if e.kind != .const || e.typed then return false
  match ← .item (.alias d none) with
  | .named _ => return true
  | .value => return false
  | .failed => .stop (.item (.alias d none))

/-- §2.3.6: each name once among the type parameters of a declaration. -/
def params_2_3_6 (d : DeclId) (h : Head) : J σ Unit :=
  .each <| h.typeParams.zipIdx.map fun (p, i) => do
    let n := p.name.name
    match (h.typeParams.take i).find? (·.name.name == n) with
    | some q => .refuse (.duplicate n) (nameIn d p.loc.id) [.code (nameIn d q.loc.id)]
    | none => return

/-- §2.3.6: a type parameter against the other types of its level, which are those that the
declaration has as members and those that a class inherits. The error stands at a member of its
own, and for an inherited one at the parameter. The type parameters of a function have the level
of its body, whose check compares the names there. -/
def level_2_3_6 (d : DeclId) (e : Decl) (h : Head) : J σ Unit := do
  if e.kind matches .cls | .struct_ | .iface | .enum_ then
    .each <| h.typeParams.map fun p => do
      let n := p.name.name
      let at_ := nameIn d p.loc.id
      for m in ← .fact (.named d n) do
        let some o ← decl? m | return
        if ← isType m o then .refuse (.duplicate n) (← placeOf m) [.code at_]
      if e.kind == .cls then
        match ← .item (.base d) with
        | none => .stop (.item (.base d))
        | some b =>
          match ← inherited n (← walkBound) b.cls (b.args.map plain) with
          | some (.script m o _) => if ← isType m o then .refuse (.duplicate n) at_ [.code (← placeOf m)]
          | some (.host _ (.enum_ _)) | some (.host _ (.cls _)) => .refuse (.duplicate n) at_
          | _ => return

/-! ## `new`, `_init` and `_static_init` -/

/-- It is a method of a class, and called `s`. -/
def isMethod (e : Decl) (s : String) : J σ Bool := do
  let some n := e.name | return false
  let some p := e.parent | return false
  if e.kind != .func || !(← named n s) then return false
  return (← decl? p).any (·.kind == .cls)

/-- §2.2.2: no method of a class or an interface is called `new`. -/
def new_2_2_2 (d : DeclId) (e : Decl) : J σ Unit := do
  let some n := e.name | return
  let some p := e.parent | return
  if e.kind == .func && (← named n "new") then
    if (← decl? p).any fun o => o.kind == .cls || o.kind == .iface then .refuse (.reserved n) (← placeOf d)

/-- Without one of the modifiers that it cannot have. -/
def without (d : DeclId) (not_ : List (Bool × Modifier)) : J σ Unit := do
  let at_ ← placeOf d
  .each <| not_.map fun (has, m) => if has then .refuse (.modifier m false) at_ else pure ()

/-- §2.2.2, §2.7.1.1: `_init` belongs to the object, runs to its end and gives nothing. -/
def init_2_2_2 (d : DeclId) (e : Decl) : J σ Unit := do
  if ← isMethod e "_init" then
    .each
      [ without d [(e.static, .static), (e.async, .async), (← marked e "abstract", .abstract),
          (!e.typeParams.isEmpty, .typeParams)],
        do
          let t ← result d
          if t.ty != .void then .refuse (.signature t.ty .void) (← placeOf d) ]
where
  marked (e : Decl) (s : String) : J σ Bool := do return e.annotations.contains (← .fact (.name s))
  result (d : DeclId) : J σ View := do
    match ← .item (.type d .result) with
    | some t => return t
    | none => .stop (.item (.type d .result))

/-- §2.2.2, §2.7.1.1: `_static_init` is static, takes nothing, runs to its end and gives
nothing. -/
def staticInit_2_2_2 (d : DeclId) (e : Decl) : J σ Unit := do
  if ← isMethod e "_static_init" then
    let at_ ← placeOf d
    .each
      [ if e.static then pure () else .refuse (.modifier .static true) at_,
        without d [(e.async, .async), (!e.typeParams.isEmpty, .typeParams)],
        do
          -- Whether it is `async` has its own error.
          let is := { (← sigOf d).sig with async := false }.ty
          if is != wants then .refuse (.signature is wants) at_ ]
where
  wants : Ty := .func false [] [] none .void

/-! ## The number of a case -/

/-- §2.1.4.1: the number of a case for which none is written, one more than the case before it
has. This is the answer to `const c`, as a written number is. -/
def number_2_1_4_1 (c : DeclId) : J σ Int64 := do
  match (← ofFacts (·.casesBefore c) fun _ _ f => by simp only [DeclView.casesBefore, DeclView.decl?, f]).getLast? with
  | none => return 0
  | some b =>
    match ← .item (.const b) with
    | .value (.int k) => if k == Int64.maxValue then .refuse .enumOverflow (← placeOf c) else return k + 1
    -- The number of a case is an `int`, or the call for it has failed (§2.1.4).
    | _ => .stop (.item (.const b))

/-! ## All of them -/

/-- What is checked of the declaration `d`. -/
def rules (d : DeclId) (e : Decl) (s : Source) : List (J σ Unit) :=
  [unique_2_2_1 d e, taken_2_1_1_2 d e, params_2_3_6 d s.head, level_2_3_6 d e s.head,
   new_2_2_2 d e, init_2_2_2 d e, staticInit_2_2_2 d e]

end

/-- Nothing has to be remembered from one rule to the next. -/
instance : Info Unit where
  le _ _ := True
  refl _ := trivial
  trans _ _ := trivial

def declaration (d : DeclId) (e : Decl) (s : Source) : Judge Unit Unit := .each (rules d e s)

/-- **No rule on declarations makes a second error.** -/
theorem declaration_quiet (d : DeclId) (e : Decl) (s : Source) :
    Quiet fun v => ((declaration d e s).run v ()).2 :=
  fun _ _ h => (declaration d e s).quiet h trivial

end Check
