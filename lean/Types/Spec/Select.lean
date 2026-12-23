import Types.Ty

/-
Which member a class may declare again (02 §2.2.2, §2.6.3 item 2), and which
method a call runs (02 §2.6.3 items 2 and 3). Both rules are functions.
-/

namespace Types

/-! ## Declaring again -/

/-- What a class says about a name, as far as it matters to the classes below. -/
inductive MemberSort where
  | method | static
  /-- A method of the engine that the engine calls, such as `_process`. -/
  | hook
  /-- Any other method of the engine. -/
  | native
  | init | staticInit
  | field | property | constant | enumCase | signal | nested
  deriving DecidableEq, Repr

/-- A class may declare `below` under a name that a class above has for `above`. -/
def MemberSort.again : (above below : MemberSort) → Bool
  | .method, .method | .hook, .method | .static, .static | .init, .init | .staticInit, .staticInit => true
  | _, _ => false

/-! ## Finding the method -/

/-- What a class declares of a method: whether it is static, and whether it has a
body. An abstract method and a hook of the engine have none. -/
structure MethodFacts where
  static : Bool := false
  body : Bool := true
  deriving DecidableEq, Repr

/-- A class with those above it, from the lowest. Each says what it declares
itself. -/
abbrev Chain (C : Type) := List (C × (NameId → Option MethodFacts))

/-- The nearest class that declares the method. -/
def Chain.find {C : Type} (cs : Chain C) (m : NameId) : Option (C × MethodFacts) :=
  cs.findSome? fun c => (c.2 m).map (c.1, ·)

/-- How a call names its method. -/
inductive Named (C : Type) where
  /-- `C.m()`. -/
  | ofClass (cs : Chain C)
  /-- `x.m()`, and `self.m()`. -/
  | ofValue
  /-- `m()`. -/
  | bare
  /-- `super.m()`, and `super()` within `m`. -/
  | above

/-- What a call stands in. A closure is like what it stands in. -/
inductive CallSite where
  /-- A method of an object, the first value of a member, or an accessor. -/
  | object
  /-- A static method, or an accessor of a static property. -/
  | static
  /-- What runs once, for its own class: the first value of a static variable, and
  `_static_init`. -/
  | once
  deriving DecidableEq, Repr

/-- The class whose method `m` runs, or `none` where the call is refused.
`written` are the classes from the one in which the call is written, and
`actual` from the one that the object really is of; without an object it says
nothing. `again`: a class of the project below the one in which the call is
written declares `m` again. -/
def callee {C : Type} (written actual : Chain C) (place : CallSite) (again : Bool) (n : Named C) (m : NameId) : Option C :=
  let onlyStatic (cs : Chain C) := (cs.find m).filter fun f => f.2.static
  match n with
  | .ofClass cs => (onlyStatic cs).map (·.1)
  | .ofValue => (actual.find m).map (·.1)
  | .bare => match place with
    | .object => (actual.find m).map (·.1)
    | .static => if again then none else (onlyStatic written).map (·.1)
    | .once => (onlyStatic written).map (·.1)
  | .above => ((if place ≠ .object then onlyStatic written.tail else Chain.find written.tail m).filter (·.2.body)).map (·.1)

end Types
