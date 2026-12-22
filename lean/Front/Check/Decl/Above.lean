import Front.Check.Decl.Names
import Front.Check.Member

/-
A member against the classes above its own (§2.2, §2.6.3): no name a second time, but for a
method that overrides one and serves whoever calls that.
-/

namespace Check
open Out Types
open Front (DeclView Decl DeclKind HostMember)

section
variable {σ : Type} [Info σ]

/-- A method that a class below can override. -/
def isInstance (e : Decl) : Bool := e.kind == .func && !e.static

/-- The scope of `d` at `args`. -/
def argsAt (d : DeclId) (args : List View) : J σ (Subst Unit) := do
  return (← paramsAt d).zip (args.map TyN.ty)

/-- The nearest member `n` above the class `c`, with the type arguments that `c` gives. -/
def aboveOf (c : DeclId) (n : NameId) : J σ (Option Member) := do
  match ← .item (.base c) with
  | none => .stop (.item (.base c))
  | some b => inherited n (← walkBound) b.cls (b.args.map plain)

/-! ## The hooks of the engine

The engine calls them on every object. Its description of the classes does not have them
(engine 6b1d992 core/object/object.cpp:1995-2041, core/extension/extension_api_dump.cpp:1028),
so no fact does. -/

/-- §6.3.2. -/
def hooks : List (String × FuncSig) :=
  let name : Ty := .builtin .stringName
  let hook (req : List Ty) (ret : Ty) : FuncSig := { async := false, req, opt := [], rest := none, ret }
  [("_get", hook [name] .variant), ("_set", hook [name, .variant] (.builtin .bool)),
   ("_get_property_list", hook [] (.array (.builtin .bareDict))),
   ("_validate_property", hook [.builtin .bareDict] .void),
   ("_property_can_revert", hook [name] (.builtin .bool)), ("_property_get_revert", hook [name] .variant),
   ("_notification", hook [.builtin .int] .void)]

/-- A signature that the language or the engine fixes, of value types alone. -/
def Said.fixed (s : FuncSig) : Said where
  kind v := v.known [] (.method ⟨[], s⟩ false)
  same h := by
    rcases Front.known_same h [] (.method ⟨[], s⟩ false) with u | ⟨a, b, c⟩
    · exact .inl u
    · exact .inr ⟨a.trans b.symm, by rw [a]; exact c⟩

/-! ## The rules -/

/-- §2.2.2, §2.6.3.1, §2.6.3.2, §6.2.1, §6.3.1.4, §6.3.2.3: a class has each name of the classes
above it once, those of the engine too. Only an instance method can have it again, which then
has to do what the one above promises; a method of the engine only if it is virtual. Nothing of
this holds for `_init` and `_static_init`, which each class has for itself. A second member of
the name in the class has its error for that. -/
def above_2_2_2 (d : DeclId) (e : Decl) : J σ Unit := do
  let some n := e.name | return
  let some c ← scopeOf e | return
  if !(← decl? c).any (·.kind == .cls) then return
  if (← named n "_init") || (← named n "_static_init") then return
  if (← .fact (.named c n)).head? != some d then return
  let at_ ← placeOf d
  let mine : SaidAt := ⟨.script c d e, []⟩
  match ← aboveOf c n with
  | some (.script m o args) =>
    let there := [.code (← placeOf m)]
    let some p := o.parent | return
    if isInstance e && isInstance o then does c n mine ⟨.script p m o, ← argsAt p args⟩ at_ there
    else .refuse (.inherited n) at_ there
  | some (.host _ m) =>
    if !(isInstance e && isVirtual m) then .refuse (.inherited n) at_
    else if ← named n "_iter_get" then
      -- The engine takes any value from it.
      match m, ← .item (.type d .result) with
      | .method f, some r => does c n mine ⟨.host (.method (if r.ty = .void then f else { f with result := r })), []⟩ at_ []
      | _, _ => .stop (.item (.type d .result))
    else does c n mine ⟨.host m, []⟩ at_ []
  | none =>
    if isInstance e then
      let s ← text n
      if let some h := hooks.lookup s then does c n mine ⟨.fixed h, []⟩ at_ []
where
  isVirtual : HostMember → Bool
    | .method f => f.virtual && !f.static
    | _ => false

end

end Check
