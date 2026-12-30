module

public import Front.Check.Scene
public import Front.Check.Engine

public section

/-
Names of members in strings (§7.1.2): `obj.call("go", 1)`, `obj.set("hp", 3)`,
`tween.tween_property(node, "position:x", ...)`. `Front.HostFunc.names` says which arguments of
the engine's functions are such names.

A literal is checked by the static type of its object. What can be told for certain is little: an
object may be of a class below, or have a script, that has more names. So a name that nothing
declares is right, and what is wrong is

- a name that a script's class declares, and by which the engine does not find it (§6.3.1);
- arguments, or a value, that the method, the signal or the property of that name does not take;
- a part of a path that the type before it does not have.

The arguments go in as from the engine (§6.1.2 point 1), so what counts is their value, where it
is written, or the type that they have before they become a `Variant`.
-/

namespace Check.ByName
open Types Out
open Front (HostFunc HostMember NameArg ConstVal)
open Engine (Arg)

/-- What a literal is worth. -/
def worth : Syntax.Literal → Option ConstVal
  | .int v => some (.int v)
  | .float b => some (.float b)
  | .string s => some (.string s)
  | .stringName s => some (.stringName s)
  | .nodePath s => some (.nodePath s)
  | .bool b => some (.bool b)
  | .null | .none => some .none
  | .twoTo63 => none

section
variable (c : Cx) (n : UInt32)

/-- The engine finds the declaration by its name, though not as what is asked for. -/
def isPublic (e : Front.Decl) : Judge St Bool := do return (← isShown e) || (← isExport e)

/-- Of the class of a value of the type `of`, itself or inherited. -/
def member (of : View) (x : NameId) : Judge St (Option Member) := do
  match of with
  | .cls k args => inherited x (← walkBound) k args
  | .packedScene _ => inherited x 0 (.engine Front.Word.PackedScene) []
  | _ => return none

/-- `x` stands for the declaration `d`, which the engine does not find by it. -/
def hidden (at_ : Place) (x : NameId) (d : DeclId) : Judge St Unit := do
  .report ⟨.notByName x, .code at_, [.code (← placeOf d)]⟩

/-- So many arguments go on, of the types that `type` gives, and `first` is the place of the
first in the call. -/
def shape (least : Nat) (most : Option Nat) (type : Nat → Judge St (Option View)) (first : Nat) (passed : Option Nat) :
    Judge St (List (Nat × Meant)) := do
  let some k := passed | return []
  if k < least || most.any (· < k) then
    .report ⟨.argCount least most k, .code (c.at_ n), []⟩
    return []
  return (← (List.range k).mapM fun i => return (← type i).map fun t => (first + i, .goes t)).filterMap id

/-- The method `x` of an `of`, which gets `passed` arguments. -/
def method (at_ : Place) (of : View) (x : NameId) (first : Nat) (passed : Option Nat) (rpc : Bool) : Judge St (List (Nat × Meant)) := do
  let on (o : Check.Origin) := shape c n o.least (if o.hasRest then none else some o.fixedCount) (argAt [] · o) first passed
  match ← member of x with
  | some (.host _ (.method f)) => on (.host f)
  | some (.script d e args) =>
    match ← openedBy (← walkBound) d e args with
    | some o => on o
    | none =>
      if rpc && e.kind == .func then .report ⟨.notRpc x, .code at_, [.code (← placeOf d)]⟩
      else if e.kind == .func || !(← isPublic e) then hidden at_ x d
      return []
  | _ => return []

/-- The signal `x` of an `of`. -/
def signal (at_ : Place) (of : View) (x : NameId) (first : Nat) (passed : Option Nat) : Judge St (List (Nat × Meant)) := do
  match ← member of x with
  | some (.host _ (.signal (.signal _ ts))) => shape c n ts.length (some ts.length) (fun i => pure ts[i]?) first passed
  | some (.script d e args) =>
    if !(← isPublic e) then
      hidden at_ x d
      return []
    if e.kind != .signal then return []
    let some o := e.parent | return []
    let scope := (← paramsAt o).zip args
    shape c n e.params.length (some e.params.length) (fun i => do
      match ← .item (.type d (.param i)) with
      | none => .stop (.item (.type d (.param i)))
      | some t => return some (t.subst scope)) first passed
  | _ => return []

/-- The type at the end of a path that goes on from a `t`; none where the types do not tell. -/
def along (at_ : Place) : View → List String → Judge St (Option View)
  | t, [] => return some t
  | .builtin b, s :: rest => do
    -- Any name can be a key.
    if b == .bareDict then return none
    let x ← .fact (.name s)
    match ← .fact (.hostMember (.builtin b) x) with
    | some (_, .prop get ..) => along at_ get rest
    | _ =>
      .report ⟨.noMember x (some (.builtin b)), .code at_, []⟩
      return none
  | _, _ => return none

/-- The property that `path` names on an `of`. `value` is the place of the argument that goes
into it. -/
def property (at_ : Place) (of : View) (path : String) (isPath : Bool) (value : Option Nat) : Judge St (List (Nat × Meant)) := do
  let .cls k _ := of | return []
  -- With a hook any name can be one.
  for hook in ["_get", "_set"] do
    if let some (.script ..) ← member of (← .fact (.name hook)) then return []
  let first :: rest := (if isPath then (path.splitOn ":").dropWhile (·.isEmpty) else [path]) | return []
  let into (t : Option View) : List (Nat × Meant) := match value, t with
    | some i, some t => [(i, .goes t)]
    | _, _ => []
  let script := match k with | .script d => some (.script d) | _ => none
  match ← slotAt ⟨← nativeOf (← walkBound) k, script⟩ first with
  | .value _ t => return into (← along at_ t rest)
  | .host (.prop get set ..) =>
    let t ← along at_ get rest
    return into (if rest.isEmpty then set else t)
  | .hidden why d =>
    .report ⟨why, .code at_, [.code (← placeOf d)]⟩
    return []
  | .lacks x t =>
    .report ⟨.noMember x (some t), .code at_, []⟩
    return []
  | .host _ | .unknown | .missing => return []

/-- The member that `text` names on an `of`, as `a` says. -/
def one (a : NameArg) (at_ : UInt32) (text : String) (of : View) (first : Nat) (passed : Option Nat) (rpc : Bool := false) : Judge St (List (Nat × Meant)) := do
  match a.kind with
  | .method => method c n (c.at_ at_) of (← .fact (.name text)) first passed rpc
  | .signal => signal c n (c.at_ at_) of (← .fact (.name text)) first passed
  | .property => property (c.at_ at_) of text a.path a.value

/-- What the names in the arguments of a call of `f` say of its other arguments. `of` is the
type of the receiver. The names on it are checked here; those on another argument once that is
worked out (`argument`). -/
def names (f : HostFunc) (of : View) (args : List Arg) (rpc : Bool) : Judge St (List (Nat × Meant)) := do
  let mut found := []
  for a in f.names do
    if a.query then continue
    let some x := args[a.index]? | continue
    let some text := x.text | continue
    match a.target with
    | some i => found := found ++ [(i, .object a x.node text)]
    | none =>
      -- Whatever stands behind the parameters goes on to the member.
      let passed := if f.rest.isSome then some (args.length - f.params.length) else none
      found := found ++ (← one c n a x.node text of f.params.length passed rpc)
  return found

/-- `Callable(obj, "name")` and `Signal(obj, "name")`. -/
def ofPair (b : Builtin) (args : List Arg) : List (Nat × Meant) :=
  let kind : Option Front.NameKind := match b with | .bareCallable => some .method | .bareSignal => some .signal | _ => none
  match kind, args with
  | some kind, [_, x] => x.text.toList.map fun s =>
    (0, .object { index := 1, target := some 0, kind, query := false, path := false, value := none } x.node s)
  | _, _ => []

/-- A value of the type `s` goes to a place of the type `t`, where only the value tells
whether it can. -/
def goes (at_ : Place) (s t : View) : Judge St Unit := do
  if !mayGo s.ty t.ty then .report ⟨.mismatch s.ty t.ty, .code at_, []⟩
  else if Check.isObject s.ty && Check.isObject t.ty then
    .demand (Front.mayMeet c.Δ s.ty t.ty) (.mismatch s.ty t.ty) at_

/-- The argument `x`, once it is worked out and before it becomes what its place wants. -/
def argument (i : Nat) (x : Arg) (meant : List (Nat × Meant)) : Judge St Unit :=
  .each <| (meant.filter (·.1 == i)).map fun (_, what) => do
    match what, x.literal.bind worth with
    | .goes t, some v =>
      -- A path is no node to the engine.
      if let some why ← misfit ⟨[], false⟩ true t.ty v then .report ⟨why, .code (c.at_ x.node), []⟩
      else if v matches .nodePath _ then if Check.isObject t.ty then
        .report ⟨.mismatch (.builtin .nodePath) t.ty, .code (c.at_ x.node), []⟩
    | .goes t, none =>
      if let .val s ← look (.got x.node) then goes c (c.at_ x.node) s t
    | .object a at_ text, _ =>
      if let .val s ← look (.got x.node) then let _ ← one c n a at_ text s 0 none

end

end Check.ByName
