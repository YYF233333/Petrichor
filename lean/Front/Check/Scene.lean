import Front.Check.Decl.Host
import Front.Check.Decl.Omitted
import Front.Check.Decl.Arguments

/-
Scenes, resources and autoloads against the scripts (§6.6.1, §7.1.2): whether each script can
stand on its object, what is stored for it, what it still lacks, and what connections and
animations name.

A file comes as it opens, with every scene in it put together (`Front.Saved`), so nothing
here knows of inheritance or instances. A file that is only put into others may leave a value
open: the check of the outermost one finds it if it is still open there.

What nobody knows is a matter of the single object (`SavedObject.unsure`). A model that nobody
has read takes no check from the nodes beside it.

An engine class can have properties that nothing declares: a `GridMap` takes `data`, every
`Control` its `theme_override_colors/font_color`. So nothing is said of a stored name that no
script has either (§7.1.2).
-/

namespace Check
open Out Types
open Front (DeclView Decl ConstVal HostMember Saved SavedObject SavedConnection SavedUse SavedRole NodeClass Part Unsure)

/-! ## Values

§6.1.2 point 1: a stored value goes into its place as one of a type that is known only at run time
does. -/

/-- A number without a fraction, in the range of `int`. -/
def wholeNumber (bits : UInt64) : Option Int64 :=
  let x := Float.ofBits bits
  if x.floor == x && -9223372036854775808.0 ≤ x && x < 9223372036854775808.0 then some x.toInt64 else none

/-- §3.1.1 point 2, between value types: `a` goes into `b` as another value. -/
def widens (a b : Builtin) : Bool :=
  match a, b with
  | .int, .float | .vector2i, .vector2 | .vector3i, .vector3 | .vector4i, .vector4 | .rect2i, .rect2
  | .string, .stringName | .stringName, .string | .string, .nodePath | .nodePath, .string => true
  | _, _ => false

/-- §6.1.2 point 2: the type that a container notes for its elements; none for a `Variant`. -/
def label : Ty → Option Ty
  | .variant => none
  | .option t => label t
  | .enum_ .. => some (.builtin .int)
  | .array _ => some (.builtin .bareArray)
  | .dict .. => some (.builtin .bareDict)
  | .cls c _ => some (.cls c [])
  | t => some t

def isObject : Ty → Bool
  | .cls .. | .iface .. | .packedScene _ => true
  | .option t => isObject t
  | _ => false

/-- The label `l` is that of elements of type `t`. Of an interface the engine notes no more than some
class. A container without a label can still get one: the engine puts the nodes of a stored
array into the array that the variable has (engine 6b1d992 scene/resources/packed_scene.cpp:684-696). -/
def sameLabel (l : Option View) (t : Ty) : Bool :=
  match l with
  | none => label t == none || isObject t
  | some l =>
    match label t with
    | some (.iface ..) => isObject l.ty
    | some (.packedScene _) => isObject l.ty
    | w => label l.ty == w

section
variable {σ : Type} [Info σ]

/-! ## Objects -/

/-- What the file tells of its objects. -/
structure InFile where
  objects : List SavedObject
  /-- `Saved.partial_` is not set: a path that leads to nothing here leads to nothing. -/
  whole   : Bool

/-- A file that does not tell what its gaps bear on can have them at any object. Only the class beside a script counts
as known all the same. -/
def InFile.of (s : Saved) : InFile where
  objects := if !s.partial_ then s.objects else
    s.objects.map fun o => { o with unsure := ⟨o.unsure.native || o.cls.script.isNone, true, true⟩ }
  whole := !s.partial_

/-- The object can have members that nobody knows. -/
def classUncertain (o : SavedObject) : Bool := o.unsure.native || o.unsure.script && o.cls.script.isNone

/-- The file itself gives the object its class or its script. -/
def InFile.owns (k : InFile) (i : Nat) : Bool := (k.objects[i]?).any (·.own)

def typeOfClass (c : NodeClass) : Ty := .cls (c.script.getD (.engine c.native)) []

/-- The object is a `t`, by its script or by the class that the engine gives it. -/
def isA (c : NodeClass) (t : Ty) : J σ Bool := do
  if let some s := c.script then
    if ← below [] (.cls s []) t then return true
  below [] (.cls (.engine c.native) []) t

/-- The object is certainly none. For a class of the engine that rests on the one that the engine gives it, as a script
stands on no other than the one it extends and those below that (`refusal`). For all else it rests on the script. -/
def isNot (c : NodeClass) (unsure : Unsure) (t : Ty) : J σ Bool := do
  let open_ := match t with
    | .cls (.engine _) _ => unsure.native
    | _ => unsure.script && c.script.isNone
  if open_ then return false
  return !(← isA c t)

/-- The class of this language on the object. -/
def ownClass (c : NodeClass) : J σ (Option (DeclId × Decl)) := do
  let some (.script d) := c.script | return none
  return (← decl? d).map (d, ·)

/-- The class of the engine under `c`. -/
def nativeOf (k : Nat) (c : ClassRef) : J σ NameId :=
  ascend (fun _ _ _ => pure (.on ())) (fun _ _ _ => pure ()) (fun _ => ofHost k) k () c []
where
  /-- Above a script of another language. -/
  ofHost : Nat → ClassRef → J σ NameId
    | _, .engine n => return n
    | 0, _ => return Front.Word.Object
    | k + 1, c => do
      match ← .fact (.hostClass c) with
      | some { base := some b, .. } => ofHost k b
      | _ => return Front.Word.Object

/-! ## The value of a type -/

def casesOf (e : DeclId) : J σ (List (NameId × DeclId)) :=
  ofFacts (·.membersOf e .case) fun _ _ f => by simp only [DeclView.membersOf, Front.decl_same f, f]

/-- What a file that is stored as a value holds, as far as it is known. -/
def fileIs (file : UInt32) (t : Ty) : J σ (Option Ty) := do
  let wrong (c : NodeClass) : J σ (Option Ty) := do return if ← isA c t then none else some (typeOfClass c)
  match ← .fact (.resource none (← .fact (.path file))) with
  | .missing | .unknown | .script _ => return none
  | .scene root =>
    let scene : Ty := (root.map fun c => .packedScene (.cls c [])).getD (.cls (.engine Front.Word.PackedScene) [])
    match t, root with
    | .packedScene _, none => return none
    | _, _ => return if ← below [] scene t then none else some scene
  | .other native script => wrong ⟨native, script⟩

/-- `v`, which is no container of a type like `t`, in a place of type `t`: what it is if it does not fit.
With `turns` it can become another value on the way. -/
def single (k : InFile) (turns : Bool) (t : Ty) (v : ConstVal) : J σ (Option Ty) := do
  let value (b : Builtin) : Option Ty :=
    if t == .builtin b then none
    else match t with
      | .builtin c => if turns && widens b c then none else some (.builtin b)
      | _ => some (.builtin b)
  let number (n : Int64) (is : Builtin) : J σ (Option Ty) := do
    match t with
    | .enum_ (.script e) _ =>
      for (_, c) in ← casesOf e do
        match ← .item (.const c) with
        | .value (.int m) => if m == n then return none
        | _ => .stop (.item (.const c))
      return some (.builtin is)
    | .enum_ (.engine ..) _ => return none
    | _ => return value is
  match t, v with
  | .variant, _ => return none
  | _, .none => return some (.option t)
  | _, .bool _ => return value .bool
  | _, .int n => number n .int
  | _, .float x =>
    match t, turns, wholeNumber x with
    | .builtin .int, true, some _ => return none
    | .enum_ .., true, some n => number n .float
    | _, _, _ => return value .float
  | _, .string _ => return value .string
  | _, .stringName _ => return value .stringName
  | _, .nodePath _ => return if isObject t && !k.whole then none else value .nodePath
  | _, .value b => return value b
  | _, .resource file => fileIs file t
  | _, .object i =>
    match k.objects[i]? with
    | some o => return if ← isNot o.cls o.unsure t then some (typeOfClass o.cls) else none
    | none => return none
  | .builtin .bareArray, .array .. | .builtin .bareDict, .dict .. => return none
  | _, .array of _ => return some (match of with | some e => .array e.ty | none => .builtin .bareArray)
  | _, .dict of _ => return some (match of with | some (a, b) => .dict a.ty b.ty | none => .builtin .bareDict)
  -- No file stores these.
  | _, .later | _, .some _ | _, .enum_ .. | _, .ok _ | _, .err _ | _, .fields .. | _, .parts .. => return none

/-- Why the first part of `v` that does not fit a place of type `t` does not. The elements of a container
go in as they are (§6.1.2 point 1). -/
def misfit (k : InFile) (turns : Bool) : Ty → ConstVal → J σ (Option Issue)
  | .option _, .none => return none
  | .option u, .some v => misfit k turns u v
  | .option u, v => misfit k turns u v
  | .array e, .array of vs => do
    if !sameLabel of e then
      return some (.mismatch (match of with | some l => .array l.ty | none => .builtin .bareArray) (.array e))
    for v in vs do
      if let some x ← misfit k false e v then return some x
    return none
  | .dict a b, .dict of kvs => do
    if !(sameLabel (of.map (·.1)) a && sameLabel (of.map (·.2)) b) then
      return some (.mismatch (match of with | some (x, y) => .dict x.ty y.ty | none => .builtin .bareDict) (.dict a b))
    for (x, y) in kvs do
      if let some x ← misfit k false a x then return some x
      if let some y ← misfit k false b y then return some y
    return none
  | t, v => do
    match v with
    -- C++ gives the object, if the path leads to a node.
    | .nodePath path => if isObject t then return if k.whole then some (.noNode path) else none
    | _ => pure ()
    return (← single k turns t v).map (.mismatch · t)

/-! ### For the engine's own properties -/

/-- What the setter of a property takes in place of its own kind (engine 6b1d992
core/variant/variant.cpp:560, asked at core/variant/variant_caster.h:165). -/
def turnsInto (a b : Builtin) : Bool :=
  let packed (b : Builtin) : Bool := b.elem?.isSome
  a == b || match a, b with
    | .int, .bool | .float, .bool | .bool, .int | .float, .int | .bool, .float | .int, .float
    | .nodePath, .string | .stringName, .string | .string, .stringName | .string, .nodePath
    | .vector2i, .vector2 | .vector2, .vector2i | .vector3i, .vector3 | .vector3, .vector3i
    | .vector4i, .vector4 | .vector4, .vector4i | .rect2i, .rect2 | .rect2, .rect2i
    | .transform3D, .transform2D | .transform2D, .transform3D | .quaternion, .transform3D | .basis, .transform3D
    | .projection, .transform3D | .transform3D, .projection | .basis, .quaternion | .quaternion, .basis
    | .string, .color | .int, .color => true
    | .bareArray, b => packed b
    | a, .bareArray => packed a
    | _, _ => false

/-- The kind of a value in the engine; none for an object, for nothing, and where it is not known. -/
def kindOf : ConstVal → Option Builtin
  | .bool _ => some .bool
  | .int _ => some .int
  | .float _ => some .float
  | .string _ => some .string
  | .stringName _ => some .stringName
  | .value b => some b
  | .array .. => some .bareArray
  | .dict .. => some .bareDict
  | _ => none

/-- The property of type `t` cannot take `v`, whose kind it is. Of what class an object is, and of what
type the elements of a container are, the setter itself sees to. -/
def engineMisfit : Ty → ConstVal → Option Issue
  | .option t, v => engineMisfit t v
  | t, v => match kindOf v with
    | none => none
    | some a =>
      let takes : Bool := match t with
        | .builtin b => turnsInto a b
        | .enum_ .. => turnsInto a .int
        | .array _ => turnsInto a .bareArray
        | .dict .. => a == .bareDict
        | .cls .. | .packedScene _ => false
        | _ => true
      if takes then none else some (.mismatch (.builtin a) t)

/-! ## Members by their names -/

inductive ByName where
  /-- Of a script of this language, at the arguments of its class. -/
  | script (d : DeclId) (e : Decl) (args : List View)
  | host (m : HostMember)

/-- What the host's classes of the object have under `n`. -/
def hostMemberAt (c : NodeClass) (n : NameId) : J σ (Option HostMember) := do
  let own := (← .fact (.hostMember (.cls (.engine c.native)) n)).map (·.2)
  let some r := c.script | return own
  match ← .fact (.hostMember (.cls r) n) with
  | some (_, .unknown) => return own <|> some .unknown
  | some (_, m) => return some m
  | none => return own

/-- The member that the object has under `n`: its script's, or that of the class it really is.
`HostMember.unknown` if neither has one and it has a script that nobody knows the members of. -/
def memberAt (c : NodeClass) (n : NameId) : J σ (Option ByName) := do
  if let some (d, _) ← ownClass c then
    if let some (.script m x args) ← inherited n (← walkBound) (.script d) [] then return some (.script m x args)
  return (← hostMemberAt c n).map .host

/-- A property as the host sees it. -/
inductive Property where
  /-- Of a script, with the fields that the name goes through, and the type at its end. -/
  | value (ds : List DeclId) (t : View)
  /-- A variable of a script that the host does not find (§6.3.1). -/
  | hidden (n : NameId) (d : DeclId)
  /-- A part that is not in the type before it. -/
  | lacks (n : NameId) (of : Ty)
  | host (m : HostMember)
  /-- Neither the script nor the engine's class declares it. -/
  | missing
  | unknown
  deriving DecidableEq

/-- The rest of a name through the fields of a struct. -/
def slotIn (ds : List DeclId) (t : View) : List String → J σ Property
  | [] => return .value ds t
  | s :: rest => do
    let n ← .fact (.name s)
    if let .struct_ d args := t then
      if let some (_, f) := (← fieldsOf d).find? (·.1 == n) then
        match ← .item (.type f .value) with
        | none => .stop (.item (.type f .value))
        | some u => return ← slotIn (ds ++ [f]) (u.subst ((← paramsAt d).zip args)) rest
      if let some r ← hidden [d] then .stop r
    return .lacks n t.ty

def isExport (e : Decl) : J σ Bool := do
  return (← notes e).any fun (s, _, _) => (exports.lookup s).any fun x => !(x matches .button)

/-- There is no signal or method `n` on the object, unless something that has an error hides it, or that nobody
knows. -/
def noMember (at_ : Stand) (o : SavedObject) (n : NameId) : J σ Unit := do
  if classUncertain o then return
  if let some (d, _) ← ownClass o.cls then
    if let some r ← hidden [d] then .stop r
  .report ⟨.noMember n (some (typeOfClass o.cls)), at_, []⟩

/-- What `key` names on the object (§6.3.1, §6.5.1). A variable that the host does not find leaves the
name to the engine's class, if that has it. -/
def slotAt (c : NodeClass) (key : String) : J σ Property := do
  let first :: rest := key.splitOn "/" | return .unknown
  let n ← .fact (.name first)
  let mut own : Option DeclId := none
  if let some (.script m x args) ← memberAt c n then
    if x.kind == .var && !x.static then
      if (← isExport x) || (← isShown x) then
        match ← .item (.type m .value) with
        | none => .stop (.item (.type m .value))
        | some t =>
          let some o := x.parent | return .unknown
          return ← slotIn [m] (t.subst ((← paramsAt o).zip args)) rest
      own := some m
  let whole ← .fact (.name key)
  if let some m ← hostMemberAt c whole then return .host m
  return match own with | some m => .hidden n m | none => .missing

/-- Names without a slash that nodes of the class take in C++, though ClassDB does not list them:
those of older versions, or any name (engine 6b1d992, `X::_set` of each class X under scene/ and
modules/). -/
def unlisted : List (String × List String) :=
  [("CSGBox3D", ["width", "height", "depth"]), ("GridMap", ["data", "baked_meshes"]),
   ("MultiplayerSpawner", ["_spawnable_scene_count"]), ("TileMap", ["format", "cell_quadrant_size"]),
   ("AnimatedSprite2D", ["frames"]), ("AnimatedSprite3D", ["frames"]), ("AudioListener2D", ["current"]),
   ("AudioListener3D", ["current"]), ("PointLight2D", ["mode"]),
   ("NavigationAgent2D", ["time_horizon", "target_location"]),
   ("NavigationAgent3D", ["time_horizon", "target_location", "agent_height_offset"]),
   ("NavigationLink2D", ["start_location", "end_location"]), ("NavigationLink3D", ["start_location", "end_location"]),
   ("NavigationRegion2D", ["navpoly"]), ("NavigationRegion3D", ["navmesh"]),
   ("TouchScreenButton", ["normal", "pressed"]),
   ("Bone2D", ["auto_calculate_length_and_angle", "length", "bone_angle", "default_length"]),
   ("Skeleton2D", ["modification_stack"]), ("PhysicalBone3D", ["bone_name"]), ("Decal", ["extents"]),
   ("FogVolume", ["extents"]), ("GPUParticlesCollisionBox3D", ["extents"]),
   ("GPUParticlesCollisionSDF3D", ["extents"]), ("GPUParticlesCollisionHeightField3D", ["extents"]),
   ("GPUParticlesAttractorBox3D", ["extents"]), ("GPUParticlesAttractorVectorField3D", ["extents"]),
   ("ReflectionProbe", ["extents"]), ("VoxelGI", ["extents"]),
   ("GeometryInstance3D", ["use_in_baked_light", "use_dynamic_gi"]), ("AnimationMixer", ["libraries"]),
   ("AnimationPlayer", ["method_call_mode", "playback_process_mode", "playback_active"]),
   ("AnimationTree", ["process_callback"]), ("ItemList", ["items"]), ("PopupMenu", ["items"]),
   ("Label", ["valign", "align"]), ("RichTextLabel", ["bbcode_text"]),
   ("TextureRect", ["expand", "ignore_texture_size"]), ("InstancePlaceholder", []), ("MissingNode", []),
   ("OpenXRCompositionLayer", [])]

/-- The object may have the property `s`, though nothing declares it: a name with a slash is one that
the engine makes for the single object, such as `theme_override_colors/font_color`, and code that
answers for names can have any (§7.1.2). -/
def mayHave (c : NodeClass) (s : String) : J σ Bool := do
  if s.contains '/' then return true
  if (← .fact (.hostClass (.engine c.native))).any (·.extension) then return true
  for hook in ["_get", "_set"] do
    let n ← .fact (.name hook)
    if let some (.script ..) ← memberAt c n then return true
    if let some s := c.script then
      if let some (some (.script _), _) ← .fact (.hostMember (.cls s) n) then return true
  for (cls, names) in unlisted do
    if names.isEmpty || names.contains s then
      if ← below [] (.cls (.engine c.native) []) (.cls (.engine (← .fact (.name cls))) []) then return true
  return false

/-- The file puts another script on the object, and with it `find` gives something else than in the
scene inside. If it does not, a mistake about it is one of that scene, and has its error there. -/
def changes {α : Type} [BEq α] (o : SavedObject) (find : NodeClass → J σ α) : J σ Bool := do
  if !o.own then return false
  let some was := o.was | return true
  return (← find was) != (← find o.cls)

/-! ## Scripts on objects -/

/-- What the host finds by a name in the class `c`, itself or inherited, at `args`. -/
def shownNames (k : Nat) (c : DeclId) (args : List View) : J σ (List (String × DeclId)) :=
  ascend look (fun (found, args) c as => do return (found, ← baseArgs args c as)) (fun (found, _) _ => pure found)
    k ([], args) (.script c) []
where
  look : List (String × DeclId) × List View → DeclId → Decl → J σ (Ascent _ _)
  | (before, args), c, _ => do
    let mut found := before
    for m in ← .fact (.members c) do
      let some e ← decl? m | continue
      let some n := e.name | continue
      if ← isExport e then
        match ← .item (.type m .value) with
        | none => .stop (.item (.type m .value))
        | some t =>
          for (leaf, _) in ← leavesOf ((← .fact .counts).datas + 2) (← text n) (t.subst ((← paramsAt c).zip args)) do
            found := found ++ [(leaf, m)]
      else if ← isShown e then found := found ++ [(← text n, m)]
    return .on (found, args)

/-- §2.1.1.5, §2.1.1.6, §5.1.2.2, §6.3.1.4: why the engine cannot put the class `d` on an object of the
engine's class `native`, if it cannot. Where nobody knows that class, what the script says of itself is left. -/
def refusal (d : DeclId) (e : Decl) (native : Option NameId) : J σ (Option (Mount × List Stand)) := do
  let there := [Stand.code (← placeOf d)]
  if ← isAbstract e then return some (.abstract, there)
  if !(← paramsAt d).isEmpty then return some (.generic, there)
  let own ← nativeOf (← walkBound) (.script d)
  if let some native := native then
    if !(← below [] (.cls (.engine native) []) (.cls (.engine own) [])) then return some (.base own native, there)
  if let some (i, _) ← nearestInit (← walkBound) (.script d) [] then
    if (← decl? i).any (·.params.any fun p => !p.optional && !p.rest) then
      return some (.init, [.code (← placeOf i)])
  let some native := native | return none
  if native == own then return none
  let mut clash : List (NameId × DeclId) := []
  for (s, m) in ← shownNames (← walkBound) d [] do
    let n ← .fact (.name s)
    -- What the class that the script extends has is an error where the script declares it.
    if (← .fact (.hostMember (.cls (.engine native)) n)).isSome &&
        (← .fact (.hostMember (.cls (.engine own)) n)).isNone then
      clash := clash ++ [(n, m)]
  if clash.isEmpty then return none
  return some (.clash (clash.map (·.1)), ← clash.mapM fun (_, m) => return Stand.code (← placeOf m))

/-- §6.6.2.3: what the class `d` says of its parent or owner `what`. -/
def relation_6_6_2_3 (at_ : Stand) (d : DeclId) (p : Part) (s : String) (what : NodeClass) (unsure : Unsure := {}) : J σ Unit := do
  if let some (t, there) ← marked p s (← walkBound) d [] then
    if ← isNot what unsure t then .report ⟨.notBelow (typeOfClass what) t, at_, [.code there]⟩

/-- The root of a scene that the project opens: above it is the viewport, and it has no owner. -/
def asRoot_6_6_2_3 (at_ : Stand) (d : DeclId) : J σ Unit :=
  .each [do relation_6_6_2_3 at_ d .parent "parent" ⟨← .fact (.name "Window"), none⟩,
    do
      if let some (_, there) ← marked .owner "owner" (← walkBound) d [] then
        .report ⟨.mount .owner, at_, [.code there]⟩]

/-! ## Fields without a value -/

end

/-- The names `given` fill the place `path` of type `t`: a struct by the leaves of all fields without a
default (§5.1.2.2). What has an error counts as filled. -/
def isGiven (v : DeclView) (given : List String) : Nat → String → View → Bool
  | 0, _, _ => true
  | n + 1, path, t =>
    given.contains path || match t with
      | .struct_ d args => (v.membersOf d .field).all fun (name, f) =>
        (v.decl? f).any (·.init) || match v.item (.type f .value) with
          | none => true
          | some u => isGiven v given n s!"{path}/{v.fact (.text name)}" (u.subst ((v.scopeIds d).zip args))
      | _ => false

/-- The host finds the variable by its name. -/
def isShownTo (v : DeclView) (e : Decl) : Bool :=
  e.annotations.any fun a =>
    let s := v.fact (.text a)
    s == "reflect" || (exports.lookup s).any fun x => !(x matches .button)

/-- The field `f` of a class, which its construction leaves empty, has no value from the file either. One
that the file stores for a field without `@export` has its error there. -/
def isLacking (v : DeclView) (given : List String) (f : DeclId) : Bool :=
  match v.decl? f, v.item (.type f .value) with
  | some e, some t =>
    let name := v.fact (.text (e.name.getD 0))
    !(given.contains name || isShownTo v e && isGiven v given ((v.fact .counts).datas + 2) name t)
  | _, _ => false

def lackingOf (issue : List NameId → Issue) (d : DeclId) (given : List String) (v : DeclView) :
    Option (Issue × List Stand) :=
  match (v.item (.required d)).filter (isLacking v given) with
  | [] => none
  | fs => some (issue (fs.filterMap fun f => (v.decl? f).bind (·.name)), fs.map fun f => .code (declPlace v f))

section
variable {v w : DeclView} (h : v.Mends w)
include h

theorem isGiven_no {given : List String} : ∀ (n : Nat) {path : String} {t : View},
    isGiven v given n path t = false → isGiven w given n path t = false
  | 0, _, _, k => by simp [isGiven] at k
  | n + 1, path, t, k => by
    unfold isGiven at k ⊢
    rw [Bool.or_eq_false_iff] at k ⊢
    refine ⟨k.1, ?_⟩
    have k := k.2
    split at k
    · rename_i s args _
      rw [← Front.membersOf_same h s .field]
      rw [List.all_eq_false] at k ⊢
      obtain ⟨⟨name, f⟩, m, k⟩ := k
      refine ⟨(name, f), m, ?_⟩
      simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at k ⊢
      rw [← Front.decl_same h.facts]
      refine ⟨k.1, ?_⟩
      have k := k.2
      split at k
      · cases k
      · rename_i u e
        rw [Front.type_same h e]
        have ids : v.scopeIds s = w.scopeIds s := by
          simp only [DeclView.scopeIds, Front.around_same h.facts, Front.arity_same h.facts]
        rw [← ids, ← h.facts]
        exact isGiven_no n k
    · rfl

theorem isLacking_yes {given : List String} {f : DeclId} (k : isLacking v given f = true) : isLacking w given f = true := by
  unfold isLacking at k ⊢
  rw [← Front.decl_same h.facts]
  split at k
  · rename_i e t he ht
    rw [he, Front.type_same h ht]
    have o : isShownTo w e = isShownTo v e := by unfold isShownTo; rw [h.facts]
    simp only [Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff, o, ← h.facts] at k ⊢
    exact ⟨k.1, k.2.imp id fun k => isGiven_no h _ k⟩
  · cases k

theorem lackingOf_no {issue : List NameId → Issue} {d : DeclId} {given : List String}
    (same : ∀ a b, (issue a).code = (issue b).code) (x : Issue × List Stand) (k : lackingOf issue d given v = some x) :
    ∃ y, lackingOf issue d given w = some y ∧ y.1.code = x.1.code := by
  unfold lackingOf at k ⊢
  split at k
  · cases k
  · rename_i fs ne
    cases k
    split
    · rename_i none_
      exfalso
      obtain ⟨f, m⟩ := List.exists_mem_of_ne_nil _ ne
      obtain ⟨m, l⟩ := List.mem_filter.mp m
      have r : ∀ d' ∈ v.item (.required d), d' ∈ w.item (.required d) := h.items (.required d)
      have := List.mem_filter.mpr ⟨r f m, isLacking_yes h l⟩
      rw [none_] at this
      cases this
    · exact ⟨_, rfl, same _ _⟩

end

section
variable {σ : Type} [Info σ]

/-- §5.1.2.2, §6.6.1: what the construction of `d` leaves empty is given by the file. -/
def filled_6_6_1 (at_ : Stand) (orphan : Bool) (d : DeclId) (given : List String) : J σ Unit :=
  if orphan then .refutedAt (lackingOf .orphanFields d given) (fun h => lackingOf_no h fun _ _ => rfl) at_
  else .refutedAt (lackingOf .missingFields d given) (fun h => lackingOf_no h fun _ _ => rfl) at_

/-! ## What is stored -/

/-- §6.5.1.3, §6.6.1: what is stored for `o` under `key` goes into a variable that takes it. -/
def given_6_6_1 (k : InFile) (at_ : Stand) (o : SavedObject) (key : String) (v : ConstVal) : J σ Unit := do
  match ← slotAt o.cls key with
  | .value ds t =>
    if let some why ← misfit k true t.ty v then
      .report ⟨why, at_, ← ds.mapM fun d => return Stand.code (← placeOf d)⟩
  -- The name can be one of the engine's class.
  | .hidden n d => if !o.unsure.native then .report ⟨.notByName n, at_, [.code (← placeOf d)]⟩
  | .lacks n t => .report ⟨.noMember n (some t), at_, []⟩
  | .host (.prop _ (some t) ..) => if let some why := engineMisfit t.ty v then .report ⟨why, at_, []⟩
  | .host _ | .unknown | .missing => return

/-! ## Names of methods and signals -/

/-- The method as calls by name reach it: the one that opened the name, itself or the nearest above that
it overrides (§6.3.1). On a circle of classes it comes to a method in `seen` again. -/
def openedBy : Nat → DeclId → Decl → List View → (seen : List DeclId := []) → J σ (Option Origin)
  | 0, _, _, _, _ => return none
  | k + 1, m, x, args, seen => do
    if seen.contains m then return none
    if x.kind != .func || x.static then return none
    if ← isShown x then return some (.script m x args)
    let (some c, some n) := (x.parent, x.name) | return none
    match ← aboveOf c n with
    | some (.script m' x' args') =>
      let ps ← paramsAt c
      openedBy k m' x' (args'.map (·.subst (ps.zip args))) (m :: seen)
    | some (.host _ (.method f)) => return if f.virtual && !f.static then some (.host f) else none
    | _ => return none

/-- The method furthest up that `m` overrides, itself if it overrides none: where `@reflect` opens the name
for all of them. -/
def firstOf : Nat → DeclId → Decl → List View → (seen : List DeclId := []) → J σ (DeclId × List View)
  | 0, m, _, args, _ => return (m, args)
  | k + 1, m, x, args, seen => do
    let (some c, some n) := (x.parent, x.name) | return (m, args)
    if x.kind != .func || seen.contains m then return (m, args)
    match ← aboveOf c n with
    | some (.script m' x' args') =>
      let ps ← paramsAt c
      firstOf k m' x' (args'.map (·.subst (ps.zip args))) (m :: seen)
    | _ => return (m, args)

/-- What a call or a connection by the name `n` reaches on the object: a member of the host, or the
declaration that decides whether the name is open, and whether it is. -/
def reached (n : NameId) (c : NodeClass) : J σ (Option (HostMember ⊕ DeclId × Bool × List View)) := do
  match ← memberAt c n with
  | none => return none
  | some (.host m) => return some (.inl m)
  | some (.script m x args) =>
    match ← openedBy (← walkBound) m x args with
    | some (.script d _ as) => return some (.inr (d, true, as))
    | some (.host f) => return some (.inl (.method f))
    | _ =>
      let (d, as) ← firstOf (← walkBound) m x args
      return some (.inr (d, false, as))

def Origin.least : Origin → Nat
  | .script _ e _ => (e.params.filter fun p => !p.optional && !p.rest).length
  | .host f => (f.params.filter fun p => !p.optional).length
  | .fixed s => s.req.length

def Origin.hasRest : Origin → Bool
  | .script _ e _ => e.params.any (·.rest)
  | .host f => f.rest.isSome
  | .fixed s => s.rest.isSome

/-- Some value of type `s` may go into a place of type `t`, when only the value tells (§6.1.2 point 1). -/
def mayGo : Ty → Ty → Bool
  | .variant, _ | _, .variant => true
  | .option s, .option t => mayGo s t
  | .option s, t => mayGo s t
  | s, .option t => mayGo s t
  | .builtin a, .builtin b => a == b || widens a b || a == .float && b == .int
  | .builtin .int, .enum_ .. | .builtin .float, .enum_ .. | .enum_ .., .builtin .int | .enum_ .., .builtin .float
  | .enum_ .., .enum_ .. | .array _, .array _ | .array _, .builtin .bareArray | .builtin .bareArray, .array _
  | .dict .., .dict .. | .dict .., .builtin .bareDict | .builtin .bareDict, .dict ..
  | .func .., .func .. | .func .., .builtin .bareCallable | .builtin .bareCallable, .func ..
  | .signal .., .signal .. | .signal .., .builtin .bareSignal | .builtin .bareSignal, .signal .. => true
  -- What they are together decides `mayMeet`.
  | s, t => isObject s && isObject t

/-- What a call by name passes: values that the file has, or those of a signal by their types. -/
abbrev Passed := View ⊕ ConstVal

/-- §7.1.2: the method that the name `n` stands for takes what is passed. -/
def takes_7_1_2 (k : InFile) (at_ : Stand) (n : NameId) (m : Origin) (also : List Stand) (args : List Passed) :
    J σ Unit := do
  if args.length < m.least || !m.hasRest && args.length > m.fixedCount then
    let takes := (m.least, if m.hasRest then none else some m.fixedCount)
    .report ⟨.override n (.count takes (args.length, some args.length)), at_, also⟩
    return
  .each <| args.zipIdx.map fun (a, i) => do
    let some t ← argAt [] i m | return
    let wrong (gives : Option Ty) : Issue := .override n (.param i t.ty gives)
    match a with
    | .inr v =>
      if let some why ← misfit k true t.ty v then
        .report ⟨wrong (match why with | .mismatch is _ => some is | _ => none), at_, also⟩
    | .inl s =>
      if !mayGo s.ty t.ty then .report ⟨wrong (some s.ty), at_, also⟩
      else if isObject s.ty && isObject t.ty then
        .refutedAt (fun v => if Front.mayMeet [] s.ty t.ty v then none else some (wrong (some s.ty), also))
          (fun h x e => by
            split at e
            · cases e
            · rename_i no
              cases e
              exact ⟨_, by rw [Front.mayMeet_no h (by simpa using no)]; rfl, rfl⟩)
          at_

/-- §7.1.2: the object has a method `n` that a call by name reaches, and that takes `args`, if it is known what
arrives. -/
def method_7_1_2 (k : InFile) (at_ : Stand) (o : SavedObject) (n : NameId) (args : Option (List Passed)) : J σ Unit := do
  let takes (m : Origin) (also : List Stand) : J σ Unit := do
    if let some args := args then takes_7_1_2 k at_ n m also args
  match ← memberAt o.cls n with
  | some (.script m x as) =>
    let there := [Stand.code (← placeOf m)]
    if x.kind != .func then noMember at_ o n
    else match ← openedBy (← walkBound) m x as with
      | some opened => takes opened there
      | none => .report ⟨.notByName n, at_, there⟩
  | some (.host (.method f)) => takes (.host f) []
  | some (.host .unknown) => return
  | _ => noMember at_ o n

/-- What a signal gives. -/
inductive Gives where
  | these (ts : List View)
  /-- Nobody knows, as of one of an external script, or of an object that can have others (`classUncertain`). -/
  | unknown
  /-- There is none by this name, and a report says so. -/
  | nothing

def signalAt (at_ : Stand) (o : SavedObject) (n : NameId) : J σ Gives := do
  match ← memberAt o.cls n with
  | some (.script m x as) =>
    if x.kind != .signal then lacking
    else if !(← isShown x) then
      .report ⟨.notByName n, at_, [.code (← placeOf m)]⟩
      return .nothing
    else
      let some up := x.parent | return .unknown
      let scope := (← paramsAt up).zip as
      return .these (← (List.range x.params.length).mapM fun i => do
        match ← .item (.type m (.param i)) with
        | none => .stop (.item (.type m (.param i)))
        | some t => return t.subst scope)
  | some (.host (.signal t)) => return match t with | .signal _ ts => .these ts | _ => .unknown
  | some (.host .unknown) => return .unknown
  | _ => lacking
where
  lacking : J σ Gives := do
    noMember at_ o n
    return if classUncertain o then .unknown else .nothing

/-- What arrives at the method of a connection (§7.1.2). The engine adds the source where the
arguments end that `unbinds` leaves, and then what is bound (engine 6b1d992
core/object/object.cpp:1336-1353, scene/resources/packed_scene.cpp:757-764). `none` if the signal gives
less than is taken away. -/
def SavedConnection.passes (c : SavedConnection) (source : NodeClass) (gives : List View) : Option (List Passed) :=
  if c.unbinds > gives.length then none
  else
    let left := (gives.take (gives.length - c.unbinds)).map Sum.inl
    let self : List Passed := if c.flags &&& 16 != 0 then [.inl (plain (typeOfClass source))] else []
    some (left ++ self ++ c.binds.map .inr)

/-- §7.1.2: both ends of a stored connection are found by their names, and the method takes what
arrives. -/
def connection_7_1_2 (k : InFile) (file : UInt32) (i : Nat) (c : SavedConnection) : J σ Unit := do
  let some source := k.objects[c.source]? | return
  let signal ← .fact (.name c.signal)
  let method ← .fact (.name c.method)
  if !c.own then
    let sends ← changes source (reached signal)
    let gets ← match c.target.bind (k.objects[·]?) with
      | some target => changes target (reached method)
      | none => pure false
    if !sends && !gets then return
  let stand (s : SavedSpot) (ends : List Nat) : Option Stand :=
    if c.own then some (.saved file s) else (ends.find? k.owns).map fun o => .saved file (.object (.ofNat o))
  let some there := stand (.signal (.ofNat i)) ([c.source] ++ c.target.toList) | return
  let some at_ := stand (.method (.ofNat i)) (c.target.toList ++ [c.source]) | return
  let gives ← signalAt there source signal
  let some target := c.target.bind (k.objects[·]?) |
    if k.whole && c.own then .report ⟨.noNode "", at_, []⟩
    return
  match gives with
  | .these ts =>
    match SavedConnection.passes c source.cls ts with
    | some args => method_7_1_2 k at_ target method (some args)
    | none => .report ⟨.override method (.unbinds c.unbinds ts.length), at_, []⟩
  | .unknown => method_7_1_2 k at_ target method none
  | .nothing => return

/-- §7.1.2: what an animation or a synchronizer names. The first part of a path is a property of the
object, which it has to have; each further one is a member of a value type, as far as the types go. -/
def use_7_1_2 (k : InFile) (file : UInt32) (i : Nat) (u : SavedUse) : J σ Unit := do
  let some at_ := (if u.own then some (.saved file (.use (.ofNat i)))
    else (u.target.toList.find? k.owns).map fun o => .saved file (.object (.ofNat o)) : Option Stand) | return
  let some target := u.target.bind (k.objects[·]?) |
    if k.whole then .report ⟨.animationTarget, at_, []⟩
    return
  let first :: rest := u.name.splitOn ":" | return
  if !u.own then
    let changed ← match u.kind with
      | .property => changes target (slotAt · first)
      | _ => do changes target (reached (← .fact (.name u.name)))
    if !changed then return
  match u.kind with
  | .method => method_7_1_2 k at_ target (← .fact (.name u.name)) (some (u.args.map .inr))
  | .signal => discard (signalAt at_ target (← .fact (.name u.name)))
  | .property =>
    match ← slotAt target.cls first with
    | .value _ t => parts at_ t rest
    | .host (.prop get ..) => parts at_ get rest
    -- As in `given_6_6_1`.
    | .hidden n d => if !target.unsure.native then .report ⟨.notByName n, at_, [.code (← placeOf d)]⟩
    | .lacks n t => .report ⟨.noMember n (some t), at_, []⟩
    | .missing => if !(← mayHave target.cls first) then noMember at_ target (← .fact (.name first))
    | .host _ | .unknown => return
where
  parts (at_ : Stand) : View → List String → J σ Unit
    | .builtin b, s :: rest => do
      -- Any name can be a key.
      if b == .bareDict then return
      let n ← .fact (.name s)
      match ← .fact (.hostMember (.builtin b) n) with
      | some (_, .prop get ..) => parts at_ get rest
      | _ => .report ⟨.noMember n (some (.builtin b)), at_, []⟩
    | _, _ => return

/-! ## A file, and the autoloads -/

/-- The checks of the `i`-th object. -/
def object (k : InFile) (file : UInt32) (role : SavedRole) (i : Nat) (o : SavedObject) : J σ Unit := do
  let at_ : Stand := .saved file (.object (.ofNat i))
  let some (d, e) ← ownClass o.cls | return
  match ← refusal d e (if o.unsure.native then none else some o.cls.native) with
  -- What it stores would be measured with a class that the object does not get.
  | some (why, also) => if o.own then .report ⟨.mount why, at_, also⟩
  | none =>
    let isScene := k.objects.head?.any (·.path.isSome)
    let related (p : Part) (name : String) (x : Option Nat) : List (J σ Unit) :=
      match x, x.bind (k.objects[·]?) with
      | some _, some other =>
        if o.own || o.placed || other.own then [relation_6_6_2_3 at_ d p name other.cls other.unsure] else []
      | _, _ => []
    .each <|
      (o.given.map fun x => do
        if x.own then given_6_6_1 k (.saved file (.given (.ofNat i) x.name)) o x.name x.value
        else if ← changes o (slotAt · x.name) then given_6_6_1 k at_ o x.name x.value) ++
      related .parent "parent" o.parent ++ related .owner "owner" o.owner ++
      (if i == 0 && isScene && role == .entry then [asRoot_6_6_2_3 at_ d] else []) ++
      -- What is not here is missing only if all is here. A scene that others use may leave a value to them (§6.6.1).
      (if o.unsure.given || isScene && role == .used then []
        else [filled_6_6_1 at_ (isScene && role == .alone) d (o.given.map (·.name))])

def file (n : UInt32) (s : Saved) : J σ Unit :=
  let k := InFile.of s
  .each <| k.objects.zipIdx.map (fun (o, i) => object k n s.role i o) ++
    s.connections.zipIdx.map (fun (c, i) => connection_7_1_2 k n i c) ++
    s.uses.zipIdx.map fun (u, i) => use_7_1_2 k n i u

/-- §2.1.1.6, §6.6.2.4: a script as an autoload. The engine makes a node for it and stores nothing. A
scene has its own check. -/
def autoload_6_6_2_4 (a : Front.Autoload) : J σ Unit := do
  let .script (.script d) := a.resource | return
  let some e ← decl? d | return
  let at_ : Stand := .autoload (← .fact (.name a.name))
  let native ← nativeOf (← walkBound) (.script d)
  if !(← below [] (.cls (.engine native) []) (.cls (.engine Front.Word.Node) [])) then
    .report ⟨.mount (.base native Front.Word.Node), at_, [.code (← placeOf d)]⟩
    return
  match ← refusal d e (some native) with
  | some (why, also) => .report ⟨.mount why, at_, also⟩
  | none => .each [asRoot_6_6_2_3 at_ d, filled_6_6_1 at_ false d []]

end

/-! ## Names

What a tool that renames a declaration has to change in the file (`Out.SavedName`). -/

/-- The declarations `ds`, each at its part of `key`, which begins at byte `from_` of the text. -/
def partsOf (key : String) (ds : List DeclId) : List (Option (UInt32 × UInt32) × Symbol) :=
  match key.splitOn "/", ds with
  | [_], [d] => [(none, .decl d)]
  | ss, ds => go 0 ss ds
where
  go (from_ : Nat) : List String → List DeclId → List (Option (UInt32 × UInt32) × Symbol)
    | s :: ss, d :: ds =>
      let to := from_ + s.utf8ByteSize
      (some (.ofNat from_, .ofNat to), .decl d) :: go (to + 1) ss ds
    | _, _ => []

section
variable {σ : Type} [Info σ]

def propertyNames (c : NodeClass) (key : String) : J σ (List (Option (UInt32 × UInt32) × Symbol)) := do
  match ← slotAt c key with
  | .value ds _ => return partsOf key ds
  | .hidden _ d => return partsOf key [d]
  | _ => return []

def memberNames (c : NodeClass) (name : String) : J σ (List (Option (UInt32 × UInt32) × Symbol)) := do
  match ← memberAt c (← .fact (.name name)) with
  | some (.script m _ _) => return [(none, .decl m)]
  | _ => return []

/-- Each place of the file that writes a name, with what the name means there. -/
def namesIn (s : Saved) : List (SavedSpot × J σ (List (Option (UInt32 × UInt32) × Symbol))) :=
  let of (i : Option Nat) (f : NodeClass → J σ (List (Option (UInt32 × UInt32) × Symbol))) :=
    match i.bind (s.objects[·]?) with | some o => f o.cls | none => pure []
  s.objects.zipIdx.flatMap (fun (o, i) =>
    (o.given.filter (·.own)).map fun x => (.given (.ofNat i) x.name, propertyNames o.cls x.name)) ++
  (s.connections.zipIdx.filter (·.1.own)).flatMap (fun (c, i) =>
    [(.signal (.ofNat i), of (some c.source) (memberNames · c.signal)),
      (.method (.ofNat i), of c.target (memberNames · c.method))]) ++
  (s.uses.zipIdx.filter (·.1.own)).map fun (u, i) =>
    (.use (.ofNat i), of u.target fun c =>
      if u.kind == .property then propertyNames c ((u.name.splitOn ":").headD "") else memberNames c u.name)

end

/-! ## The call -/

/-- The check of a scene or resource file, or of the autoloads. -/
def savedRules (n : Option UInt32) : Judge Unit Unit := .once do
  match n with
  | none => .each ((← .fact .autoloads).map autoload_6_6_2_4)
  | some n => if let some s ← .fact (.saved n) then file n s

def savedOut (v : DeclView) (n : Option UInt32) : SavedOut where
  diags := ((savedRules n).run v ()).2
  uses := match n.bind fun n => v.fact (.saved n) with
    | none => []
    | some s => (namesIn s).flatMap fun (spot, names) =>
      match ((names : J Unit _).run v ()).1 with
      | .ok ns => ns.map fun (cut, symbol) => { spot, cut, symbol }
      | .error _ => []

/-- **No rule on a file makes a second error.** -/
theorem saved_quiet (n : Option UInt32) : Quiet fun v => ((savedRules n).run v ()).2 :=
  fun _ _ h => (savedRules n).quiet h trivial

end Check
