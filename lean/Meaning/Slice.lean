/-
What of a source lies outside of the slice, by the source alone.

A tree may leave an item out only for a reason found here: a form that the slice does not have,
or a name that nothing in it is called by. An item that is left out without one is a breach. So
whoever makes the trees cannot hide anything there.
-/
import Meaning.Source

namespace Meaning
open Types (Builtin)

/-! ## The names that the slice has beside those that the source declares -/

/-- §2.1.1.2 §2.2.2a §2.3.3a §3.5.2.2b The names of the engine, from its description by engine.py. -/
def engineNames : List (String × List String) :=
  (include_str "engine.txt").splitOn "\n" |>.filterMap fun line =>
    match line.splitOn " " with
    | word :: names => if word == "#" || names.isEmpty then none else some (word, names)
    | [] => none

/-- §2.1.1.2 -/
def engineHas (word name : String) : Bool := (engineNames.lookup word).any (·.contains name)

/-- §2.6.1g3 §3.5.2.2d -/
def packedNames : List (String × Builtin) :=
  [("PackedByteArray", .packedByteArray), ("PackedInt32Array", .packedInt32Array), ("PackedInt64Array", .packedInt64Array),
   ("PackedFloat32Array", .packedFloat32Array), ("PackedFloat64Array", .packedFloat64Array),
   ("PackedStringArray", .packedStringArray)]

/-- §2.6.1c §2.6.1g2 -/
def builtinNames : List (String × Builtin) :=
  [("bool", .bool), ("int", .int), ("float", .float), ("String", .string), ("StringName", .stringName),
   ("NodePath", .nodePath), ("Array", .bareArray), ("Dictionary", .bareDict)] ++ packedNames

/-- §2.1.1.1 §2.3.5b §6.2.1a The classes of the engine that the slice has, each with its base. -/
def engineClasses : List (String × Option String) :=
  [("Object", none), ("RefCounted", some "Object"), ("Resource", some "RefCounted"), ("Node", some "Object"),
   ("Timer", some "Node"), ("Gradient", some "Resource")]

/-- §3.5.5.2 §6.2.1b Properties of these classes, which are read and written as one type. -/
def engineProperties : List (String × String × Builtin) :=
  [("Node", "process_priority", .int), ("Timer", "wait_time", .float), ("Timer", "one_shot", .bool),
   ("Gradient", "offsets", .packedFloat32Array)]

/-- §3.5.2.2a §3.5.2.2b §3.5.2.2d §4.4.4.2c The methods of containers that take no function and use no chance. -/
def containerMethods : List String :=
  ["size", "is_empty", "clear", "front", "back", "min", "max", "get", "set", "pop_front", "pop_back", "pop_at", "append",
   "push_back", "push_front", "insert", "remove_at", "fill", "resize", "erase", "count", "has", "find", "rfind", "bsearch",
   "append_array", "assign", "duplicate", "duplicate_deep", "slice", "reverse", "sort", "make_read_only", "is_read_only",
   "has_all", "get_or_add", "keys", "values", "merge", "merged", "find_key"]

/-- §3.2.4a Those that compare a value with one item after the other. -/
def itemwise : List String := ["has", "find", "rfind", "count", "erase"]

/-- §2.3.3a §3.5.3b -/
def presetNames : List String := ["print", "str", "len"]

/-- §2.5g §2.5h §2.5i -/
def annotationNames : List String := ["late", "onready", "reflect"]

/-! ## Why an item is outside -/

/-- §2.2.2 §6.3.2.1c Names of methods that the engine calls by itself and that its description does not have. -/
def callbacks : List String :=
  ["_notification", "_get", "_set", "_get_property_list", "_property_can_revert", "_property_get_revert",
   "_validate_property", "_to_string", "_iter_init", "_iter_next", "_iter_get"]

/-- §2.3.3b §2.3.3c What names can mean in a program. -/
structure Known where
  values : List String
  types : List String
  calls : List String
  /-- §2.3.3a What is declared as a function, and nowhere as something that has a value. -/
  funcs : List String
  /-- §2.3.3c Names of types, and the constants that stand for one. None of them has a value of its own anywhere. -/
  nouns : List String
  aliases : List String := []

/-- §1.4.1 -/
def Node.parts : Node → List Node
  | .mk _ _ _ parts => parts

/-- §1.4.1 -/
def Node.says : Node → Says
  | .mk _ _ says _ => says

mutual

/-- §2.3.1 What `f` finds in a node and its parts. -/
def Node.collect (f : Says → List Node → List String) : Node → List String
  | .mk _ _ says parts => f says parts ++ Node.collectAll f parts

/-- §2.3.1 -/
def Node.collectAll (f : Says → List Node → List String) : List Node → List String
  | [] => []
  | n :: ns => n.collect f ++ Node.collectAll f ns

end

/-- §2.3.1 The names that a node and its parts declare. -/
def Node.declares : Node → List String := Node.collect fun says _ => match says with
  | .className n | .class_ n .. | .struct n .. | .var n .. | .const n .. | .func n .. | .param n _ | .field n .. | .local n .. => [n]
  | _ => []

/-- §2.3.3c Whether an expression is the name of a type or a path to one. -/
def Node.isNoun (nouns : List String) (n : Node) : Bool :=
  match n.says, n.parts.getLast?.map Node.says with
  | .name x, _ => nouns.contains x
  | .chain, some (.member x) => nouns.contains x && n.parts.all (·.says matches .name _ | .member _)
  | _, _ => false

/-- §3.5.1e2 -/
def Node.isNone : Node → Bool
  | .mk _ _ says _ => says matches .literal .none | .literal .null

/-- §3.5.1e5 -/
def Node.isText : Node → Bool
  | .mk _ _ says _ => says matches .literal (.string _)

/-- §3.5.1e5 -/
def Node.isArray : Node → Bool
  | .mk _ _ says _ => says matches .array

/-- §3.5.3c §4.5.1a What a link and the one behind it do that the slice does not have. -/
def Node.pair (n m : Node) : Option String :=
  match n.says, m.says with
  | .name x, .call => if (packedNames.lookup x).isSome && !(match m.parts with | [a] => a.isArray | _ => false) then
      some s!"{x} of something else than an array literal" else none
  | .literal (.string _), .index => some "a character of a text"
  -- §3.2.4h: here each item is one side of `==`.
  | .array, .member x => if itemwise.contains x && n.parts.any (·.isNone) then some "a comparison with `None`" else none
  | _, _ => none

mutual

/-- §1.4.2 The first thing in a node that the slice does not have. `called`: it is a link before a call. A
member that is not called and that nothing declares can still be the key of a dictionary: a tree
may have it, and may do without. -/
def Node.reason (k : Known) (called : Bool) : Node → Option String
  | .mk _ _ says parts => match says with
    | .outside form => some form
    | .annotation n => if annotationNames.contains n then none else some s!"the annotation {n}"
    | .func n .. =>
      if callbacks.contains n || engineHas "virtuals" n then some s!"the engine calls {n}" else Node.reasonAll k parts
    | .const .. => if (parts.getLast?).any (·.isNoun k.nouns) then some "a constant that stands for a type" else Node.reasonAll k parts
    | .name n =>
      if k.aliases.contains n then some "a constant that stands for a type"
      else if !called && k.funcs.contains n then some "a function that is not called"
      else if k.values.contains n then none else some s!"the name {n}"
    | .part n => if k.types.contains n then Node.reasonAll k parts else some s!"the type {n}"
    | .member n =>
      if !called && k.funcs.contains n then some "a function that is not called"
      else if (if called then k.calls else k.values).contains n then none
      else if called then some s!"the method {n}"
      else if engineHas "parts" n || engineNames.any fun (w, ns) => w.startsWith "members:" && ns.contains n then
        some s!"the engine's member {n}"
      else some s!"the member {n}, which nothing declares"
    | .binary ops => match ops, parts with
      | [.in_], _ | [.notIn], _ => some "`in`"
      | [.equal], [a, b] | [.notEqual], [a, b] =>
        if a.isNone || b.isNone then some "a comparison with `None`" else Node.reasonAll k parts
      | [.modulo], [a, b] => if a.isText || b.isArray then some "a format" else Node.reasonAll k parts
      | _, _ => Node.reasonAll k parts
    | _ => Node.reasonAll k parts

/-- §1.4.2 -/
def Node.reasonAll (k : Known) : List Node → Option String
  | [] => none
  | [n] => n.reason k false
  | n :: m :: ns =>
    let called := match m with | .mk _ _ says _ => says == .call
    match (n.pair m).orElse fun _ => n.reason k called with
    | some why => some why
    | none => Node.reasonAll k (m :: ns)

end

mutual

/-- §1.4.2 -/
def Node.has (id : UInt32) : Node → Bool
  | .mk i numbered _ parts => (numbered && i == id) || Node.anyHas id parts

/-- §1.4.2 -/
def Node.anyHas (id : UInt32) : List Node → Bool
  | [] => false
  | n :: ns => n.has id || Node.anyHas id ns

end

/-- §1.4.1 Whether a part of a class is an item of its body and not of its head. -/
def Node.isItem (n : Node) : Bool := !(n.says matches .annotation _ | .extends_ | .className _)

mutual

/-- §1.4.1 §2.1.1.4 The items of a file or a class, with those of its inner classes. -/
def Node.items : Node → List Node
  | .mk id numbered says parts => match says with
    | .file => Node.itemsAll parts
    | .class_ .. => .mk id numbered says parts :: Node.itemsAll parts
    | .annotation _ | .extends_ | .className _ => []
    | _ => [.mk id numbered says parts]

/-- §1.4.1 -/
def Node.itemsAll : List Node → List Node
  | [] => []
  | n :: ns => n.items ++ Node.itemsAll ns

end

/-- §2.2.1 The name that an item declares, and whether an object or a class cannot be made without it. -/
def Node.item? : Node → Option (String × Bool)
  | .mk _ _ says _ => match says with
    | .var n .. => some (n, true)
    | .func n .. => some (n, n == "_init" || n == "_static_init")
    | .const n .. | .class_ n .. | .struct n .. => some (n, false)
    | _ => none

/-- §1.4.1 Why an item has no tree. For a class only its head counts: what stands in it has reasons of
its own. -/
def Node.why (k : Known) (item : Node) : Option String :=
  -- Its own names are there wherever it is.
  let k := { k with values := item.declares ++ k.values }
  match item.says with
  | .class_ .. => Node.reasonAll k (item.parts.filter (!·.isItem))
  | _ => item.reason k false

/-- §2.1.1.3 The `extends` of a file. -/
def Node.head? (file : Node) : Option Node := file.parts.find? (·.says == .extends_)

mutual

/-- §2.3.1 The names that are declared where there is a tree. -/
def Node.kept (k : Known) : Node → List String
  | .mk id numbered says parts => match says with
    | .file => Node.keptAll k parts
    | .class_ n .. => if (Node.why k (.mk id numbered says parts)).isSome then [] else n :: Node.keptAll k parts
    | _ => if (Node.why k (.mk id numbered says parts)).isSome then [] else (Node.mk id numbered says parts).declares

/-- §2.3.1 -/
def Node.keptAll (k : Known) : List Node → List String
  | [] => []
  | n :: ns => n.kept k ++ Node.keptAll k ns

end

mutual

/-- §1.4.1 The types that a node declares and that have a tree. What stands in a class without one has none either. -/
def Node.typesIn (k : Known) : Node → List String
  | .mk id numbered says parts => match says with
    | .file =>
      let beyond := ((Node.mk id numbered says parts).head?.bind (·.reason k false)).isSome
      let own := parts.filterMap fun n => match n.says with | .className x => some x | _ => none
      (Node.typesInAll k parts).filter fun x => !(beyond && own.contains x)
    | .className n => [n]
    | .class_ n .. => if (Node.why k (.mk id numbered says parts)).isSome then [] else n :: Node.typesInAll k parts
    | .struct n .. => if (Node.why k (.mk id numbered says parts)).isSome then [] else [n]
    | _ => []

/-- §1.4.1 -/
def Node.typesInAll (k : Known) : List Node → List String
  | [] => []
  | n :: ns => n.typesIn k ++ Node.typesInAll k ns

end

/-- §1.4.1.2a Rounds of `f` until one changes nothing. Each other round takes a name away or adds one, so as many as there are names
are enough. -/
def Known.settle (f : Known → Known) : Nat → Known → Known
  | 0, k => k
  | n + 1, k =>
    let next := f k
    let size (k : Known) := [k.values.length, k.types.length, k.calls.length, k.aliases.length]
    if size next == size k then next else settle f n next

/-- §2.3.3b §2.3.3c A type that has no tree is none that the slice has, and so is one that names it: each round takes some
away, until as many rounds as there are types. -/
def known (sources : List Node) : Known :=
  let declared := sources.flatMap (·.declares)
  let given := ["void", "Variant"] ++ builtinNames.map (·.1) ++ engineClasses.map (·.1)
  let all (f : Says → List Node → List String) := sources.flatMap (Node.collect f)
  let isAlias (k : Known) (parts : List Node) := (parts.getLast?).any (·.isNoun (k.nouns ++ k.aliases))
  let valued (k : Known) := all fun says parts => match says with
    | .var n .. | .param n _ | .field n .. | .local n .. => [n]
    | .const n .. => if isAlias k parts then [] else [n]
    | _ => []
  let nouns := all fun says _ => match says with | .className n | .class_ n .. | .struct n .. => [n] | _ => []
  let valuesOf (names : List String) :=
    names ++ presetNames ++ packedNames.map (·.1) ++ engineClasses.map (·.1) ++ engineProperties.map (·.2.1)
  let callsOf (names : List String) := names ++ containerMethods ++ ["new"]
  let start : Known :=
    { values := valuesOf declared
      types := declared ++ given
      calls := callsOf declared
      funcs := all fun says _ => match says with | .func n .. => [n] | _ => []
      nouns := given ++ nouns }
  let names (k : Known) : Known :=
    { k with aliases := all fun says parts => match says with
        | .const n .. => if isAlias k parts then [n] else []
        | _ => [] }
  -- What names something that is outside alone is outside too.
  let outside (k : Known) : Known :=
    let kept := sources.flatMap (·.kept k)
    { k with types := sources.flatMap (·.typesIn k) ++ given, values := valuesOf kept, calls := callsOf kept }
  let k := Known.settle names (declared.length + 1) start
  let free (names : List String) := names.filter (!(valued k).contains ·)
  Known.settle outside (declared.length + 1) { k with funcs := free k.funcs, nouns := free k.nouns, aliases := free k.aliases }

end Meaning
