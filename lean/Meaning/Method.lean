/-
The methods of arrays, packed arrays and dictionaries (§3.5.2.2, §4.5), on arguments that are
evaluated and converted. Each keeps its result as the last temporary.

A position is checked before the right to write (§4.1.2.1), and nothing is changed before all
of an operation can be done.
-/
import Meaning.Act

namespace Meaning
open CoreK (Value)
open Types (Ty)

/-- §3.5.2.2 A method that is called: where, on what, the type of the container's items or values, and what
makes a value of this type, as a temporary. -/
structure Call where
  loc : At
  box : Value
  item : Ty
  /-- §2.2.3a -/
  default : M (Option Value)

/-- §3.1.1.2a §3.1.1.2c §3.1.1.2e §6.1.2.1a §6.1.2.1a1 §4.1.2.3 A value that came without its type, as one of the type `t`, if it can be one. -/
def received (t : Ty) (v : Value) : Option Value :=
  match t.peel.1, t.peel.2, bare v with
  | 0, .variant, v => some (.variant v)
  | 0, .builtin .int, .int n => some (.int n)
  | 0, .builtin .int, .float b =>
    let x := Float.ofBits b
    if Ops.floatFitsInt x && Ops.floatOfInt (Ops.intOfFloat x) == x then some (.int (Ops.intOfFloat x)) else none
  | 0, .builtin .float, .float b => some (.float b)
  | 0, .builtin .float, .int n => some (.float (Ops.floatOfInt n).toBits)
  | 0, .builtin .bool, .bool b => some (.bool b)
  | 0, .builtin .string, .text _ s => some (.text .string s)
  | 0, .builtin .stringName, .text k s => if k == .path then none else some (.text .name s)
  | 0, .builtin .nodePath, .text k s => if k == .name then none else some (.text .path (if k == .path then s else pathText s))
  | _, _, _ => none

/-- §6.1.2.1a1 The same, where `none` is certain to be an error. What an object, a container or a `T?` needs is not stated. -/
def admits (t : Ty) (v : Value) : Except String (Option Value) :=
  match received t v, t with
  | some x, _ => .ok (some x)
  | none, .array _ | none, .dict .. | none, .builtin .bareArray | none, .builtin .bareDict | none, .cls .. | none, .option _ =>
    .error "§6.1.2: receiving this type"
  | none, _ => .ok none

/-- §6.1.2.1a1 A value that came without its type, or an error at `loc`. -/
def receive (loc : At) (t : Ty) (v : Value) : M Value :=
  match admits t v with
  | .ok (some x) => return x
  | .ok none => fault "ElementType" loc
  | .error what => later what

/-- §4.2.2.2c An object whose end has begun is held by nothing that could outlive it. -/
def holdable (loc : At) (v : Value) : M Unit := do
  let w ← world
  if (World.held v).any fun v => ((World.object? v).bind (w.objects[·]?)).any fun o => o.counted && o.ending then fault "HoldRefused" loc

/-- §4.4.1d §6.1.2.2e What the array `box` keeps of a value that is written into it at `loc`. What comes through a bare array is taken
as what the array was made for. -/
def takenIn (loc : At) (box v : Value) : M Value := do
  holdable loc v
  let some b := (← world).box? box | later "not an array"
  let v ← match elementOf b.ty, v with
    | some t, .variant _ => if t == .variant then pure v else receive loc t v
    | _, v => pure v
  return narrow b.packed (bare v)

/-- §6.1.2.2e The same of an entry of a dictionary. -/
def takenInto (loc : At) (box k v : Value) : M (Value × Value) := do
  holdable loc k
  holdable loc v
  let some b := (← world).box? box | later "not a dictionary"
  let some (s, t) := entryOf b.ty | later "not a dictionary"
  let taken (t : Ty) (v : Value) : M Value := match v with
    | .variant _ => if t == .variant then pure v else receive loc t v
    | v => pure v
  return (bare (← taken s k), bare (← taken t v))

/-- §6.1.2.2e What key `k` looks for in `box`: behind a bare view, converted by the table's own key type, or none where it does not convert. -/
def lookupKey (box k : Value) : M (Option Value) := do
  let some b := (← world).box? box | later "not a dictionary"
  let some (s, _) := entryOf b.ty | later "not a dictionary"
  match k with
  | .variant _ =>
    if s == .variant then return some k
    else match admits s k with
      | .ok x => return x
      | .error what => later what
  | _ => return some k

/-- §4.4.4.2c §6.1.2.2f An item of `box` that is read at `loc`, as one of the type `t`. -/
def out (loc : At) (box : Value) (t : Ty) (v : Value) : M Value := do
  let some v := (← world).read box t v | fault "ElementType" loc
  fromWorld (·.handOut v)

/-- §4.5.1e1 What the engine fills into the new places of an array with such items. -/
def filled : Option Ty → M Value
  | some (.builtin .int) => return .int 0
  | some (.builtin .float) => return .float 0
  | some (.builtin .bool) => return .bool false
  | some (.builtin .string) => return .text .string ""
  | some (.builtin .stringName) => return .text .name ""
  | some (.builtin .nodePath) => return .text .path ""
  | some (.cls ..) | some (.option (.cls ..)) => return .unit
  | _ => later "§4.5.1e1: what the engine fills in here"

namespace Call
variable (c : Call)

/-- §4.2.1b -/
def items : M (Array Value) := do
  let some xs := (← world).array? c.box | later "not an array"
  return xs

/-- §4.2.1b -/
def entries : M (Array (Value × Value)) := do
  let some es := (← world).dict? c.box | later "not a dictionary"
  return es

/-- §4.4.4.2c -/
def writable : M Unit := do
  if (← world).readOnly c.box then fault "ReadOnly" c.loc

/-- §4.5.1a -/
def place (i : Int64) (n : Nat) : M Nat := do
  let some j := World.place i n | fault "IndexOutOfRange" c.loc
  return j

/-- §4.4.1d What the container keeps of a value. -/
def in_ (v : Value) : M Value := takenIn c.loc c.box v

/-- §4.5.1e §4.1.2.2 §4.3.1.4 The array gets the items `xs`: what comes in is held before what goes is let go. -/
def become (xs : Array Value) (come go : List Value) : M Unit := do
  onWorld fun w => (come.foldl World.hold w).setArray c.box xs
  release go

/-- §4.5.1e §4.3.1.4 -/
def becomeDict (es : Array (Value × Value)) (come : List Value) (go : Array (Value × Value)) : M Unit := do
  onWorld fun w => (come.foldl World.hold w).setDict c.box es
  releaseItems (.dict go)

/-- §4.2.1b A new container for a result. -/
def fresh (items : Items) : M Value := do
  let some b := (← world).box? c.box | later "not a container"
  keep (← fromWorld (·.newBox items b.ty))

/-- §4.5.1a Takes the item at `j` out, and hands it over. -/
def takeAt (xs : Array Value) (j : Nat) : M Value := do
  let x ← keep (seenAs c.item (xs[j]?.getD .unit))
  c.become (xs.eraseIdxIfInBounds j) [] [x]
  return x

/-- §4.4.2 The order that the `<` of the items gives. -/
def sorted (xs : List Value) : M (List Value) := do
  let w ← world
  let less a b := w.less w.deep [] a b
  if xs.any fun x => xs.any fun y => (less x y).isNone then fault "CyclicOrder" c.loc
  return xs.mergeSort fun a b => less b a != some true

/-- §4.5.1d The places that `slice` takes. -/
def sliced (n : Nat) (begin stop step : Int) : List Nat :=
  let from_ (i : Int) := if i < 0 then i + n else i
  let within (i low high : Int) := max low (min i high)
  let (low, high) := if 0 < step then ((0 : Int), (n : Int)) else ((-1 : Int), (n : Int) - 1)
  let (first, stop) := (within (from_ begin) low high, within (from_ stop) low high)
  (List.range (n + 1)).filterMap fun (k : Nat) =>
    let j := first + k * step
    if 0 ≤ j && j < n && (if 0 < step then j < stop else stop < j) then some j.toNat else none

/-- §4.5.1f2 The first item from a place on that is equal to a value of the type `t`. -/
def found (t : Ty) (x : Value) (xs : Array Value) (places : List Nat) : M Value := do
  let w ← world
  let hit := places.find? fun j => w.isItem false t c.item x (seenAs c.item (xs[j]?.getD .unit))
  return .int ((hit.map Int64.ofNat).getD (-1))

/-- §3.5.2.2a §4.1.2.3 §4.1.2.3b §6.1.2.2e The items of another array, each converted, or none. `convert` is `none` where they have
no type of their own. -/
def given (src : Value) (t : Ty) (convert : Option (Value → Value)) : M (List Value) := do
  let some xs := (← world).array? src | later "not an array"
  xs.toList.mapM fun x => match convert with
    | some f => c.in_ (f x)
    | none => do c.in_ (← receive c.loc t x)

/-- §3.5.2.2a §4.5.1a §4.5.1d §4.5.1e §4.5.1e1 §4.5.1f2 §4.5.1f3 On an array. `types` are the static types of the arguments, `convert` turns an item of the first one
into an item of this array. -/
def array (name : String) (types : List Ty) (convert : Option (Value → Value)) (args : List Value) : M Value := do
  let xs ← c.items
  let packed := (((← world).box? c.box).bind (·.packed)).isSome
  let n := xs.size
  let size := Value.int (.ofNat n)
  let unit := keep .unit
  match name, args with
  | "size", [] => keep size
  | "is_empty", [] => keep (.bool (n == 0))
  | "is_read_only", [] => keep (.bool ((← world).readOnly c.box))
  | "make_read_only", [] => onWorld (·.onBox c.box ({ · with readOnly := true })); unit
  | "clear", [] => c.writable; c.become #[] [] xs.toList; unit
  | "front", [] => if h : 0 < n then keep (← out c.loc c.box c.item xs[0]) else fault "EmptyContainer" c.loc
  | "back", [] => if h : 0 < n then keep (← out c.loc c.box c.item xs[n - 1]) else fault "EmptyContainer" c.loc
  | "min", [] => match (← c.sorted xs.toList).head? with
    | some x => keep (← out c.loc c.box c.item x)
    | none => fault "EmptyContainer" c.loc
  | "max", [] => match (← c.sorted xs.toList).getLast? with
    | some x => keep (← out c.loc c.box c.item x)
    | none => fault "EmptyContainer" c.loc
  | "get", [.int i] =>
    if packed then keep (seenAs c.item (xs[← c.place i n]?.getD .unit))
    else match World.place i n with
      | some j => keep (some_ (← out c.loc c.box c.item (xs[j]?.getD .unit)))
      | none => keep none_
  | "set", [.int i, x] =>
    let j ← c.place i n
    c.writable
    let x ← c.in_ x
    c.become (xs.set! j x) [x] [xs[j]?.getD .unit]
    unit
  | "pop_front", [] => c.writable; if n == 0 then keep none_ else return some_ (← c.takeAt xs 0)
  | "pop_back", [] => c.writable; if n == 0 then keep none_ else return some_ (← c.takeAt xs (n - 1))
  | "pop_at", [.int i] =>
    if n == 0 then fault "EmptyContainer" c.loc
    let j ← c.place i n
    c.writable
    c.takeAt xs j
  | "append", [x] | "push_back", [x] =>
    c.writable
    let x ← c.in_ x
    c.become (xs.push x) [x] []
    -- §3.5.2.2d leaves the result of a packed array to the engine.
    if packed then keep unstated else unit
  | "push_front", [x] =>
    c.writable
    let x ← c.in_ x
    c.become (#[x] ++ xs) [x] []
    unit
  | "insert", [.int i, x] =>
    let j ← if i.toInt == n then pure n else c.place i n
    c.writable
    let x ← c.in_ x
    c.become ((xs.toList.take j ++ x :: xs.toList.drop j).toArray) [x] []
    keep unstated
  | "remove_at", [.int i] =>
    let j ← c.place i n
    c.writable
    c.become (xs.eraseIdxIfInBounds j) [] [xs[j]?.getD .unit]
    unit
  | "fill", [x] =>
    c.writable
    let x ← c.in_ x
    c.become (xs.map fun _ => x) (xs.toList.map fun _ => x) xs.toList
    unit
  | "resize", [.int m] =>
    if m < 0 then fault "ResizeNegative" c.loc
    c.writable
    let m := m.toInt.toNat
    let own := ((← world).box? c.box).bind (elementOf ·.ty)
    if m ≤ n then c.become (xs.extract 0 m) [] (xs.extract m n).toList else do
      -- §4.5.1e1: each new place gets a value of its own, behind a bare array the one that the engine fills in.
      let more ← (List.range (m - n)).mapM fun _ => do
        if c.item == .variant && own != some .variant then return ← filled own
        match ← c.default with
        | some v => return bare v
        | none => fault "NoDefault" c.loc
      -- §4.1.2.2: code of the program and of others can have run as these were made.
      let now ← c.items
      if now.size != n then later "§4.1.2.4: an array that changes while its new items are made"
      c.become (now ++ more.toArray) more []
    keep unstated
  | "erase", [x] =>
    c.writable
    match ← c.found (types.headD .variant) x xs (List.range n) with
    | .int j => if j < 0 then pure () else c.become (xs.eraseIdxIfInBounds j.toInt.toNat) [] [xs[j.toInt.toNat]?.getD .unit]
    | _ => pure ()
    if packed then keep unstated else unit
  | "count", [x] =>
    let w ← world
    keep (.int (.ofNat (xs.toList.countP fun y => w.isItem false (types.headD .variant) c.item x (seenAs c.item y))))
  | "has", [x] => match ← c.found (types.headD .variant) x xs (List.range n) with
    | .int j => keep (.bool (0 ≤ j))
    | _ => later "find"
  | "find", x :: start =>
    let some start := (match start with | [] => some 0 | [.int i] => some i.toInt | _ => none) | later "a start"
    -- §3.5.2.2d: a packed array takes the engine's `find`, which counts from the end.
    let start := if packed && start < 0 then start + n else start
    let places := if 0 ≤ start then (List.range n).drop start.toNat else []
    keep (← c.found (types.headD .variant) x xs places)
  | "rfind", x :: start =>
    let some start := (match start with | [] => some (-1) | [.int i] => some i.toInt | _ => none) | later "a start"
    let start := if start < 0 then start + n else start
    let start := if start < 0 || (n : Int) ≤ start then (n : Int) - 1 else start
    keep (← c.found (types.headD .variant) x xs ((List.range n).take (start + 1).toNat).reverse)
  | "bsearch", x :: before =>
    let before := before != [Value.bool false]
    let w ← world
    let less a b := w.less w.deep [] a b == some true
    keep (.int (.ofNat (xs.toList.countP fun y => if before then less y x else !less x y)))
  | "append_array", [src] =>
    c.writable
    let more ← c.given src c.item convert
    c.become (xs ++ more.toArray) more []
    unit
  | "assign", [src] =>
    c.writable
    let new ← c.given src c.item convert
    c.become new.toArray new xs.toList
    unit
  | "duplicate", deep =>
    if deep == [Value.bool true] then keep (← fromWorld (·.deepCopy c.box)) else c.fresh (.array xs)
  | "slice", .int begin :: rest =>
    let (stop, step, deep) ← match rest with
      | [] => pure ((n : Int), (1 : Int), false)
      | [.int e] => pure (e.toInt, 1, false)
      | [.int e, .int s] => pure (e.toInt, s.toInt, false)
      | [.int e, .int s, .bool d] => pure (e.toInt, s.toInt, d)
      | _ => later "slice"
    if step == 0 then fault "StepZero" c.loc
    let taken := (sliced n begin.toInt stop step).filterMap (xs[·]?)
    let new ← c.fresh (.array taken.toArray)
    if deep then keep (← fromWorld (·.deepCopy new)) else return new
  | "reverse", [] => c.writable; c.become xs.reverse [] []; unit
  | "sort", [] => c.writable; c.become (← c.sorted xs.toList).toArray [] []; unit
  | _, _ => later s!"the method {name}"

/-- §4.5.1e2 The entries of another dictionary, each converted, or none. -/
def givenEntries (src : Value) (key value : Ty) (convert : Option ((Value → Value) × (Value → Value))) :
    M (List (Value × Value)) := do
  let some es := (← world).dict? src | later "not a dictionary"
  es.toList.mapM fun (k, x) => match convert with
    | some (f, g) => return (f k, g x)
    | none => match received key k, received value x with
      | some k, some x => return (k, x)
      | _, _ => match key, value with
        | .builtin _, .builtin _ | .builtin _, .variant | .variant, .builtin _ => fault "ElementType" c.loc
        | _, _ => later "§6.1.2: receiving these types"

/-- §4.5.1e2 The entries `es` with `more`, of which an entry that is there takes the value where `over`. What goes
is let go once all is in. -/
def merge (more : List (Value × Value)) (over : Bool) : M Unit := do
  let more ← more.mapM fun (k, x) => takenInto c.loc c.box k x
  let go ← more.foldlM (init := []) fun go (k, x) => do
    if !over && ((← world).entry? c.box k).isSome then return go
    return go ++ (← fromWorld (·.put c.box k x))
  release go

/-- §3.5.2.2b §4.5.1a §4.5.1b §4.5.1c §4.5.1e2 §4.5.1e3 §4.5.1f3 On a dictionary with keys of the type `key`. -/
def dict (key : Ty) (name : String) (types : List Ty) (convert : Option ((Value → Value) × (Value → Value)))
    (args : List Value) : M Value := do
  let es ← c.entries
  let unit := keep .unit
  let entry (k : Value) : M (Option (Nat × Value)) := do
    let some k ← lookupKey c.box k | return none
    return ((← world).entry? c.box k).map fun j => (j, (es[j]?.map (·.2)).getD .unit)
  match name, args with
  | "size", [] => keep (.int (.ofNat es.size))
  | "is_empty", [] => keep (.bool es.isEmpty)
  | "is_read_only", [] => keep (.bool ((← world).readOnly c.box))
  | "make_read_only", [] => onWorld (·.onBox c.box ({ · with readOnly := true })); unit
  | "clear", [] => c.writable; c.becomeDict #[] [] es; unit
  | "has", [k] => keep (.bool (← entry k).isSome)
  | "has_all", [ks] =>
    let some ks := (← world).array? ks | later "not an array"
    keep (.bool (← ks.allM fun k => return (← entry k).isSome))
  | "get", [k] => match ← entry k with
    | some (_, x) => keep (some_ (← out c.loc c.box c.item x))
    | none => keep none_
  | "get", [k, x] => match ← entry k with
    | some (_, x) => keep (← out c.loc c.box c.item x)
    | none => keep x
  | "set", [k, x] =>
    c.writable
    let (k, x) ← takenInto c.loc c.box k x
    let go ← fromWorld (·.put c.box k x)
    release go
    keep unstated
  | "get_or_add", k :: x => match ← entry k with
    | some (_, x) => keep (← out c.loc c.box c.item x)
    | none =>
      c.writable
      match x with
      | [x] =>
        let (k, x) ← takenInto c.loc c.box k x
        let _ ← fromWorld (·.put c.box k x)
        keep (seenAs c.item x)
      | _ =>
        -- §4.5.1c: the key is kept as it is now, and looked for again after the default is made.
        let k ← keep (← fromWorld (·.freeze (bare k)))
        let some x ← c.default | fault "NoDefault" c.loc
        match (← world).entry? c.box k with
        | some j => keep (← out c.loc c.box c.item (((← c.entries)[j]?.map (·.2)).getD .unit))
        | none =>
          let (k, x) ← takenInto c.loc c.box k x
          let _ ← fromWorld (·.put c.box k x)
          keep (seenAs c.item x)
  | "erase", [k] =>
    c.writable
    match ← entry k with
    | some (j, x) =>
      c.becomeDict (es.eraseIdxIfInBounds j) [] #[((es[j]?.map (·.1)).getD .unit, x)]
      keep (.bool true)
    | none => keep (.bool false)
  | "keys", [] => keep (← fromWorld (·.newBox (.array (es.map (·.1))) (.array key)))
  | "values", [] =>
    let es ← fromWorld (·.handOutEntries es)
    keep (← fromWorld (·.newBox (.array (es.map (·.2))) (.array c.item)))
  | "merge", src :: over =>
    c.writable
    c.merge (← c.givenEntries src key c.item convert) (over == [Value.bool true])
    unit
  | "merged", src :: over =>
    let more ← c.givenEntries src key c.item convert
    let new ← c.fresh (.dict (← fromWorld (·.handOutEntries es)))
    { c with box := new }.merge more (over == [Value.bool true])
    return new
  | "assign", [src] =>
    c.writable
    let more ← c.givenEntries src key c.item convert
    -- §4.5.1e2: made apart, then the whole content changes at once.
    let new ← c.fresh (.dict #[])
    { c with box := new }.merge more true
    let ds := ((← world).dict? new).getD #[]
    c.becomeDict ds (Items.dict ds).values es
    unit
  | "duplicate", deep =>
    if deep == [Value.bool true] then keep (← fromWorld (·.deepCopy c.box)) else c.fresh (.dict (← fromWorld (·.handOutEntries es)))
  | "find_key", [x] =>
    let w ← world
    match es.find? fun (_, y) => w.isItem false (types.headD .variant) c.item x (seenAs c.item y) with
    | some (k, _) => keep (some_ (← out c.loc c.box key k))
    | none => keep none_
  | "sort", [] =>
    c.writable
    let ks ← c.sorted (es.toList.map (·.1))
    c.becomeDict (ks.filterMap fun k => (es.find? (·.1 == k))).toArray [] #[]
    unit
  | _, _ => later s!"the method {name}"

end Call
end Meaning
