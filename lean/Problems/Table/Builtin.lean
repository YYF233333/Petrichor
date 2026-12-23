import Front.Check.Lookup
import Front.Check.Sample
import CoreE.Text

/-
Every entry of the table of the language's operations, at values without a holding, with one,
and at a type parameter: its code keeps the rules of Core-E, and raises the program errors
that methods.txt gives it.
-/

namespace Problems.Table.Builtin
open Check Types Sample

abbrev int : Ty := .builtin .int
abbrev str : Ty := .builtin .string

def kindOf : Ty → String
  | .builtin b => builtinName b
  | _ => "X"

/-- Types for `n` variables. -/
def choices : Nat → List (List Ty)
  | 0 => [[]]
  | n + 1 => [int, str, .param ⟨⟨9, 0⟩, 0⟩].flatMap fun t => (choices n).map (t :: ·)

/-- A packed array settles the type of its items. -/
def typesFor (name : String) (e : Builtin.Entry) : List (List Ty) :=
  if name.startsWith "packed_" then
    [[.builtin .packedInt32Array, int], [.builtin .packedStringArray, str]].flatMap fun ts => (choices (e.vars - 2)).map (ts ++ ·)
  else choices e.vars

/-- The errors that the program raises by a check of its own, and whether something in it can
fail by itself: an entry of the library, or a request that answers with an error. -/
def raised (p : CoreK.Program) : List String × Bool :=
  let named := p.requests.toList.filterMap fun r =>
    if r.name.startsWith "rt.fail_with." then some (r.name.drop 13).toString
    else if r.name.startsWith "rt.fail." then some (r.name.drop 8).toString else none
  let mine := p.contracts.toList.filter (·.name != "f")
  let asks := p.requests.toList.filter fun r => !r.name.startsWith "rt.fail" && r.replies.any (·.kind == .fault)
  -- `Sample.written` asks for this one itself.
  (named.erase "SlotEmpty", !mine.isEmpty || !asks.isEmpty)

/-- Checks that a row makes and an entry can never fail, with the reason. -/
def never : List (String × String) :=
  -- It inserts at 0, and a place at the front is always there.
  [("array_push_front", "IndexOutOfRange")]

/-- Where methods.txt and library.e disagree, and neither is corrected yet. -/
def disagree : List (String × String) :=
  -- `object.handles` answers without an error, also for an object that is gone.
  [("in__StringName_Object", "ObjectFreed")]

/-- What is wrong with an entry, and how many forms it has. -/
def wrong (name : String) (faults : List String) (e : Builtin.Entry) : List String × Nat := Id.run do
  let mut found := []
  let mut forms := 0
  for ts in typesFor name e do
    for given in List.range 8 do
      if let some f := e.form ts given then
        forms := forms + 1
        let (p, why) := written (f.run names .none)
        if let some why := why then found := s!"{name} at {ts.map kindOf}, {given} given: {why}" :: found
        let (errors, fails) := raised p.sigma
        for k in errors do
          if !faults.contains k && !never.contains (name, k) then found := s!"{name} raises {k}, which methods.txt does not say" :: found
        if !fails then
          for k in faults do
            if !errors.contains k && !disagree.contains (name, k) then found := s!"{name} cannot raise {k}, which methods.txt says" :: found
      else if e.least ≤ given && given ≤ (e.params ts).length then
        found := s!"{name} has no form for {given} arguments" :: found
  if forms == 0 then found := s!"{name} has no form" :: found
  return (found.eraseDups, forms)

#eval show IO Unit from do
  let mut forms := 0
  let mut found := []
  -- Not those of bare containers, whose views `Check.Fit` does not know yet (Check/Entry.lean).
  for (name, faults, e) in Builtin.Table.all do if !name.startsWith "bare" then
    let (w, n) := wrong name faults e
    found := found ++ w
    forms := forms + n
  unless found.isEmpty do throw (.userError ("\n".intercalate found))
  IO.println s!"{Builtin.Table.all.length} entries, {forms} forms"

/-! ## The entries by hand -/

open SyntaxKinds in
def operators : List BinaryOp :=
  [.in_, .notIn, .equal, .notEqual, .less, .lessEqual, .greater, .greaterEqual, .bitOr, .bitXor, .bitAnd, .shiftLeft,
   .shiftRight, .add, .subtract, .multiply, .divide, .modulo, .power]

/-- Types for both sides of an operator. -/
def sides : List Ty :=
  [.enum_ (.engine none 0) [], .cls (.engine Front.Word.Node) [], .builtin .packedStringArray, int, .builtin .float, .builtin .bool, str, .builtin .stringName, .builtin .bareDict, .array str, .dict str int,
   .option str, .signal () [int], .task int, Ty.mkFunc false [int] [] none str, .param ⟨⟨9, 0⟩, 0⟩, .variant]

def side (t : Ty) : Builtin.Side := { type := t, plain := t matches .enum_ .., object := t matches .cls .. }

/-- What is wrong with the entries at the types that they are asked for. -/
def wrongAt (what : String) (es : List Builtin.Entry) (tss : List (List Ty)) (given : List Nat) : List String × Nat := Id.run do
  let mut found := []
  let mut forms := 0
  for e in es do
    for ts in tss do
      for n in given do
        if let some f := e.form ts n then
          forms := forms + 1
          if let some why := (written (f.run names .none)).2 then found := s!"{what}, {n} given: {why}" :: found
  return (found.eraseDups, forms)

#eval show IO Unit from do
  let mut forms := 0
  let mut found := []
  for op in operators do
    for l in sides do
      for r in sides do
        let (w, n) := wrongAt s!"{reprStr op} {kindOf l} {kindOf r}" (Builtin.binary op (side l) (side r)) [[], [l, r], [int, int], [str, int]] [2]
        found := found ++ w
        forms := forms + n
  for w in Front.words do
    let n := UInt32.ofNat (Front.words.idxOf w)
    for given in List.range 7 do
      let any := [List.replicate given int, List.replicate given str, List.replicate given .variant, [], [int], [str, int]]
      let (e, k) := wrongAt w (Builtin.called n given) any [given]
      found := found ++ e
      forms := forms + k
  for t in sides do
    let (w, n) := wrongAt s!"{kindOf t}(...)" ((Builtin.explicit t).filter (·.params [] != [.builtin .bareArray])) [[], [str], [int]] [0, 1]
    found := found ++ w
    forms := forms + n
    if t != .void then
      forms := forms + 1
      if let some why := unfit (Builtin.format t) then found := s!"text % {kindOf t}: {why}" :: found
      if let some f := Builtin.isNone t then
        forms := forms + 1
        if let some why := unfit f then found := s!"{kindOf t} == None: {why}" :: found
    for r in [t, .array t, .dict t t, .array (.builtin .packedByteArray), .builtin .packedByteArray, .builtin .packedStringArray] do
      if let some x := Builtin.index r then
        forms := forms + 1
        if let some why := unfit x.read then found := s!"{kindOf r}[k]: {why}" :: found
        if let some f := x.write then
          forms := forms + 1
          if let some why := unfit f then found := s!"{kindOf r}[k] = v: {why}" :: found
  unless found.isEmpty do throw (.userError ("\n".intercalate found.eraseDups))
  IO.println s!"{forms} forms by hand and by lookup"

/-! ### Methods

Of bare containers only those are held to the rules that go by rows of their own, without a view
(Check/Entry.lean). -/

/-- The method `n` of `t` at types for its other variables, for each number of arguments. -/
def methodForms (t : Ty) (n : NameId) : List (Nat × List String × Nat) :=
  (List.range 4).map fun given =>
    let es := Builtin.methods t n
    let at_ (more : Ty) := es.map fun e =>
      let first := (e.known t).getD []
      wrongAt s!"{kindOf t}.{Front.words.getD n.toNat "?"}" [e] [first ++ List.replicate (e.vars - first.length) more] [given]
    let all := at_ int ++ at_ str
    (given, all.flatMap (·.1), (all.map (·.2)).sum)

#eval show IO Unit from do
  let mut forms := 0
  let mut found := []
  for t in ([.array int, .array str, .array (.builtin .packedByteArray), .dict str int, .dict int .variant,
      .builtin .packedByteArray, .builtin .packedStringArray, .builtin .packedColorArray, .option str, .result int str, str,
      .builtin .bareCallable] : List Ty) do
    for i in List.range Front.words.size do
      for (_, w, n) in methodForms t (.ofNat i) do
        found := found ++ w
        forms := forms + n
  for w in [Front.Word.get, Front.Word.set, Front.Word.has, Front.Word.has_all, Front.Word.erase, Front.Word.get_or_add] do
    for (_, w, n) in methodForms (.builtin .bareDict) w do
      found := found ++ w
      forms := forms + n
  unless found.isEmpty do throw (.userError ("\n".intercalate found.eraseDups))
  IO.println s!"{forms} forms of methods"

private def gives (t : Ty) (n : NameId) (given : Nat) : List Ty :=
  (Builtin.methods t n).filterMap fun e =>
    let ts := (e.known t).getD []
    let ts := ts ++ List.replicate (e.vars - ts.length) int
    if (e.form ts given).isSome then some (e.result ts) else none

#guard gives (.array str) Front.Word.get 1 == [.option str]
#guard gives (.builtin .packedStringArray) Front.Word.get 1 == [str]
#guard gives (.builtin .bareDict) Front.Word.get 1 == [.option .variant]
#guard gives (.builtin .bareDict) Front.Word.get_or_add 1 == [.variant]
#guard gives (.dict str int) Front.Word.merged 2 == [.dict str int]
#guard gives (.builtin .bareDict) Front.Word.merged 1 == [.builtin .bareDict]
#guard gives (.builtin .packedByteArray) Front.Word.slice 1 == [.builtin .packedByteArray]

/-! ### Signals, tasks and functions -/

abbrev fn (ps : List Ty) (r : Ty) : Ty := Ty.mkFunc false ps [] none r
/-- `func(int, String = ..., ...int) -> String`. -/
abbrev loose : Ty := Ty.mkFunc false [int] [str] (some int) str

def around : Builtin.Around := { self := some (.cls (.engine Front.Word.Node) []) }

#eval show IO Unit from do
  let mut forms := 0
  let mut found := []
  let signals : List (List Ty) := [[], [int], [str], [int, str], [str, .cls (.engine Front.Word.Node) [], .variant]]
  let words := (List.range Front.words.size).map UInt32.ofNat
  let sources : List (Ty × Builtin.Around) :=
    signals.map (.signal () ·, {}) ++
    [int, str, .void, .option str].flatMap (fun r => [(.task r, around), (.task r, {})]) ++
    [fn [] .void, fn [int, str] int, Ty.mkFunc true [int] [] none str, loose, Ty.mkFunc false [int] [int] none .void].map (·, {}) ++
    [fn [] int, fn [str, str] .void, Ty.mkFunc true [str] [] none str].map (·, { argument := some (.array str) })
  for (t, around) in sources do
    for w in words do
      let (e, n) := wrongAt s!"{kindOf t}.{Front.words.getD w.toNat "?"}" (Builtin.methods t w around) [[], [.void], [.option str]] (List.range 5)
      found := found ++ e
      forms := forms + n
  for argument in ([.signal () [], .signal () [int], .signal () [str], .signal () [int, str]] : List Ty) do
    for w in words do
      let (e, n) := wrongAt s!"Task.{Front.words.getD w.toNat "?"}" (Builtin.statics .task w { argument := some argument })
        [[], [int], [str], [.void]] [1]
      found := found ++ e
      forms := forms + n
  unless found.isEmpty do throw (.userError ("\n".intercalate found.eraseDups))
  IO.println s!"{forms} forms of signals, tasks and functions"

/-- The code of the only entry, at so many arguments. -/
def codeOf (es : List Builtin.Entry) (given : Nat) : String :=
  match es with
  | [e] => match e.form [] given with
    | some f => ((CoreE.EProgram.print (written (f.run names .none)).1).splitOn "f(ctx").getLastD ""
    | none => "no form"
  | _ => "not one entry"

-- Two values go into the tuple that the signal delivers.
#guard ((codeOf (Builtin.methods (.signal () [int, str]) Front.Word.emit) 2).splitOn "op[make (int, String)]").length == 2
-- What the call leaves out is said by the arm of the sum, and the tail is a part of the last.
#guard ((codeOf (Builtin.methods loose Front.Word.call) 1).splitOn " A1](").length == 2
#guard ((codeOf (Builtin.methods loose Front.Word.call) 4).splitOn " A2](").length == 2
#guard codeOf (Builtin.methods loose Front.Word.call) 0 == "no form"
#guard (Builtin.methods (fn [int] int) Front.Word.callv { argument := some (.array str) }).isEmpty
#guard (Builtin.methods (.task int) Front.Word.detach).map (·.extra) == [some .self]
-- One signature for a function, and one for an async one.
#guard (Builtin.methods (.signal () [int]) Front.Word.connect).map (·.bound) == [false, true]
-- A task that waits for two values gives a record, which is their tuple in Core-E.
#guard (Builtin.statics .task Front.Word.of { argument := some (.signal () [int, str]), names := [4, 5] }).map (·.result []) ==
  [.task (.record [4, 5] [int, str])]
#guard ((codeOf (Builtin.statics .task Front.Word.of { argument := some (.signal () [int, str]), names := [4, 5] }) 1).splitOn
  "-> (Task[(int, String)])").length == 2
#guard (Builtin.statics .task Front.Word.any).map (·.result [int]) == [.task int, .task int]

/-! ## The engine's API -/

/-- A function that takes values of the types `ps` and gives an `r`, as C++ would say it. -/
def api (ps : List Ty) (r : Ty) (static := false) (rest := false) : Front.HostFunc :=
  { params := ps.map fun t => { name := 0, type := t.unnamed }, result := r.unnamed, static
    rest := if rest then some .variant else none }

/-- The rows that the code of the only form asks for. -/
def rowsOf (e : Option Builtin.Entry) (given : Nat) : List String :=
  match e with
  | none => ["no entry"]
  | some e => match e.form (List.replicate e.vars int) given with
    | none => ["no form"]
    | some f =>
      let (p, why) := written (f.run names .none)
      why.toList ++ ((CoreE.EProgram.print p).splitOn "\n").filter fun l =>
        (l.startsWith "prim " || l.startsWith "request ") && !l.startsWith "request rt." && !l.startsWith "request value."

abbrev v2 : Ty := .builtin .vector2
abbrev v2i : Ty := .builtin .vector2i
abbrev fl : Ty := .builtin .float

-- As tests/core-e/catalogue.py lists them for the API of 4.8.
#guard rowsOf ((Builtin.Host.create .vector2 { create := [api [fl, fl] .void], index := none, single := true })[0]?) 2 ==
  ["prim Vector2.new.float.float(float, float) -> Vector2"]
#guard rowsOf (Builtin.Host.binary .multiply .vector2 .float v2) 2 == ["prim Vector2.mul.float(Vector2, float) -> Vector2"]
#guard rowsOf (Builtin.Host.binary .greater .vector2 .vector2 (.builtin .bool)) 2 ==
  ["prim Vector2.lt.Vector2(Vector2, Vector2) -> bool"]
#guard rowsOf (Builtin.Host.binary .divide .vector2i .int v2i) 2 ==
  ["prim Vector2i.div.int(Vector2i, int) -> Vector2i pre divisorOk(#1) else IntDivByZero"]
#guard rowsOf (Builtin.Host.binary .modulo .vector2i .vector2i v2i) 2 ==
  ["prim Vector2i.mod.Vector2i(Vector2i, Vector2i) -> Vector2i pre Vector2i.divisorOk(#1) else IntDivByZero"]
#guard rowsOf (Builtin.Host.method .vector2 "lerp" (api [v2, fl] v2)) 2 == ["prim Vector2.lerp(Vector2, Vector2, float) -> Vector2"]
#guard rowsOf (Builtin.Host.method .string "contains" (api [str] (.builtin .bool))) 1 ==
  ["request String.contains(String, String) borrow [0, 1] { done(bool) }"]
#guard rowsOf (Builtin.Host.method .color "from_rgba8" (api [int, int, int, int] (.builtin .color) true)) 4 ==
  ["prim Color.from_rgba8(int, int, int, int) -> Color"]
#guard rowsOf (Builtin.Host.utility "sin" (api [fl] fl) 1) 1 == ["prim util.sin(float) -> float"]
#guard rowsOf (Builtin.Host.utility "randi" (api [] int) 0) 0 == ["request util.randi() { done(int) }"]

#guard rowsOf ((Builtin.Host.item .vector2 fl).map fun x => .plain _ _ x.1) 2 ==
  ["prim Vector2.axis(Vector2, int) -> float pre inRange(#1, 2) else IndexOutOfRange"]
#guard (Builtin.Host.item .rect2 v2).isNone
-- `xs.is_same_typed(ys)` on an `Array[int]`.
#guard (rowsOf (Builtin.Host.onContainer (.array int) .bareArray "is_same_typed" (api [.builtin .bareArray] (.builtin .bool))) 1).contains
  "request Array.is_same_typed(Array, Array) borrow [0, 1] { done(bool) }"

/-! ## Classes of the engine -/

abbrev nodeTy : Ty := .cls (.engine Front.Word.Node) []
abbrev mode : Ty := .enum_ (.engine none 7) []

/-- The rows of `x.m(...)` for the method `m` of `Node`, whose name is not one of the
language's. -/
def ofNode (f : Front.HostFunc) (given : Nat) : List String := rowsOf (Builtin.Host.ofClass Front.Word.Node 9999 f) given

-- As src/ops/ops.txt has it at engine-call. An object that is promised can be missing.
#guard ofNode (api [] nodeTy) 0 ==
  ["request engine.call.Node.x9999(Node) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok(Node) null(Fault) fault }"]
#guard ofNode (api [nodeTy] (.option nodeTy)) 1 ==
  ["request engine.call.Node.x9999(Node, Node) borrow [0, 1] yields pre @rt.object_alive(#0) else ObjectFreed " ++
    "pre @rt.object_alive(#1) else ObjectFreed { ok(Node?) }"]
-- An enum of the engine is an `int` in Core-E, in both directions.
#guard ofNode (api [mode] mode) 1 ==
  ["request engine.call.Node.x9999(Node, int) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed { ok(int) }"]
-- An `int` that has to fit in 8 bits (§6.2 point 2).
#guard ofNode { params := [{ name := 0, type := .builtin .int, range := some .uint8 }], result := .void } 1 ==
  ["request engine.call.Node.x9999(Node, int) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed " ++
    "pre fitsInt(#1, 0, 255) else NarrowInt { ok() }"]
-- `node.rpc("go", 1, 2)`: what follows the parameters goes as one array.
#guard (ofNode (api [.builtin .stringName] mode false true) 3).filter (·.startsWith "request engine") ==
  ["request engine.call.Node.x9999(Node, StringName, Array) borrow [0, 1, 2] yields pre @rt.object_alive(#0) else ObjectFreed { ok(int) }"]
#guard ofNode (api [.builtin .stringName] mode false true) 0 == ["no form"]
-- `obj.call("go", 1)` has a row of its own.
#guard (rowsOf (Builtin.Host.ofClass Front.Word.Object Front.Word.call (api [.builtin .stringName] .variant false true)) 2).any
  (·.startsWith "request object.call(Object, StringName, Array)")

/-- The types that the forms of an entry give, as far as their code keeps the rules. -/
def keeps (e : Option Builtin.Entry) (given : List Nat) : List (Nat × Ty) :=
  match e with
  | none => []
  | some e => given.filterMap fun n => (e.form [] n).bind fun f => if (unfit f).isNone then some (n, e.result []) else none

/-! ### Arguments that a call leaves out (§6.2 point 1) -/

/-- A function of the engine by its parameters, each with the default that it has. -/
def with_ (ps : List (Ty × Option Front.ConstVal)) (r : Ty) : Front.HostFunc :=
  { params := ps.map fun (t, d) => { name := 0, type := t.unnamed, default := d }, result := r.unnamed }

/-- What each number of arguments passes to the row `row`. -/
def passes (e : Option Builtin.Entry) (row : String) (given : List Nat) : List (Option String) :=
  given.map fun n => ((codeOf e.toList n).splitOn (row ++ "]("))[1]?.map fun s => (s.splitOn ") @").headD ""

-- `"a,b".split(",")`
#guard passes (Builtin.Host.method .string "split" (with_ [(str, some (.string "")), (.builtin .bool, some (.bool true)), (int, some (.int 0))]
    (.builtin .packedStringArray))) "String.split" [0, 1, 2, 3, 4] ==
  [some "x_1, \"\", true, 0", some "x_1, x_2, true, 0", some "x_1, x_2, x_3, 0", some "x_1, x_2, x_3, x_4", none]

/-- A method that has a parameter without a default, and one of each kind of default. -/
def many : Option Builtin.Entry := Builtin.Host.ofClass Front.Word.Node 9999 <| with_
  [(int, none), (.option nodeTy, some .none), (.builtin .bareCallable, some (.parts .bareCallable [])), (.array v2, some (.array none [])),
   (mode, some (.enum_ (.engine none 7) 3)), (.variant, some .none), (v2, some (.parts .vector2 [.float 0, .float 0]))] .void
#guard many.map (·.least) == some 1
#guard keeps many [0, 1, 2, 3, 4, 5, 6, 7] == [1, 2, 3, 4, 5, 6, 7].map (·, .void)
#guard passes many "engine.call.Node.x9999" [1, 7] ==
  [some "x_1, x_2, t_3, t_4, t_5, 3, t_7, t_8", some "x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8"]

/-- What the only argument of a method of type `t` becomes that is left out. -/
def leaves (t : Ty) (v : Front.ConstVal) : Bool :=
  let e := Builtin.Host.ofClass Front.Word.Node 9999 (with_ [(t, some v)] .void)
  e.any (·.least == 0) && keeps e [0, 1] == [(0, .void), (1, .void)]
-- The API of 4.8 has no container with something in it as a default, but an extension can.
#guard leaves (.array int) (.array none [.int 1, .int 2])
#guard leaves (.builtin .bareArray) (.array none [.int 1, .string "a", .array none []])
#guard leaves (.dict str v2) (.dict none [(.string "a", .parts .vector2 [.float 0, .float 0])])
#guard leaves (.builtin .bareDict) (.dict none [(.string "a", .int 1)])
#guard leaves (.builtin .packedInt32Array) (.parts .packedInt32Array [.int 1])
#guard leaves (.builtin .transform2D) (.parts .transform2D (List.replicate 3 (.parts .vector2 [.float 0, .float 0])))
-- What the host cannot tell has to be given.
#guard !leaves (.option nodeTy) .later
-- The row is that of the method, for calls with the argument and without: both have the same check.
def narrow (v : Int64) (given : Nat) : Nat :=
  ((ofNode { params := [{ name := 0, type := .builtin .int, default := some (.int v), range := some .uint8 }], result := .void } given).filter
    fun l => (l.splitOn "fitsInt").length == 2).length
#guard [narrow 255 0, narrow 256 0, narrow 255 1] == [1, 1, 1]

/-- `light.light_energy`, whose getter takes the number of the parameter, and `= v`. -/
def indexed : List (Option String) :=
  [(Builtin.Host.accessor Front.Word.Node 9999 (api [mode] fl) (some 3) []).map (unfit · |>.getD "fits"),
   (Builtin.Host.accessor Front.Word.Node 9998 (api [mode, fl] .void) (some 3) [fl]).map (unfit · |>.getD "fits"),
   (Builtin.Host.accessor Front.Word.Node 9998 (api [fl] .void) (some 3) [fl]).map (unfit · |>.getD "fits")]
#guard indexed == [some "fits", some "fits", none]

#guard [unfit (Builtin.Host.signal Front.Word.Node 9999 (.signal () [int])), unfit (Builtin.Host.singleton Front.Word.Node),
  unfit (Builtin.Host.new Front.Word.Node), unfit (Builtin.Host.aliveIfThere (Γ := [.option nodeTy]) nodeTy (.arg 0))] ==
  [none, none, none, none]
#guard rowsOf (Builtin.Host.tried Front.Word.Node 9999 (api [str] (.option nodeTy) true) mode) 1 ==
  ["request engine.try.Node.x9999(String) borrow [0] yields { ok(Result[Node, int]) failed(Fault) fault }"]

/-! ## Nodes, scenes and resources -/

abbrev enemy : Ty := .cls (.script ⟨3, 7⟩) []
abbrev resource : Ty := .cls (.engine Front.Word.Resource) []
def wanted (t : Ty) : Builtin.Around := { wanted := some t }

/-- A method of a class of the engine with these types, as the project says it. -/
def ofThe (c m : UInt32) (ps : List Ty) (r : Ty) (around : Builtin.Around := {}) : Option Builtin.Entry :=
  Builtin.Host.ofClass c m (api ps r) around

abbrev atPath : List Ty := [.builtin .nodePath]
#guard keeps (ofThe Front.Word.Node Front.Word.get_node atPath nodeTy) [1] == [(1, nodeTy)]
#guard keeps (ofThe Front.Word.Node Front.Word.get_node atPath nodeTy (wanted enemy)) [1] == [(1, enemy)]
#guard keeps (ofThe Front.Word.Node Front.Word.get_node_or_null atPath (.option nodeTy) (wanted enemy)) [1] == [(1, .option enemy)]
#guard keeps (ofThe Front.Word.Node Front.Word.get_parent [] (.option nodeTy)) [0] == [(0, .option nodeTy)]
#guard keeps (ofThe Front.Word.Node Front.Word.get_parent [] (.option nodeTy) (wanted enemy)) [0] == [(0, enemy)]
-- `get_owner()` stays loose, and `owner` does not.
#guard keeps (ofThe Front.Word.Node Front.Word.get_owner [] (.option nodeTy) (wanted enemy)) [0] == [(0, .option nodeTy)]
#guard [none, some enemy].map (fun t => (Builtin.owner t).1) == [.option nodeTy, enemy]
#guard [unfit (Builtin.owner none).2, unfit (Builtin.owner (some enemy)).2, unfit (Builtin.nodeAt enemy "%Head/Cam"),
  unfit (Builtin.parentAs enemy), unfit (Builtin.autoload "Game" enemy), unfit (Builtin.preloaded (Γ := []) (.packedScene enemy) "res://e.tscn"),
  unfit (Builtin.preloaded (Γ := []) resource "res://e.tres")] == List.replicate 7 none
#guard ((codeOf [.plain [nodeTy] _ (Builtin.nodeAt enemy "%Head/Cam")] 1).splitOn "node.get[Script3_7]](x_1, ^\"%Head/Cam\")").length == 2

-- `node.shoot.rpc(3, "a")` and `rpc_id(1, 3, "a")`
#guard keeps (Builtin.rpcOf false "shoot" [int, str]) [1, 2] == [(2, .void)]
#guard keeps (Builtin.rpcOf true "shoot" [int, str]) [2, 3] == [(3, .void)]
#guard keeps (Builtin.rpcOf false "stop" []) [0] == [(0, .void)]
#guard (rowsOf (Builtin.rpcOf true "shoot" [int]) 2).any
  (·.startsWith s!"request engine.call.Node.x{Front.Word.rpc_id}(Node, int, StringName, Array) borrow [0, 2, 3] yields")

#guard (Builtin.methods (.packedScene enemy) Front.Word.instantiate).flatMap (fun e => keeps (some e) [0, 1]) == [(0, enemy), (1, enemy)]
#guard (Builtin.methods (.packedScene enemy) Front.Word.pack).flatMap (fun e => keeps (some e) [1]) == [(1, Builtin.errorTy)]
-- A `PackedScene` whose root nobody knows gives a `Node`.
#guard keeps (ofThe Front.Word.PackedScene Front.Word.instantiate [int] (.option nodeTy)) [1] == [(1, nodeTy)]
#guard (Builtin.called Front.Word.load 1).flatMap (fun e => keeps (some e) [1]) == [(1, .option resource)]
#guard (Builtin.called Front.Word.load 1 (wanted (.packedScene enemy))).flatMap (fun e => keeps (some e) [1]) ==
  [(1, .option (.packedScene enemy))]

-- `control.position`, whose setter is not in the API; of what can be null, `null` is None.
-- Also of an object that is counted, as an `Image`.
#guard [str, .variant, .option nodeTy, v2].flatMap (fun t => [nodeTy, resource, Builtin.object].flatMap fun c =>
  [unfit (Builtin.Host.readByName c "position" t), unfit (Builtin.Host.writeByName c "position" t)]) == List.replicate 24 none

-- A copy has the type of what is copied, where the flags keep the script.
#guard keeps (ofThe Front.Word.Node Front.Word.duplicate [int] nodeTy (wanted enemy)) [1] == [(1, enemy)]
#guard keeps (ofThe Front.Word.Node Front.Word.duplicate [int] (.option nodeTy)) [1] == [(1, nodeTy)]
#guard keeps (ofThe Front.Word.Resource Front.Word.duplicate [.builtin .bool] resource) [1] == [(1, resource)]
#guard rowsOf (ofThe Front.Word.Node Front.Word.duplicate [int] nodeTy (wanted enemy)) 1 ==
  [s!"request engine.call.Node.x{Front.Word.duplicate}(Node, int) borrow [0] yields pre @rt.object_alive(#0) else ObjectFreed " ++
    "{ ok(Node) null(Fault) fault }",
   "request object.as[Script3_7](Object) borrow [0] { done(Script3_7?) }",
   "request object.deliver[Script3_7](Script3_7) yields { done(Script3_7) failed(Fault) fault }"]

-- `find_children("*", "Camera2D")`, and without a literal class
def children (around : Builtin.Around) : Option Builtin.Entry :=
  Builtin.Host.ofClass Front.Word.Node Front.Word.find_children { api [str, str] (.array nodeTy) with filter := some 1 } around
#guard keeps (children (wanted enemy)) [2] == [(2, .array enemy)]
#guard keeps (children {}) [2] == [(2, .array nodeTy)]

end Problems.Table.Builtin
