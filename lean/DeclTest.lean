import Front.Check.ToyScene
import Front.Check.Scene
import Front.Check.Decl.Tables
import Front.Check.Decl.Items
import Front.Message
import Std.Data.HashMap

/-
The checks on declarations, on the examples of tests/front/decl. A line that has to have
an error ends in `#!` and its codes; every other line has to have none. `engine.txt` has
the classes of the engine that the examples use.

Each item is worked out by the call for it (`Front.Resolve`), round after round until
nothing waits any more. What the call for a value would tell is read off a literal.
-/

open Types Front Check Check.Toy

def dir : System.FilePath := ".." / "tests" / "front" / "decl"

/-! ## The view -/

/-- An answer for each item that is worked out, by the declaration that it is of. -/
abbrev Known := Std.HashMap DeclId (List ((i : Item) × i.Ans))

structure World where
  made   : List Made
  engine : List Made
  names  : Array String
  paths  : List (UInt32 × String)
  files  : List Toy.File := []
  byId   : Std.HashMap DeclId Made := {}
  under  : Std.HashMap DeclId (List DeclId) := {}
  deriving Inhabited

namespace World
variable (w : World)

def name (s : String) : NameId := match w.names.idxOf? s with | some i => .ofNat i | none => 0xFFFFFFF0

/-- A type of the engine's classes, which name only classes and value types. -/
partial def hostType : Syntax.TypeExpr → View
  | .path (.mk _ (.mk _ n args) _ _) marks =>
    let t : View := match languageType (w.names.getD n.toNat ""), args with
      | some (.type t), _ => t.unnamed
      | some .array, [t] => .array (hostType t)
      | some .array, _ => .builtin .bareArray
      | some .dict, _ => .builtin .bareDict
      | some .void, _ => .void
      | _, _ => .cls (.engine n) []
    marks.toNat.repeat .option t
  | _ => .variant

def hostClass (n : NameId) : Option Made := w.engine.find? fun m => m.decl.kind == .cls && m.decl.name == some n

def hostBase (m : Made) : Option NameId :=
  match m.source.extends_ with
  | some ⟨_, .path (.mk _ (.mk _ b _) _ _)⟩ => some b
  | _ => none

partial def hostDepth (n : NameId) : Nat :=
  match (w.hostClass n).bind hostBase with
  | some b => hostDepth b + 1
  | none => 0

def hostMember (m : Made) : HostMember :=
  let type (p : Part) : View := ((m.source.typeOf p).map w.hostType).getD .variant
  let first := type .value
  match m.decl.kind with
  | .func => .method
    { params := m.decl.params.zipIdx.map fun (p, i) =>
        { name := p.name.getD 0, type := type (.param i), default := if p.optional then some .later else none }
      result := (m.source.type.map w.hostType).getD .void
      static := m.decl.static
      virtual := m.decl.annotations.contains (w.name "virtual") }
  | .signal => .signal (.signal none (m.decl.parts.map type))
  | .const => .const (.builtin .int) (some 0)
  | .enum_ => .enum_ false
  | _ => .prop first (some first) none none none none

partial def hostFind (c n : NameId) : Option (NameId × HostMember) := do
  let m ← w.hostClass c
  match w.engine.find? fun x => x.decl.parent == some m.id && x.decl.name == some n with
  | some x => return (c, w.hostMember x)
  | none => hostFind (← hostBase m) n

def members (d : DeclId) : List DeclId := w.under.getD d []

def named (d : DeclId) (n : NameId) : List DeclId :=
  (w.members d).flatMap fun m =>
    match w.byId.get? m with
    | some x =>
      if x.decl.name == some n then [m]
      else if x.decl.kind == .enum_ && x.decl.name.isNone then
        (w.members m).filter fun c => (w.byId.get? c).any (·.decl.name == some n)
      else []
    | none => []

/-- A class by its global name. -/
def classNamed (s : String) : Option ClassRef :=
  match w.made.find? fun m => m.decl.name == some (w.name s) && m.decl.parent.isNone && m.id.file != 0 with
  | some m => some (.script m.id)
  | none => if (w.hostClass (w.name s)).isSome then some (.engine (w.name s)) else none

def saved (f : UInt32) : Option Saved :=
  (w.files.find? fun x => x.number == f && !x.objects.isEmpty).map (·.saved w.paths w.classNamed)

def fact : (f : Fact) → f.Ans
  | .text n => w.names.getD n.toNat ""
  | .name s => w.name s
  | .path f => (w.paths.lookup f).getD ""
  | .counts => ⟨w.made.length + 1, w.made.length + 1⟩
  | .decl d => (w.byId.get? d).map (·.decl)
  | .members d => w.members d
  | .named d n => w.named d n
  | .global n =>
    (w.made.filterMap fun m =>
      if m.decl.name == some n && (m.decl.parent.isNone || m.decl.parent == some ⟨0, 0⟩)
      then some (.decl m.id) else none) ++
    (if (w.hostClass n).isSome then [.host (.engine n)] else [])
  | .hostClass (.engine n) => (w.hostClass n).map fun m =>
      { base := (hostBase m).map .engine, depth := w.hostDepth n, create := none }
  | .hostNames (.engine n) => match w.hostClass n with
    | some m => (w.engine.filter (·.decl.parent == some m.id)).filterMap (·.decl.name)
    | none => []
  | .hostMember (.builtin .vector2) n =>
    if [w.name "x", w.name "y"].contains n then
      some (none, .prop (.builtin .float) (some (.builtin .float)) none none none none)
    else none
  | .hostMember (.cls (.engine c)) n => (w.hostFind c n).map fun (o, m) => (some (.engine o), m)
  | .resource _ p => match w.paths.find? (·.2 == p) with
    | some (f, _) =>
      match (w.saved f).bind (·.objects.head?) with
      | some o => if o.path.isSome then .scene (some (o.cls.script.getD (.engine o.cls.native))) else .other o.cls.native
      | none => .script (.script ⟨f, 0⟩)
    | none => .missing
  | .saved f => w.saved f
  | .autoloads => w.files.flatMap fun f => f.autoloads.map fun (_, name, path) =>
      { name, resource := .script (.script ⟨Toy.fileOf w.paths path, 0⟩), global := true }
  | f => (inferInstance : Inhabited f.Ans).default

def view (known : Known) : DeclView where
  fact := w.fact
  item i := ((known.getD i.owner []).findSome? fun ⟨j, a⟩ => if h : j = i then some (h ▸ a) else none).getD default

/-! ## Working out the items -/

/-- What `@parent` and `@owner` name, with the number of the annotation. -/
def _root_.Check.Toy.Made.wants (m : Made) : List (Part × Nat × Syntax.Expr) :=
  m.annotations.zipIdx.filterMap fun
    | (.mk _ (some n) _ [x], i) =>
      if n.name == w.name "parent" then some (.parent, i, x) else if n.name == w.name "owner" then some (.owner, i, x) else none
    | _ => none

/-- The value of a literal. All else counts as known only later. -/
def literal : Syntax.Expr → ConstVal
  | .literal _ (.int n) => .int n
  | .unary _ .negate (.literal _ (.int n)) => .int (-n)
  | .literal _ (.float x) => .float x
  | .literal _ (.string s) => .string s
  | .literal _ (.bool b) => .bool b
  | _ => .later

def items : List Item :=
  let classes := w.made.filter (·.decl.kind == .cls)
  w.made.flatMap fun m =>
    let d := m.id
    (if m.decl.kind == .const && !m.decl.typed then .alias d none :: classes.map fun c => .alias d (some c.id) else []) ++
    (match m.decl.kind with
      | .cls => [.base d, .cls d, .required d]
      | .iface => [.iface d]
      | .case => [.const d]
      | _ => []) ++
    (if m.decl.typeParams.isEmpty then [] else [.params d]) ++ m.decl.parts.map (.type d) ++
    (m.wants w).map (fun (p, _) => .type d p) ++ [.legal d]

/-- The number that a literal writes. -/
def number : Syntax.Expr → Option Int64
  | .literal _ (.int n) => some n
  | .unary _ .negate (.literal _ (.int n)) => some (-n)
  | _ => none

/-- The type of a literal, or of `C.new()`. -/
def valueType (v : DeclView) (d : DeclId) : Syntax.Expr → Option View
  | .literal _ (.int _) | .unary .. => some (.builtin .int)
  | .literal _ (.float _) => some (.builtin .float)
  | .literal _ (.string _) => some (.builtin .string)
  | .literal _ (.bool _) => some (.builtin .bool)
  | .postfix _ (.name at_ n) [.member _ (some m), .call _ _] =>
    if m.name == Front.Word.new then
      match v.typeAt { decl := d } false (.name at_.id n) with | .ok t => some t.unnamed | _ => none
    else none
  | _ => none

def header (v : DeclView) (i : Item) (s : i.Source) : i.Ans × List Out.Diag :=
  match v.header? i s with
  | some (a, r) => (a, r.errors.map fun (n, why) => Out.ofWhy (.decl i.owner) i.under n why)
  | none => (default, [])

/-- The variables of a class and the ones above that begin empty (§5.1.2). -/
def empty (v : DeclView) : Nat → DeclId → List DeclId
  | 0, _ => []
  | k + 1, c =>
    ((w.members c).filter fun m => (v.decl? m).any fun e =>
      e.kind == .var && !e.static && !e.init && !e.annotations.contains (v.name "late") && !e.annotations.contains (v.name "onready") &&
        (v.item (.type m .value)).any fun t => !Front.mayHave (v.env c) .default t.ty v) ++
    match v.item (.base c) with
    | some ⟨.script b, _⟩ => empty v k b
    | _ => []

/-- The call for an item, with what it reports. -/
def work (v : DeclView) (m : Made) : (i : Item) → i.Ans × List Out.Diag
  | .alias k u => header v (.alias k u) (m.init.getD (.hole ⟨0, 0, 0, false⟩ .missing))
  | .base c => header v (.base c) m.source.extends_
  | .params d => header v (.params d) m.source.typeParams
  | .cls c => header v (.cls c) m.source.interfaces
  | .iface i => header v (.iface i) m.source.interfaces
  | .type d p =>
    if let some (_, _, .type _ t) := (m.wants w).find? (·.1 == p) then header v (.type d p) (.written t) else
    let value := match p with | .param i => (m.defaults[i]?).join | .value => m.init | _ => none
    match m.source.typeOf p, value with
    | some t, _ => header v (.type d p) (.written t)
    | none, some e => (own v (.type d p) (.inferred e)).getD (valueType v d e, [])
    | none, none =>
      (own v (.type d p) (.omitted (match p with | .param i => (m.source.params[i]?).map (·.loc) | _ => none))).getD (none, [])
  | .const c =>
    match m.init with
    | some e => (match number e with | some n => .value (.int n) | none => .failed, [])
    | none => (own v (.const c) none).getD (.failed, [])
  | .legal d => (own v (.legal d) m.source).getD (false, [])
  -- No `_init` of the examples has a body, so none fills anything.
  | .required c => (w.empty v v.walkBound c, [])
  | _ => (default, [])
where
  own (v : DeclView) (i : Item) (s : i.Source) : Option (i.Ans × List Out.Diag) :=
    (declItem v i s).map fun a => (a.ans, a.diags)

def known : Known := Id.run do
  let mut k : Known := {}
  let all := w.items
  for _ in List.range 12 do
    let v := w.view k
    let mut next : Known := {}
    for i in all do
      let m := (w.byId.get? i.owner).getD default
      next := next.insert i.owner (⟨i, (w.work v m i).1⟩ :: next.getD i.owner [])
    k := next
  return k

/-! ## The reports -/

/-- The file and line of a place. -/
def line (p : Out.Place) : UInt32 × Nat :=
  let d := match p.piece with | .decl d => d | .body b => b.owner
  let m := (w.byId.get? d).getD default
  let node := match p.spot with | .node n | .name n | .operator n _ => n
  -- The header of a file has several lines.
  let own := match p.piece with
    | .body ⟨_, .annotation i⟩ => m.noteLines[i]?
    | _ => none
  let head := if node == 0 then none else (m.heads.find? (·.1 ≤ node)).map (·.2)
  (d.file, (own <|> head).getD m.line)

/-- What the bodies of the annotations check once they have the values of the arguments. -/
def arguments (m : Made) : Out.Judge Unit Unit := .each <|
  (m.annotations.zipIdx.filterMap fun
    | (.mk _ (some n) _ xs, i) => some (args_2_5 (noteAt m.id i) n.name xs fun x => pure (literal x))
    | _ => none) ++
  (m.wants w).map fun (p, i, x) => nodeOf_2_5 m.id i p (if p == .parent then "parent" else "owner") x

def _root_.Check.Toy.File.own (f : Toy.File) : Own where
  object i := !(f.objects[i]?).any (·.inner)
  parent i := !(f.objects[i]?).any (·.below)
  given i key := !(f.objects[i]?).any (·.given.any fun (_, k, _, inner) => k == key && inner)
  connection i := !(f.connections[i]?).any (·.inner)
  use i := !(f.uses[i]?).any (·.inner)

def savedReports (v : DeclView) : List Out.Diag :=
  (savedOut v none).diags ++ w.files.flatMap fun f => (savedOut v (some f.number) f.own).diags

/-- What the names in the files mean: the line, the part of the text, and the name of the declaration. -/
def savedNames (v : DeclView) : List (Nat × String × String) :=
  w.files.flatMap fun f => (savedOut v (some f.number) f.own).uses.map fun u =>
    let text := f.nameAt u.spot
    let part := match u.cut with
      | some (a, b) => (text.toUTF8.extract a.toNat b.toNat)
      | none => ((text.splitOn ":").headD "").toUTF8
    let name := match u.symbol with | .decl d => ((v.decl? d).bind (·.name)).map (v.fact <| .text ·) | _ => none
    (f.line u.spot, String.fromUTF8! part, name.getD "")

/-- The file and line of a report. -/
def standsAt : Out.Stand → Option (UInt32 × Nat)
  | .code p => some (w.line p)
  | .saved f s => ((w.files.find? (·.number == f)).map (·.line s)).map (f, ·)
  | .autoload n => w.files.findSome? fun f =>
      (f.autoloads.find? (w.name ·.2.1 == n)).map fun (l, _, _) => (f.number, l)

/-- What `Out.DeclOk` asks of the tables of a declaration, where it is broken. -/
def tableErrors (v : DeclView) : List (Nat × String) :=
  w.made.flatMap fun m =>
    if m.id.file == 0 then [] else
    let o := declOut v m.id m.decl m.source
    let rs := m.source.raws
    let name (s : Out.Symbol) : String := ((s.name? v rs).map fun n => v.fact (.text n)).getD "?"
    let bad (b : Bool) (s : String) : List (Nat × String) := if b then [] else [(m.line, s)]
    let clean := !o.diags.any Out.Diag.isError && o.because.isEmpty && w.items.all fun i => i.owner != m.id || !i.failed (v.item i)
    bad (Out.sorted (fun a b => a.mark.lt b.mark) o.uses) "its names are not in order" ++
    o.uses.flatMap (fun u => bad (u.symbol.exists_ v rs) s!"{name u.symbol} does not exist" ++
      bad (u.mark.names v rs u.symbol) s!"{name u.symbol} has another name") ++
    o.same.flatMap (fun (a, b) => bad (name a == name b && a.exists_ v rs && b.exists_ v rs) s!"{name a} is not {name b}") ++
    bad (!clean || Out.covers rs o.uses) "a name has no meaning"

/-- The tables as text, for a reader. -/
def tables (v : DeclView) : List String :=
  w.made.flatMap fun m =>
    if m.id.file == 0 then [] else
    let o := declOut v m.id m.decl m.source
    let name (s : Out.Symbol) : String :=
      (match s with
        | .decl d => s!"declaration {d.file}.{d.path} " | .typeParam _ => "type parameter " | .hostClass _ => "engine's class "
        | .hostMember .. => "engine's member " | .language _ => "language " | .file f => s!"file {f}" | _ => "") ++
      ((s.name? v m.source.raws).map fun n => v.fact (.text n)).getD ""
    (if o.uses.isEmpty then [] else [s!"  {m.line} names {", ".intercalate (o.uses.map fun u => name u.symbol)}"]) ++
    o.same.map fun (a, b) => s!"  {m.line} keeps {name a} as {name b}"

def reports (v : DeclView) : List Out.Diag :=
  w.savedReports v ++ w.made.flatMap fun m =>
    if m.id.file == 0 then [] else
    let own := w.items.filter fun i => i.owner == m.id && !(i matches .alias _ (some _))
    own.flatMap (fun i => (w.work v m i).2) ++ (declOut v m.id m.decl m.source).diags ++
      ((w.arguments m).run v ()).2

end World

/-! ## Texts that no program brings yet

tests/front/texts.py makes a page of every text that a user can read, from real programs. What
these cannot bring, as no part finds it yet or C++ knows no scenes, comes from here: a line with
its mark between « and », and the issue. A sample goes when a program brings its text. -/

/-- The declarations that the samples speak of. -/
def sampleText : String :=
"class_name Door
extends Node
struct Hit:
	var damage: int
	var kind: String
struct Loop:
	var next: Loop
enum Mode { OPEN, SHUT }
interface Named:
	func title() -> String
class Stack[T]:
	pass
class Key extends Resource:
	func use():
var speed: int
var target: Node?
const FIRST = 1
const SECOND = 2
func open(times: int) -> int:
func step():
signal opened
"

/-- `n` numbers a name of the sample, and `c` finds one of its declarations. -/
def bodySamples (n : String → NameId) (c : String → DeclId) : List (String × Out.Issue) :=
  let int : Ty := .builtin .int
  let float : Ty := .builtin .float
  let string : Ty := .builtin .string
  let node : Ty := .cls (.engine (n "Node")) []
  let key : Ty := .cls (.script (c "Key")) []
  let hit : Ty := .struct_ (c "Hit") []
  let mode : Ty := .enum_ (.script (c "Mode")) []
  let task : Ty := .task int
  let result : Ty := .result int string
  [("	print(«speeed»)", .undeclared (n "speeed")),
   ("	node.«hp» -= 1", .noMember (n "hp") (some node)),
   ("	x.«title»()    # x: T, and T: Named & Sized", .ambiguousMember (n "title")),
   ("static func make() -> void: print(«speed»)", .noSelf),
   ("	«door._init»()", .initCall),
   ("	«super.title()»", .noBody (n "title")),
   ("	load(«\"res://no.png\"»)", .noFile "res://no.png"),
   ("enum Mode { OPEN = «SHUT», SHUT }", .laterCase (n "SHUT")),
   ("const «FIRST» = SECOND + 1", .cycle [.const (c "FIRST"), .const (c "SECOND")]),
   ("static var «speed» := target", .cycle [.type (c "speed") .value, .type (c "target") .value]),
   ("class_name «Door»", .cycle [.loaded (c "Door").file, .loaded 2]),
   ("	speed = «1.5»", .mismatch float int),
   ("	mode = «1»", .mismatch int mode),
   ("	floats = «ints»", .mismatch (.array int) (.array float)),
   ("	speed = «\"fast\"»", .mismatch string int),
   ("	print(«step()»)", .noValue),
   ("	var xs := «[]»", .untyped),
   ("	var x := «1 if open else \"a\"»", .noCommonType [int, string]),
   ("	print(speed «+» \"a\")", .noOperator .add int string),
   ("	print(«-»\"a\")", .noUnary .negate string),
   ("	if «speed» is Node: pass", .notTestable int node),
   ("	if target is «Node?»: pass", .badTarget (.option node)),
   ("	«speed»()", .notCallable int),
   ("	open«()»", .argCount 1 (some 1) 0),
   ("	open«(1, 2, 3)»", .argCount 1 (some 2) 3),
   ("	open«()»", .argCount 1 none 0),
   ("	open(«times» = 1)", .namedArg (n "times")),
   ("	var h := Hit(«1», \"a\")", .unnamedField [n "damage", n "kind"]),
   ("	var h := Hit«(damage = 1)»", .missingFields [n "kind"]),
   ("	print(max«(1, \"a\")»)", .overload [int, string] false),
   ("	print(max«(1, 2)»)", .overload [int, int] true),
   ("	var s := «Stack.new»()", .needsTypeArgs [n "T"]),
   ("	«Key.new»()", .abstractNew (n "Key")),
   ("	var g := «f.bind(1)»", .bindLengths),
   ("func step() -> void: «await wait()»", .awaitPlace),
   ("	await «speed»", .notAwaitable int),
   ("var a: int = «find()?»", .tryPlace),
   ("	print(«speed»?)", .notTryable int),
   ("	print(«find()»?)    # in a function that returns int", .tryResult (.option int) int),
   ("	«work()»    # an async function", .dropped task),
   ("	«save()»    # returns Result[int, String]", .dropped result),
   ("	print(«speed»)    # declared without a value", .unassigned (n "speed")),
   ("	print(«target»)    # in _init, before it is set", .emptySlot (n "target")),
   ("	«FIRST» = 2", .notWritable .const),
   ("	var f := func(): «count» = 1", .notWritable .captured),
   ("	«damage» = 1    # in a function of the struct", .notWritable .structSelf),
   ("	«items.size» = 1", .notWritable .readonly),
   ("	«make().damage» = 1", .notWritable .temporary),
   ("	«title[0]» = \"a\"", .notWritable .string),
   ("	return «1»    # in a function that returns void", .returnsValue),
   ("	«return»", .returnsNothing int),
   ("func «open»(times: int) -> int:", .noReturn int),
   ("	«break»", .outsideLoop),
   ("	for x in «1.5»: pass", .notIterable float),
   ("	while true: «f» = func(x = f.call()): return x", .loopTypes [n "f"]),
   ("const FIRST = «randi()»", .notConst),
   ("const FIRST = «1 / 0»", .constFails),
   ("	match «speed»:", .notExhaustive []),
   ("	match «mode»:", .notExhaustive [n "SHUT"]),
   ("		«\"a\"»: pass    # in match speed", .badPattern int),
   ("		«[var a, 1]», [1, var b]: pass", .alternatives (n "a")),
   ("	print(«$Body»)", .noNode "Body"),
   ("	door.call(«\"step\"»)", .notByName (n "step")),
   ("func open[T: Node & «Resource»](x: T) -> void: pass", .boundsExclude (.cls (.engine (n "Resource")) []) node),
   ("class Iron extends «Lock»:    # Lock has a class Lock too", .twoMeanings (n "Lock")),
   ("enum Last { TOP = 9223372036854775807, «OVER» }", .enumOverflow),
   ("	«key.amount» = 1", .sharedResource),
   ("	Input.is_action_pressed(«action»)    # action: String", .textConversion (some (n "action")) string (.builtin .stringName)),
   ("	print(get_node_or_null(«\"Body\"»))", .nodeNowhere "Body"),
   ("	print(get_node(«\"/root/Music\"»))", .rootPath (n "Music")),
   ("	var x := «Loop()»", .lacks (.struct_ (c "Loop") []) .finite),
   ("	var x: Variant = «work()»", .lacks task .data),
   ("	engine_dictionary[«hit»] = 1", .lacks hit .nativeKey),
   ("«@onready» class Key:", .annotation (n "onready") .kind),
   ("func «open»(times: int) -> int:", .internal "calls: not written yet"),
   ("	var k: Key = «node»", .mismatch node key)]

/-- Of a file with a scene or a resource: what stands there, and what the script says of it. -/
def savedSamples (n : String → NameId) (c : String → DeclId) :
    List (String × Out.SavedSpot × Out.Issue × List DeclId) :=
  let int : Ty := .builtin .int
  let node : Ty := .cls (.engine (n "Node")) []
  let node2D : Ty := .cls (.engine (n "Node2D")) []
  [("«speed = \"fast\"»", .given 1 "speed", .mismatch (.builtin .string) int, []),
   ("«speed = 5»", .given 1 "speed", .notByName (n "speed"), [c "speed"]),
   ("[node «name=\"Door\"» type=\"Node\" parent=\".\"]", .object 1, .missingFields [n "target"], [c "target"]),
   ("[node «name=\"Door\"» type=\"Node\"]", .object 0, .orphanFields [n "target"], [c "target"]),
   ("[node «name=\"Door\"» type=\"Node\" parent=\".\"]", .object 1, .notBelow node node2D, []),
   ("[node «name=\"Door\"» type=\"Node\" parent=\".\"]", .object 1, .mount .abstract, []),
   ("[node «name=\"Door\"» type=\"Node\" parent=\".\"]", .object 1, .mount .generic, []),
   ("[node «name=\"Door\"» type=\"Timer\" parent=\".\"]", .object 1, .mount (.base (n "Node2D") (n "Timer")), []),
   ("[node «name=\"Door\"» type=\"Node\" parent=\".\"]", .object 1, .mount .init, []),
   ("[node «name=\"Door\"» type=\"Node\"]", .object 0, .mount .owner, []),
   ("[node «name=\"Door\"» type=\"Button\" parent=\".\"]", .object 1, .mount (.clash [n "text"]), []),
   ("«target = NodePath(\"Body\")»", .given 1 "target", .noNode "Body", []),
   ("[connection signal=\"opened\" from=\".\" to=\"Gone\" «method=\"step\"»]", .method 0, .noNode "", []),
   ("[connection signal=\"opened\" from=\".\" to=\".\" «method=\"shut\"»]", .method 0, .noMember (n "shut") (some (.cls (.script (c "Door")) [])), []),
   ("[connection signal=\"opened\" from=\".\" to=\".\" «method=\"step\"»]", .method 0, .notByName (n "step"), [c "step"]),
   ("[connection «signal=\"opened\"» from=\".\" to=\".\" method=\"step\"]", .signal 0, .notByName (n "opened"), [c "opened"]),
   ("[connection signal=\"pressed\" from=\".\" to=\".\" «method=\"open\"»]", .method 0, .override (n "open") (.count (1, some 1) (0, some 0)), [c "open"]),
   ("[connection signal=\"pressed\" from=\".\" to=\".\" «method=\"step\"» unbinds=1]", .method 0, .override (n "step") (.unbinds 1 0), [c "step"]),
   ("[connection signal=\"toggled\" from=\".\" to=\".\" «method=\"open\"»]", .method 0, .override (n "open") (.param 0 int (some (.builtin .bool))), [c "open"]),
   ("tracks/0/path = «NodePath(\".:speed\")»", .use 0, .notByName (n "speed"), [c "speed"]),
   ("tracks/0/path = «NodePath(\"Body:position\")»", .use 0, .animationTarget, [])]

/-- Code, line and text of each sample, at the class of the file or at the declaration that the
issue is of. -/
def sampleRows (base : World) : Except String (List String) := do
  let p ← Toy.read sampleText base.names
  let made := base.made ++ p.made
  let extra := ["speeed", "hp", "a", "times", "Music", "onready", "shut", "Node2D", "f", "text", "Lock", "action"]
  let w : World := { base with
    made, names := p.names ++ (extra.filter (!p.names.contains ·)).toArray, paths := p.paths ++ [(2, "res://gate.pet")], files := []
    byId := made.foldl (fun t m => t.insert m.id m) {}
    under := made.foldr (fun m t => match m.decl.parent with | some q => t.insert q (m.id :: t.getD q []) | none => t) {} }
  let v := w.view w.known
  let find (s : String) : DeclId := ((p.made.find? fun m => m.decl.name == some (w.name s)).map (·.id)).getD ⟨1, 0⟩
  let hidden : Out.Diag := ⟨.notPub (w.name "speed"), .code ⟨.body ⟨⟨2, 0⟩, .func⟩, .node 1⟩, [.code (Out.declPlace v (find "speed"))]⟩
  let row (line : String) (d : Out.Diag) : String := s!"{d.issue.code}\u001f{line}\u001f{d.text v}"
  let place (i : Out.Issue) : Out.Stand :=
    match i with
    | .cycle (x :: _) => .code ⟨.decl x.owner, .name 0⟩
    | _ => .code ⟨.body ⟨find "open", .func⟩, .node 1⟩
  return row "	door.«speed» = 2    # in another file" hidden :: (bodySamples w.name find).map (fun (line, i) => row line ⟨i, place i, []⟩) ++
    (savedSamples w.name find).map fun (line, spot, i, also) =>
      row line ⟨i, .saved 2 spot, also.map fun d => .code (Out.declPlace v d)⟩

/-! ## The examples -/

/-- Whether each line has the errors that it wants. -/
def right (base : World) (show_ : Bool) (path : System.FilePath) : IO Bool := do
  let file := path.fileName.getD ""
  match Toy.read (← IO.FS.readFile path) base.names with
  | .error e => IO.println s!"FAIL {file}: {e}"; return false
  | .ok p =>
    let made := base.made ++ p.made
    let mut names := p.names
    let mut files := []
    for (f, path, ls) in p.others do
      match Toy.readScene f ls names with
      | .error e => IO.println s!"FAIL {file} {path}: {e}"; return false
      | .ok (x, ns) =>
        names := ns
        files := files ++ [x]
    let w : World := { base with
      made, names, paths := p.paths, files
      byId := made.foldl (fun t m => t.insert m.id m) {}
      under := made.foldr (fun m t => match m.decl.parent with | some q => t.insert q (m.id :: t.getD q []) | none => t) {} }
    let v := w.view w.known
    let found := (w.reports v).filterMap fun d => (w.standsAt d.at_).map (·, d)
    let mut good := true
    if show_ then for l in w.tables v do IO.println l
    for (line, why) in w.tableErrors v do
      good := false
      IO.println s!"FAIL {file}:{line}: {why}"
    for (line, part, name) in w.savedNames v do
      if show_ then IO.println s!"{file}:{line} names {part}"
      if part != name then
        good := false
        IO.println s!"FAIL {file}:{line} {part} is not the name of {name}"
    for (f, l) in p.lines do
      let here := (found.filter (·.1 == (f, l.number))).map (·.2)
      let codes := (here.map (·.issue.code)).mergeSort
      if show_ then
        for d in here do
          let also := (d.pointsTo v).filterMap fun s => (w.standsAt s).map fun (_, l) => s!"{l}"
          IO.println s!"{file}:{l.number} {d.issue.code}: {d.text v}{if also.isEmpty then "" else s!" (see {", ".intercalate also})"}"
      if codes != l.wants.mergeSort then
        good := false
        IO.println s!"FAIL {file} {(p.paths.lookup f).getD ""}:{l.number}\n  wants {l.wants.mergeSort}, has {codes}"
        for d in here do IO.println s!"    {d.text v}"
    return good

def prelude : String :=
  "struct ConversionError:\n\tvar message: String\nenum CancelReason { REQUESTED, OWNER_FREED, AWAITED_FREED }\n"

/-- With the names of examples: only those, and with the texts of the errors. With `--samples`:
the texts that tests/front/texts.py asks for. -/
def main (args : List String) : IO UInt32 := do
  let fixed := words.toList ++ ["virtual"]
  let own ← IO.ofExcept (Toy.read prelude fixed.toArray 0)
  let host ← IO.ofExcept (Toy.read (← IO.FS.readFile (dir / "engine.txt")) own.names 0)
  let base : World := { made := own.made, engine := host.made, names := host.names, paths := [] }
  if args == ["--samples"] then
    for row in ← IO.ofExcept (sampleRows base) do IO.println row
    return 0
  let files := ((← dir.readDir).map (·.path)).filter (·.extension == some "pet") |>.qsort (·.toString < ·.toString)
  let files := if args.isEmpty then files else files.filter fun f => args.contains (f.fileStem.getD "")
  let mut bad := 0
  for f in files do
    unless ← right base (!args.isEmpty) f do bad := bad + 1
  IO.println s!"{files.size} files, {bad} with a line that is not as it should be"
  return if bad == 0 then 0 else 1
