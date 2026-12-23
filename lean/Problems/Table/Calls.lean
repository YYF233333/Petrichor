import Problems.Table.Walk

/-
Examples for reading what has a name, and for calls with one signature (docs/spec 03 §3.3,
02 §2.1.2 and §2.1.4), in a project of three files:

    class_name Base extends Node                class_name Main extends RefCounted
    var hp: int                                 var name: String
    func hurt(n: int, crit: bool = ...) -> int  var other: Base
    static func made(n: int) -> Base            var twin: Main
    static var total: int                       func _init(n: int)
                                                func greet(who: String) -> String
    class_name Child extends Base               func pair(a: Main, b: Main) -> void
    func hurt(n: int, crit: bool = ...) -> int  func many(a: int, ...rest: Array[int]) -> int
                                                struct Pos: var x: float; var y: float = ...
                                                enum Shape { Dot, Circle(r: float) }
                                                signal done
                                                interface Hit: func area() -> float
                                                var target: Hit
                                                enum Dir { Up, Down }
                                                var maybe: int?, floats: Array[float], any: Variant
                                                var some: Array[int]?, ages: Dictionary[String, int]
                                                var twins: Array[Main], spot: Pos, crate: Crate
                                                struct Crate: var item: Main; var count: int
                                                const LIMIT: int = ...
                                                var speed: int: set(v): ...
                                                class Three: func _iter_init(state: Array) -> bool
                                                    func _iter_next(state: Array) -> bool
                                                    func _iter_get(state: Variant) -> int
                                                interface Marked: var points: PackedVector2Array
                                                    @readonly var fixed: PackedVector2Array
                                                    var goal: Vector2
                                                struct Bag: xs: Array[float]
                                                static var level: int: get: ... set(v): ...

`go d e goal` works `e` out in the code of the function `d`, and holds the code to
`Check.Fit`. What the codes of errors are is in tests/front/diagnostics.txt.
-/

namespace Problems.Table.Calls
open Check Out Types Syntax Problems.Table.Walk
open Front (Decl DeclView Fact HostFunc ParamDecl)

def words : List String :=
  Front.words.toList ++ ["Base", "hp", "hurt", "n", "crit", "made", "total", "Main", "name", "other", "twin", "greet", "who", "pair",
    "a", "b", "many", "rest", "Pos", "x", "y", "Shape", "Dot", "Circle", "r", "done", "Hit", "area", "target", "Child", "sin", "abstract",
    "reflect", "nowhere", "z", "Dir", "Up", "Down", "maybe", "floats", "any_", "some_", "ages", "twins", "spot", "Crate", "item", "count",
    "crate", "LIMIT", "speed", "v", "points", "size_only",
    "Three", "state", "_iter_init", "_iter_next", "_iter_get", "Marked", "fixed", "goal", "Bag", "xs", "level"]

/-- `any` and `some` are words of the language or of Lean. -/
def w (s : String) : NameId := .ofNat (words.idxOf (if s = "some" then "some_" else if s = "any" then "any_" else s))

def dn (kind : Front.DeclKind) (parent : Nat × Nat) (name : String) (e : Decl := { kind, parent := none, name := none }) : Decl :=
  { e with kind, parent := some ⟨.ofNat parent.1, .ofNat parent.2⟩, name := some (w name) }

def p (name : String) (default rest : Bool := false) : ParamDecl := { name := some (w name), typed := true, default, elided := false, rest }

def decls : List (DeclId × Decl) :=
  [(⟨1, 0⟩, { kind := .cls, parent := none, name := some (w "Base") }),
   (⟨1, 1⟩, { dn .var (1, 0) "hp" with pub := true, typed := true }),
   (⟨1, 2⟩, { dn .func (1, 0) "hurt" with pub := true, body := true, params := [p "n", p "crit" true] }),
   (⟨1, 3⟩, { dn .func (1, 0) "made" with pub := true, static := true, body := true, params := [p "n"] }),
   (⟨1, 4⟩, { dn .var (1, 0) "total" with pub := true, static := true, typed := true }),
   (⟨2, 0⟩, { kind := .cls, parent := none, name := some (w "Main") }),
   (⟨2, 1⟩, { dn .var (2, 0) "name" with typed := true }),
   (⟨2, 2⟩, { dn .var (2, 0) "other" with typed := true }),
   (⟨2, 3⟩, { dn .func (2, 0) "greet" with body := true, params := [p "who"] }),
   (⟨2, 4⟩, dn .struct_ (2, 0) "Pos"),
   (⟨2, 5⟩, { dn .field (2, 4) "x" with typed := true }),
   (⟨2, 6⟩, { dn .field (2, 4) "y" with typed := true, init := true }),
   (⟨2, 7⟩, { dn .enum_ (2, 0) "Shape" with payload := true }),
   (⟨2, 8⟩, dn .case (2, 7) "Dot"),
   (⟨2, 9⟩, dn .case (2, 7) "Circle"),
   (⟨2, 10⟩, { dn .field (2, 9) "r" with typed := true }),
   (⟨2, 11⟩, { dn .func (2, 0) "_init" with body := true, params := [p "n"] }),
   (⟨2, 12⟩, { dn .var (2, 0) "twin" with typed := true }),
   (⟨2, 13⟩, { dn .func (2, 0) "pair" with body := true, params := [p "a", p "b"] }),
   (⟨2, 14⟩, { dn .func (2, 0) "many" with body := true, params := [p "a", p "rest" false true] }),
   (⟨2, 15⟩, dn .signal (2, 0) "done"),
   (⟨2, 16⟩, dn .iface (2, 0) "Hit"),
   (⟨2, 17⟩, dn .func (2, 16) "area"),
   (⟨2, 18⟩, { dn .var (2, 0) "target" with typed := true }),
   (⟨2, 19⟩, dn .enum_ (2, 0) "Dir"),
   (⟨2, 20⟩, dn .case (2, 19) "Up"),
   (⟨2, 21⟩, dn .case (2, 19) "Down"),
   (⟨2, 22⟩, { dn .var (2, 0) "maybe" with typed := true }),
   (⟨2, 23⟩, { dn .var (2, 0) "floats" with typed := true }),
   (⟨2, 24⟩, { dn .var (2, 0) "any" with typed := true }),
   (⟨2, 25⟩, { dn .var (2, 0) "some" with typed := true }),
   (⟨2, 26⟩, { dn .var (2, 0) "ages" with typed := true }),
   (⟨2, 27⟩, { dn .var (2, 0) "twins" with typed := true }),
   (⟨2, 28⟩, { dn .var (2, 0) "spot" with typed := true }),
   (⟨2, 29⟩, dn .struct_ (2, 0) "Crate"),
   (⟨2, 30⟩, { dn .field (2, 29) "item" with typed := true }),
   (⟨2, 31⟩, { dn .field (2, 29) "count" with typed := true }),
   (⟨2, 32⟩, { dn .var (2, 0) "crate" with typed := true }),
   (⟨2, 33⟩, { dn .const (2, 0) "LIMIT" with typed := true, init := true }),
   (⟨2, 34⟩, { dn .var (2, 0) "speed" with typed := true, setter := some .inline }),
   (⟨2, 35⟩, dn .cls (2, 0) "Three"),
   (⟨2, 36⟩, { dn .func (2, 35) "_iter_init" with body := true, params := [p "state"] }),
   (⟨2, 37⟩, { dn .func (2, 35) "_iter_next" with body := true, params := [p "state"] }),
   (⟨2, 38⟩, { dn .func (2, 35) "_iter_get" with body := true, params := [p "state"] }),
   (⟨2, 39⟩, dn .iface (2, 0) "Marked"),
   (⟨2, 40⟩, { dn .var (2, 39) "points" with typed := true }),
   (⟨2, 41⟩, { dn .var (2, 39) "fixed" with typed := true, annotations := [Front.Word.readonly] }),
   (⟨2, 42⟩, { dn .var (2, 39) "goal" with typed := true }),
   (⟨2, 43⟩, dn .struct_ (2, 0) "Bag"),
   (⟨2, 44⟩, { dn .field (2, 43) "xs" with typed := true }),
   (⟨2, 45⟩, { dn .var (2, 0) "level" with typed := true, static := true, getter := some .inline, setter := some .inline }),
   (⟨3, 0⟩, { kind := .cls, parent := none, name := some (w "Child") }),
   (⟨3, 1⟩, { dn .func (3, 0) "hurt" with body := true, params := [p "n", p "crit" true] })]

def engine (s : String) : ClassRef := .engine (w s)
def base : View := .cls (.script ⟨1, 0⟩) []
def main : View := .cls (.script ⟨2, 0⟩) []
def pos : View := .struct_ ⟨2, 4⟩ []
def three : View := .cls (.script ⟨2, 35⟩) []
def marked : View := .iface ⟨2, 39⟩ []
def bag : View := .struct_ ⟨2, 43⟩ []
def crate : View := .struct_ ⟨2, 29⟩ []
def shape : View := .enum_ (.script ⟨2, 7⟩) []
def hit : View := .iface ⟨2, 16⟩ []
def boolT : View := .builtin .bool

/-- The types of the parts. -/
def types : List ((DeclId × Front.Part) × View) :=
  [((⟨1, 1⟩, .value), intT), ((⟨1, 2⟩, .param 0), intT), ((⟨1, 2⟩, .param 1), boolT), ((⟨1, 2⟩, .result), intT),
   ((⟨1, 3⟩, .param 0), intT), ((⟨1, 3⟩, .result), base), ((⟨1, 4⟩, .value), intT),
   ((⟨2, 1⟩, .value), strT), ((⟨2, 2⟩, .value), base), ((⟨2, 3⟩, .param 0), strT), ((⟨2, 3⟩, .result), strT),
   ((⟨2, 5⟩, .value), fltT), ((⟨2, 6⟩, .value), fltT), ((⟨2, 10⟩, .value), fltT), ((⟨2, 11⟩, .param 0), intT), ((⟨2, 11⟩, .result), .void),
   ((⟨2, 12⟩, .value), main), ((⟨2, 13⟩, .param 0), main), ((⟨2, 13⟩, .param 1), main), ((⟨2, 13⟩, .result), .void),
   ((⟨2, 14⟩, .param 0), intT), ((⟨2, 14⟩, .param 1), .array intT), ((⟨2, 14⟩, .result), intT),
   ((⟨2, 17⟩, .result), fltT), ((⟨2, 18⟩, .value), hit), ((⟨2, 22⟩, .value), .option intT), ((⟨2, 23⟩, .value), .array fltT),
   ((⟨2, 24⟩, .value), .variant), ((⟨2, 25⟩, .value), .option (.array intT)), ((⟨2, 26⟩, .value), .dict strT intT), ((⟨2, 27⟩, .value), .array main),
   ((⟨2, 28⟩, .value), pos), ((⟨2, 30⟩, .value), main), ((⟨2, 31⟩, .value), intT), ((⟨2, 32⟩, .value), crate), ((⟨2, 33⟩, .value), intT),
   ((⟨2, 34⟩, .value), intT),
   ((⟨2, 36⟩, .param 0), .builtin .bareArray), ((⟨2, 36⟩, .result), boolT), ((⟨2, 37⟩, .param 0), .builtin .bareArray), ((⟨2, 37⟩, .result), boolT),
   ((⟨2, 38⟩, .param 0), .variant), ((⟨2, 38⟩, .result), intT),
   ((⟨2, 40⟩, .value), .builtin .packedVector2Array), ((⟨2, 41⟩, .value), .builtin .packedVector2Array), ((⟨2, 42⟩, .value), .builtin .vector2),
   ((⟨2, 44⟩, .value), .array fltT), ((⟨2, 45⟩, .value), intT),
   ((⟨3, 1⟩, .param 0), intT), ((⟨3, 1⟩, .param 1), boolT), ((⟨3, 1⟩, .result), intT)]

def sin : HostFunc := { params := [{ name := 0, type := fltT }], result := fltT }

def fact : (f : Fact) → f.Ans
  | .text m => words.getD m.toNat ""
  | .name s => w s
  | .counts => ⟨8, 4⟩
  | .decl x => decls.lookup x
  | .members x => (decls.filter (·.2.parent == some x)).map (·.1)
  | .named x m => (decls.filter fun e => e.2.name == some m && e.2.parent == some x).map (·.1)
  | .global m =>
    match words.getD m.toNat "" with
    | "Base" => [.decl ⟨1, 0⟩] | "Main" => [.decl ⟨2, 0⟩] | "Child" => [.decl ⟨3, 0⟩]
    | "Object" | "RefCounted" | "Node" => [.host (.engine m)]
    | "sin" => [.utility sin]
    | _ => []
  | .hostClass c =>
    if c = engine "Object" then some { base := none, depth := 0, create := none }
    else if c = engine "Node" then some { base := some (engine "Object"), depth := 1, create := some { params := [], result := .cls c [] } }
    else if c = engine "RefCounted" then some { base := some (engine "Object"), depth := 1, create := none }
    else none
  | .hostMember (.cls c) m =>
    let points : View := .builtin .packedVector2Array
    if c = engine "Node" && m = w "points" then some (some c, .prop points (some points) none none none none)
    else if c = engine "Node" && m = w "size_only" then some (some c, .prop points none none none none none) else none
  | .hostMember (.builtin b) m =>
    let method (ps : List View) (r : View) (changes : Bool) : Option (Option ClassRef × Front.HostMember) :=
      some (none, .method { params := ps.map fun t => { name := 0, type := t }, result := r, changes })
    if b = .packedVector2Array then
      if m = w "append" then method [.builtin .vector2] boolT true else if m = w "clear" then method [] .void true
      else if m = w "size" then method [] intT false else none
    else if b = .bareArray then if m = w "append" then method [.variant] .void true else none
    else if b != .vector2 then none else if m = w "x" || m = w "y" then some (none, .prop fltT (some fltT) none none none none) else none
  | f => (inferInstance : Inhabited f.Ans).default

def baseOf (c : DeclId) : ClassApp :=
  if c = ⟨1, 0⟩ then ⟨engine "Node", []⟩ else if c = ⟨3, 0⟩ then ⟨.script ⟨1, 0⟩, []⟩ else ⟨engine "RefCounted", []⟩

def item : (i : Front.Item) → i.Ans
  | .base c => some (baseOf c)
  | .iface _ => ⟨{ parents := [], depth := 0 }, false⟩
  | .cls c => ⟨{ base := baseOf c, implements := [], depth := if c = ⟨3, 0⟩ then 3 else 2 }, false⟩
  | .params _ => ⟨[], false⟩
  | .type d p => types.lookup (d, p)
  | i => (inferInstance : Inhabited i.Ans).default

def view : DeclView := ⟨fact, item⟩

/-- `Main` is a RefCounted, so its values carry a holding. -/
def weight : Ty → Emit.Weight
  | .option t => weight t
  | .result a b => (weight a).with (weight b)
  | t => if t = main.ty || t = hit.ty || t = crate.ty || t = three.ty || t = marked.ty then { owns := true, object := true, seen := true }
    else if t = bag.ty then { owns := true } else Sample.weight t

def names : Names :=
  { Sample.names with
    weight
    field := fun n => words.getD n.toNat ""
    parts := fun t => if t = shape then [("Dot", []), ("Circle", [fltT])] else [] }

def typeDecls : W (List CoreK.TypeDecl) := do
  let f ← names.id fltT.ty
  let node (n : CoreK.TyNode) : W CoreK.TyId := modifyGet fun w => let (i, tables) := w.tables.type n {}; (i, { w with tables })
  return [.data (names.decl ⟨2, 4⟩) #[] (← node (.record #[("x", f), ("y", f)])),
    .data (names.decl ⟨2, 29⟩) #[] (← node (.record #[("item", ← names.id main.ty), ("count", ← names.id intT.ty)])),
    .data (names.enum ⟨2, 7⟩) #[] (← node (.sum #[("Dot", #[]), ("Circle", #[("r", f)])])),
    .data (names.enum ⟨2, 19⟩) #[] (← node (.sum #[("Up", #[]), ("Down", #[])]))]

/-- The code of `d` in the class `C`, with `self`. -/
def context (d : DeclId) (C : View) (self : Option Any) : Cx :=
  { N := names, here := here view { piece := .body ⟨d, .func⟩, decl := d, self := true }, decl := "f", self, view := C }

def go (e : Expr) (goal : Option View := none) (d : DeclId := ⟨2, 3⟩) (C : View := main) (v : DeclView := view) : Is :=
  let step (self : Option Any) :=
    let cx := context d C self
    cx.valueFor e.id (pure goal) (Walk.expr cx e)
  let s := (step Option.none).run v {}
  let missing := s.reports.filterMap fun d => match d.issue with | .internal m => (m.splitOn ": not written yet").head? | _ => none
  if !missing.isEmpty then .unwritten missing.reverse
  else if !s.reports.isEmpty then
    .err <| (s.reports.map fun d => (d.issue.code, match d.at_ with | .code ⟨_, .node n⟩ | .code ⟨_, .name n⟩ | .code ⟨_, .operator n _⟩ => n | _ => 999)).mergeSort (·.2 ≤ ·.2)
  else match (s.slot e.id).got with
    | Got.val t =>
      let code : Vals [Rows.receiver names C.ty] → W (Val t.ty) := fun | .cons self .nil => fun w =>
        let s := (step (some ⟨_, self⟩)).run v { code := w }
        match (s.slot e.id) with
        | { got := .val _, made := some v, .. } => ((v.checked t.ty).getD (nothing t.ty), s.code)
        | _ => (.lit t.ty .none 0, s.code)
      match (Sample.written code names typeDecls).2 with
      | none => .a t
      | some why => .unfit why
    | _ => .unfit "no type"

/-! ## Writing trees: each node gets a number of its own -/

def nm (n : Nat) (s : String) : Expr := .name (l n) (w s)
def id (s : String) : Option Ident := some { name := w s, token := 0 }
def dot (n : Nat) (s : String) : Link := .member (l n) (id s)
def arg (e : Expr) : Arg := .value e
def named (n : Nat) (s : String) (e : Expr) : Arg := .named (l n) { name := w s, token := 0 } e
def call (n : Nat) (as : List Arg) : Link := .call (l n) as

/-! ## Reading -/

#guard go (nm 0 "name") = .a strT
#guard go (nm 0 "other") = .a base
#guard go (nm 0 "twin") = .a main
#guard go (.self (l 0)) = .a main
#guard go (.postfix (l 0) (.self (l 1)) [dot 2 "name"]) = .a strT
#guard go (.postfix (l 0) (nm 1 "other") [dot 2 "hp"]) = .a intT
#guard go (.postfix (l 0) (nm 1 "twin") [dot 2 "twin", dot 3 "name"]) = .a strT
#guard go (.postfix (l 0) (nm 1 "Base") [dot 2 "total"]) = .a intT
#guard go (.postfix (l 0) (nm 1 "Shape") [dot 2 "Dot"]) = .a shape
#guard go (nm 0 "done") = .a (.signal (some []) [])
#guard go (nm 0 "PI") = .a fltT
#guard go (nm 0 "nowhere") = .err [("undeclared", 0)]
#guard go (.postfix (l 0) (nm 1 "other") [dot 2 "z"]) = .err [("no_member", 2)]
-- A type is no value, nor is a case with fields (§2.3.7, §2.1.4).
#guard go (nm 0 "Pos") = .err [("no_value", 0)]
#guard go (.postfix (l 0) (nm 1 "Shape") [dot 2 "Circle"]) = .err [("no_value", 2)]
#guard go (.super (l 0)) = .err [("super_value", 0)]

/-! ## Calls -/

#guard go (.postfix (l 0) (nm 1 "greet") [call 2 [arg (str 3)]]) = .a strT
#guard go (.postfix (l 0) (nm 1 "greet") [call 2 [arg (nm 3 "name")]]) = .a strT
#guard go (.postfix (l 0) (.self (l 1)) [dot 2 "greet", call 3 [arg (str 4)]]) = .a strT
#guard go (.postfix (l 0) (nm 1 "greet") [call 2 [arg (int 3)]]) = .err [("mismatch", 3)]
#guard go (.postfix (l 0) (nm 1 "greet") [call 2 []]) = .err [("arg_count", 2)]
#guard go (.postfix (l 0) (nm 1 "greet") [call 2 [named 3 "who" (str 4)]]) = .err [("named_arg", 3)]
-- The type of a call does not hang on its arguments, so there is one error and not two.
#guard go (.postfix (l 0) (nm 1 "greet") [call 2 [arg (int 3)]]) (some strT) = .err [("mismatch", 3)]
#guard go (.postfix (l 0) (nm 1 "greet") [call 2 [arg (int 3)]]) (some intT) = .err [("mismatch", 0), ("mismatch", 3)]
#guard go (.postfix (l 0) (nm 1 "greet") [call 2 [arg (nm 3 "nowhere")]]) = .err [("undeclared", 3)]
-- Some can be left out, others are a tail.
#guard go (.postfix (l 0) (nm 1 "other") [dot 2 "hurt", call 3 [arg (int 4)]]) = .a intT
#guard go (.postfix (l 0) (nm 1 "other") [dot 2 "hurt", call 3 [arg (int 4), arg (bool 5)]]) = .a intT
#guard go (.postfix (l 0) (nm 1 "other") [dot 2 "hurt", call 3 [arg (int 4), arg (bool 5), arg (int 6)]]) = .err [("arg_count", 3)]
#guard go (.postfix (l 0) (nm 1 "many") [call 2 [arg (int 3), arg (int 4), arg (int 5)]]) = .a intT
#guard go (.postfix (l 0) (nm 1 "many") [call 2 [arg (int 3), arg (int 4), arg (str 5)]]) = .err [("mismatch", 5)]
#guard go (.postfix (l 0) (nm 1 "many") [call 2 []]) = .err [("arg_count", 2)]
-- Static ones, an interface, `super`, and two objects read for one call.
#guard go (.postfix (l 0) (nm 1 "Base") [dot 2 "made", call 3 [arg (int 4)]]) = .a base
#guard go (.postfix (l 0) (nm 1 "target") [dot 2 "area", call 3 []]) = .a fltT
#guard go (.postfix (l 0) (.super (l 1)) [dot 2 "hurt", call 3 [arg (int 4)]]) none ⟨3, 1⟩ (.cls (.script ⟨3, 0⟩) []) = .a intT
#guard go (.postfix (l 0) (nm 1 "pair") [call 2 [arg (nm 3 "twin"), arg (nm 4 "twin")]]) = .err [("no_value", 0)]
#guard go (.postfix (l 0) (nm 1 "twin") [dot 2 "greet", call 3 [arg (.postfix (l 4) (nm 5 "twin") [dot 6 "name"])]]) = .a strT
-- New objects, and values made of fields.
#guard go (.postfix (l 0) (nm 1 "Main") [dot 2 "new", call 3 [arg (int 4)]]) = .a main
#guard go (.postfix (l 0) (nm 1 "Main") [dot 2 "new", call 3 []]) = .err [("arg_count", 3)]
#guard go (.postfix (l 0) (nm 1 "Node") [dot 2 "new", call 3 []]) = .a (.cls (engine "Node") [])
#guard go (.postfix (l 0) (nm 1 "Pos") [call 2 [named 3 "x" (int 4)]]) = .a pos
#guard go (.postfix (l 0) (nm 1 "Pos") [call 2 [named 3 "y" (flt 4), named 5 "x" (flt 6)]]) = .a pos
#guard go (.postfix (l 0) (nm 1 "Pos") [call 2 [named 3 "x" (flt 4)], dot 5 "y"]) = .a fltT
#guard go (.postfix (l 0) (nm 1 "Pos") [call 2 []]) = .err [("missing_fields", 2)]
#guard go (.postfix (l 0) (nm 1 "Pos") [call 2 [arg (flt 3)]]) = .err [("unnamed_field", 3)]
#guard go (.postfix (l 0) (nm 1 "Pos") [call 2 [named 3 "z" (flt 4)]]) = .err [("named_arg", 3)]
#guard go (.postfix (l 0) (nm 1 "Pos") [call 2 [named 3 "x" (flt 4), named 5 "x" (flt 6)]]) = .err [("duplicate", 5)]
#guard go (.postfix (l 0) (nm 1 "Shape") [dot 2 "Circle", call 3 [named 4 "r" (int 5)]]) = .a shape
#guard go (.postfix (l 0) (nm 1 "Shape") [dot 2 "Circle", call 3 []]) = .err [("missing_fields", 3)]
-- The engine's and the language's own.
#guard go (.postfix (l 0) (nm 1 "sin") [call 2 [arg (int 3)]]) = .a fltT
#guard go (.postfix (l 0) (nm 1 "sin") [call 2 [arg (str 3)]]) = .err [("mismatch", 3)]
-- What is no function.
#guard go (.postfix (l 0) (nm 1 "name") [call 2 []]) = .err [("not_callable", 1)]
#guard go (.postfix (l 0) (nm 1 "greet") [call 2 [arg (str 3)], call 4 []]) = .err [("not_callable", 2)]

end Problems.Table.Calls
