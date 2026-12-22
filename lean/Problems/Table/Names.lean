import Front.Check.Names

/-
Examples for the lookup of names, worked out from docs/spec 02 §2.1.4, §2.3, §2.4 and
§2.6.3 by hand:

    class_name Base extends Node                 # file 1
    pub var hp: int
    var secret: int
    static var made: int
    const MAX: int = 9
    signal hit
    func _init(): pass

    class_name Main extends Base                 # file 2
    var count: int
    static func total(): ...
    const LIMIT: int = 5
    enum { RED, BLUE }
    class Inner:
        var own: int
        func run(): ...
    struct S:
        var x: int
        func f(): ...
        static func of(): ...
    func pick[T](): ...
    class Deep extends Base:
        func g(): ...
    enum Dir { UP, LEFT, UPLEFT = ... }
    pub class Stack[E] extends Node:
        pub var top: E
        pub func _init(): ...
    pub class Ints extends Stack[int]: pass
    interface Shape:
        func area() -> int
    interface Solid extends Shape: pass
    pub class Broken[Q] extends Nowhere:     # there is no Nowhere: reported at this line
        pub var mine: int
        static func calm(): ...
        func act(): ...
        class Kid:
            func play(): ...

    pub class Open extends Node:
        pub func act(): ...
    pub class Over extends Open:
        func act(): ...                          # public, as what it overrides
        func calm(): ...
    pub class Again extends Over:
        func act(): ...                          # so is this

    class_name Other                             # file 3
    func h(): ...

The engine has the class `Node` with the property `name` and the constant `READY`, the
singleton `Input` and the functions `sin` and `cos`; `Game` and `cos` are autoloads whose
script is `Other`.
-/

namespace Problems.Table.Names
open Check Out Types
open Front (Decl DeclView Fact Item ClassLinks HostMember HostClass HostFunc)

/-- The language's words first, as in every project. -/
def names : List String :=
  Front.words.toList ++ ["Object", "RefCounted", "Node", "Base", "Main", "Other", "hp", "secret", "made", "MAX", "hit", "_init", "count",
   "total", "LIMIT", "RED", "BLUE", "Inner", "own", "run", "S", "x", "f", "of", "pick", "T", "Deep", "g", "Dir", "UP",
   "LEFT", "UPLEFT", "Stack", "E", "top", "Ints", "Shape", "area", "Solid", "h", "name", "READY", "Input", "sin", "Game",
   "nowhere", "new", "len", "PI", "Some", "int", "PackedScene", "Broken", "Q", "mine", "calm", "act", "Kid", "play", "Open", "Over", "Again", "cos"]

def n (s : String) : NameId := .ofNat (names.idxOf s)

def d (kind : Front.DeclKind) (parent : Nat × Nat) (name : String) (e : Decl := { kind, parent := none, name := none }) : Decl :=
  { e with kind, parent := some ⟨.ofNat parent.1, .ofNat parent.2⟩, name := if name = "" then none else some (n name) }

def decls : List (DeclId × Decl) :=
  [(⟨1, 0⟩, { kind := .cls, parent := none, name := some (n "Base") }),
   (⟨1, 1⟩, { d .var (1, 0) "hp" with pub := true, typed := true }),
   (⟨1, 2⟩, { d .var (1, 0) "secret" with typed := true }),
   (⟨1, 3⟩, { d .var (1, 0) "made" with typed := true, static := true }),
   (⟨1, 4⟩, { d .const (1, 0) "MAX" with typed := true, init := true }),
   (⟨1, 5⟩, d .signal (1, 0) "hit"),
   (⟨1, 6⟩, { d .func (1, 0) "_init" with body := true }),
   (⟨2, 0⟩, { kind := .cls, parent := none, name := some (n "Main") }),
   (⟨2, 1⟩, { d .var (2, 0) "count" with typed := true }),
   (⟨2, 2⟩, { d .func (2, 0) "total" with static := true, body := true }),
   (⟨2, 3⟩, { d .const (2, 0) "LIMIT" with typed := true, init := true }),
   (⟨2, 4⟩, d .enum_ (2, 0) ""),
   (⟨2, 5⟩, d .case (2, 4) "RED"),
   (⟨2, 6⟩, d .case (2, 4) "BLUE"),
   (⟨2, 7⟩, d .cls (2, 0) "Inner"),
   (⟨2, 8⟩, { d .var (2, 7) "own" with typed := true }),
   (⟨2, 9⟩, { d .func (2, 7) "run" with body := true }),
   (⟨2, 10⟩, d .struct_ (2, 0) "S"),
   (⟨2, 11⟩, { d .field (2, 10) "x" with typed := true }),
   (⟨2, 12⟩, { d .func (2, 10) "f" with body := true }),
   (⟨2, 13⟩, { d .func (2, 10) "of" with static := true, body := true }),
   (⟨2, 14⟩, { d .func (2, 0) "pick" with typeParams := [n "T"], body := true }),
   (⟨2, 15⟩, d .cls (2, 0) "Deep"),
   (⟨2, 16⟩, { d .func (2, 15) "g" with body := true }),
   (⟨2, 17⟩, d .enum_ (2, 0) "Dir"),
   (⟨2, 18⟩, d .case (2, 17) "UP"),
   (⟨2, 19⟩, d .case (2, 17) "LEFT"),
   (⟨2, 20⟩, { d .case (2, 17) "UPLEFT" with init := true }),
   (⟨2, 21⟩, { d .cls (2, 0) "Stack" with pub := true, typeParams := [n "E"] }),
   (⟨2, 22⟩, { d .var (2, 21) "top" with pub := true, typed := true }),
   (⟨2, 23⟩, { d .func (2, 21) "_init" with pub := true, body := true }),
   (⟨2, 24⟩, { d .cls (2, 0) "Ints" with pub := true }),
   (⟨2, 25⟩, d .iface (2, 0) "Shape"),
   (⟨2, 26⟩, { d .func (2, 25) "area" with typed := true }),
   (⟨2, 27⟩, d .iface (2, 0) "Solid"),
   (⟨2, 28⟩, { d .cls (2, 0) "Broken" with pub := true, typeParams := [n "Q"] }),
   (⟨2, 29⟩, { d .var (2, 28) "mine" with pub := true, typed := true }),
   (⟨2, 30⟩, { d .func (2, 28) "calm" with static := true, body := true }),
   (⟨2, 31⟩, { d .func (2, 28) "act" with body := true }),
   (⟨2, 32⟩, d .cls (2, 28) "Kid"),
   (⟨2, 33⟩, { d .func (2, 32) "play" with body := true }),
   (⟨2, 34⟩, { d .cls (2, 0) "Open" with pub := true }),
   (⟨2, 35⟩, { d .func (2, 34) "act" with pub := true, body := true }),
   (⟨2, 36⟩, { d .cls (2, 0) "Over" with pub := true }),
   (⟨2, 37⟩, { d .func (2, 36) "act" with body := true }),
   (⟨2, 38⟩, { d .func (2, 36) "calm" with body := true }),
   (⟨2, 39⟩, { d .cls (2, 0) "Again" with pub := true }),
   (⟨2, 40⟩, { d .func (2, 39) "act" with body := true }),
   (⟨3, 0⟩, { kind := .cls, parent := none, name := some (n "Other") }),
   (⟨3, 1⟩, { d .func (3, 0) "h" with body := true })]

def engine (s : String) : ClassRef := .engine (n s)
def int : View := .builtin .int
def sin : HostFunc := { params := [{ name := 0, type := .builtin .float }], result := .builtin .float }
def nodeName : HostMember := .prop (.builtin .stringName) (some (.builtin .stringName)) none none none none
def ready : HostMember := .const int (some 13)

def fact : (f : Fact) → f.Ans
  | .text m => names.getD m.toNat ""
  | .name s => n s
  | .counts => ⟨16, 8⟩
  | .decl x => decls.lookup x
  | .members x => (decls.filter (·.2.parent == some x)).map (·.1)
  | .named x m => (decls.filter fun e => e.2.name == some m && (e.2.parent == some x ||
      -- The cases of the enum without a name are names of `Main`.
      e.2.parent == some ⟨2, 4⟩ && x == ⟨2, 0⟩)).map (·.1)
  | .global m =>
    match names.getD m.toNat "" with
    | "Base" => [.decl ⟨1, 0⟩] | "Main" => [.decl ⟨2, 0⟩] | "Other" => [.decl ⟨3, 0⟩]
    | "Game" => [.autoload (some (.script ⟨3, 0⟩))]
    | "Object" | "RefCounted" | "Node" | "Input" => [.host (.engine m)]
    | "sin" => [.utility sin]
    -- An autoload with the name of a function.
    | "cos" => [.autoload (some (.script ⟨3, 0⟩)), .utility sin]
    | _ => []
  | .hostClass c =>
    if c = engine "Object" then some { base := none, depth := 0, create := none }
    else if c = engine "Node" then some { base := some (engine "Object"), depth := 1, create := some { params := [], result := .cls c [] } }
    else if c = engine "RefCounted" then some { base := some (engine "Object"), depth := 1, create := none }
    else if c = engine "Input" then some { base := some (engine "Object"), depth := 1, create := none, singleton := true }
    else none
  | .hostMember h m =>
    if h = .cls (engine "Node") ∧ m = n "name" then some (some (engine "Node"), nodeName)
    else if h = .cls (engine "Node") ∧ m = n "READY" then some (some (engine "Node"), ready)
    else none
  | f => (inferInstance : Inhabited f.Ans).default

def item : (i : Item) → i.Ans
  | .base c =>
    if c = ⟨1, 0⟩ ∨ c = ⟨2, 21⟩ ∨ c = ⟨2, 34⟩ then some ⟨engine "Node", []⟩
    else if c = ⟨2, 36⟩ then some ⟨.script ⟨2, 34⟩, []⟩
    else if c = ⟨2, 39⟩ then some ⟨.script ⟨2, 36⟩, []⟩
    else if c = ⟨2, 0⟩ ∨ c = ⟨2, 15⟩ then some ⟨.script ⟨1, 0⟩, []⟩
    else if c = ⟨2, 24⟩ then some ⟨.script ⟨2, 21⟩, [.builtin .int]⟩
    else if c = ⟨2, 28⟩ then none
    else some ⟨engine "RefCounted", []⟩
  | .iface i => if i = ⟨2, 27⟩ then ⟨{ parents := [⟨⟨2, 25⟩, []⟩], depth := 1 }, false⟩ else ⟨{ parents := [], depth := 0 }, false⟩
  | .params _ => ⟨[{}], false⟩
  | i => (inferInstance : Inhabited i.Ans).default

def view : DeclView := ⟨fact, item⟩

/-! ## What the lookups give -/

inductive Is where
  | thing (t : Thing)
  | err (code : String)
  /-- No answer and no report: it rests on what the call for the item reports. -/
  | rests (i : Item)
  | other
  deriving DecidableEq

def run (j : Judge St Thing) : Is :=
  match j.run view {} with
  | (.ok t, []) => .thing t
  | (.error _, [e]) => .err e.issue.code
  | (.error (.item i), []) => .rests i
  | _ => .other

/-- In the code of `d`. -/
def site (d : DeclId) (self : Bool := true) : Site := ⟨.body ⟨d, .func⟩, d, self⟩
def alone (d : DeclId) (s : String) (self : Bool := true) : Is := run (bare (site d self) 0 (n s))
def called (s : String) : Option Thing :=
  match (calledByName (σ := St) (n s)).run view {} with | (.ok t, []) => t | _ => none
def dot (d : DeclId) (t : View) (s : String) : Is := run (member (site d) 0 t (n s))
def of (d : DeclId) (t : Front.Named) (s : String) : Is := run (static (site d) 0 t (n s))

def main : View := .cls (.script ⟨2, 0⟩) []
def pick : DeclId := ⟨2, 14⟩
def total : DeclId := ⟨2, 2⟩
def inner : DeclId := ⟨2, 9⟩
def deep : DeclId := ⟨2, 16⟩
def inS : DeclId := ⟨2, 12⟩
def h : DeclId := ⟨3, 1⟩
def decl (f p : UInt32) (args : List View := []) : Is := .thing (.decl ⟨f, p⟩ args)

-- In a method of Main: its own names, what it inherits, and the engine's.
#guard alone pick "count" = decl 2 1
#guard alone pick "hp" = decl 1 1
#guard alone pick "secret" = decl 1 2
#guard alone pick "name" = .thing (.host (.cls (engine "Node")) (n "name") nodeName)
#guard alone pick "RED" = decl 2 5
#guard alone pick "Inner" = .thing (.type (.decl ⟨2, 7⟩ []))
#guard alone pick "T" = .thing (.type (.type (.param ⟨pick, 0⟩)))
#guard alone pick "Node" = .thing (.type (.type (.cls (engine "Node") [])))
#guard alone pick "Main" = .thing (.type (.decl ⟨2, 0⟩ []))
#guard alone pick "Game" = .thing (.autoload (n "Game") (some (.script ⟨3, 0⟩)))
#guard alone pick "Input" = .thing (.singleton (engine "Input"))
#guard alone pick "PI" = .thing (.language (n "PI"))
#guard alone pick "int" = .thing (.type (.type (.builtin .int)))
#guard alone pick "nowhere" = .err "undeclared"
-- Without `self` (§2.3 point 3).
#guard alone total "count" (self := false) = .err "no_self"
#guard alone total "hp" (self := false) = .err "no_self"
#guard alone total "made" (self := false) = decl 1 3
#guard alone total "LIMIT" (self := false) = decl 2 3
#guard alone total "READY" (self := false) = .thing (.host (.cls (engine "Node")) (n "READY") ready)
-- In a class in Main: only what is static of Main, and no right to what Main inherits.
#guard alone inner "own" = decl 2 8
#guard alone inner "total" = decl 2 2
#guard alone inner "count" = .err "no_self"
#guard alone inner "made" = .err "not_pub"
#guard alone inner "BLUE" = decl 2 6
-- One that extends Base itself has the right.
#guard alone deep "made" = decl 1 3
#guard alone deep "secret" = decl 1 2
-- In a method of a struct in Main.
#guard alone inS "x" = decl 2 11
#guard alone inS "of" = decl 2 13
#guard alone inS "count" = .err "no_self"
-- In the number of the case UPLEFT (§2.1.4 point 1).
#guard alone ⟨2, 20⟩ "UP" (self := false) = decl 2 18
#guard alone ⟨2, 20⟩ "UPLEFT" (self := false) = .err "later_case"
#guard alone ⟨2, 19⟩ "UPLEFT" (self := false) = .err "later_case"
#guard alone ⟨2, 20⟩ "LIMIT" (self := false) = decl 2 3
-- A function that is called goes before a member of its name.
#guard called "len" = some (.language (n "len"))
#guard called "sin" = some (.global (n "sin") (.utility sin))
#guard called "total" = none
-- Also before an autoload of its name. As a value it has no such right, but it is a name
-- of the language like any other (§2.3 point 3).
#guard called "cos" = some (.global (n "cos") (.utility sin))
#guard alone pick "cos" = .thing (.autoload (n "cos") (some (.script ⟨3, 0⟩)))
#guard alone pick "sin" = .thing (.global (n "sin") (.utility sin))
#guard alone pick "len" = .thing (.language (n "len"))

-- After a dot, from another file.
#guard dot h main "hp" = decl 1 1
#guard dot h main "secret" = .err "not_pub"
#guard dot h main "count" = .err "not_pub"
#guard dot h main "nowhere" = .err "no_member"
#guard dot pick main "count" = decl 2 1
#guard dot inner main "count" = decl 2 1
#guard dot inner main "secret" = .err "not_pub"
#guard dot h (.cls (.script ⟨2, 24⟩) []) "top" = decl 2 22 [int]
#guard dot h (.cls (.script ⟨2, 21⟩) [.builtin .string]) "top" = decl 2 22 [.builtin .string]
#guard dot pick (.iface ⟨2, 27⟩ []) "area" = decl 2 26
#guard dot h (.iface ⟨2, 27⟩ []) "area" = .err "not_pub"
#guard dot h (.record [n "x", n "f"] [int, .builtin .float]) "f" = .thing (.part 1 (.builtin .float))
#guard dot h (.record [n "x", n "f"] [int, .builtin .float]) "g" = .err "no_member"

-- A method that overrides a public one is public (§2.4 point 4), however far above.
#guard dot h (.cls (.script ⟨2, 36⟩) []) "act" = decl 2 37
#guard dot h (.cls (.script ⟨2, 39⟩) []) "act" = decl 2 40
#guard dot h (.cls (.script ⟨2, 39⟩) []) "calm" = .err "not_pub"

-- Of a type.
#guard of h (.decl ⟨2, 0⟩ []) "RED" = .err "not_pub"
#guard of pick (.decl ⟨2, 0⟩ []) "RED" = decl 2 5
#guard of pick (.decl ⟨2, 0⟩ []) "count" = .err "no_self"
#guard of pick (.decl ⟨2, 17⟩ []) "UP" = decl 2 18
#guard of h (.type (.cls (engine "Node") [])) "READY" = .thing (.host (.cls (engine "Node")) (n "READY") ready)
#guard of h (.type (.cls (engine "Node") [])) "name" = .err "no_self"
#guard of h (.type (.cls (engine "Node") [])) "new" = .thing (.new ⟨engine "Node", [], none⟩)
#guard of h (.type (.cls (engine "Input") [])) "new" = .err "no_member"
-- In the number of a case, its own enum by name (§2.1.4 point 1).
#guard of ⟨2, 20⟩ (.decl ⟨2, 17⟩ []) "UP" = decl 2 18
#guard of ⟨2, 20⟩ (.decl ⟨2, 17⟩ []) "UPLEFT" = .err "later_case"
#guard of ⟨2, 19⟩ (.decl ⟨2, 17⟩ []) "UPLEFT" = .err "later_case"
-- `new` is as public as the nearest `_init` (§2.4 point 1).
#guard of h (.decl ⟨2, 0⟩ []) "new" = .err "not_pub"
#guard of pick (.decl ⟨2, 0⟩ []) "new" = .thing (.new ⟨.script ⟨2, 0⟩, [], some (⟨1, 6⟩, [])⟩)
#guard of h (.decl ⟨2, 24⟩ []) "new" = .thing (.new ⟨.script ⟨2, 24⟩, [], some (⟨2, 23⟩, [int])⟩)
#guard of h (.decl ⟨2, 21⟩ []) "new" =
  .thing (.new ⟨.script ⟨2, 21⟩, [.param ⟨⟨2, 21⟩, 0⟩], some (⟨2, 23⟩, [.param ⟨⟨2, 21⟩, 0⟩])⟩)
#guard of h (.decl ⟨3, 0⟩ []) "new" = .thing (.new ⟨.script ⟨3, 0⟩, [], none⟩)

/-! In a class whose base has an error, which is reported at its `extends`. What is
found before the base is asked is found all the same. Every other name can be one of the
base, also one that stands further out, so nothing is said of it: a report could turn
out wrong once the base is mended, and so could an answer (§2.3 point 4). -/

def act : DeclId := ⟨2, 31⟩
def play : DeclId := ⟨2, 33⟩
def noBase : Is := .rests (.base ⟨2, 28⟩)
def broken : View := .cls (.script ⟨2, 28⟩) [int]

-- Its own members, with `self` and without. (A type parameter comes after the members,
-- §2.3 point 6, so the base may have a member of that name.)
#guard alone act "mine" = decl 2 29 [.param ⟨⟨2, 28⟩, 0⟩]
#guard alone act "calm" = decl 2 30 [.param ⟨⟨2, 28⟩, 0⟩]
#guard alone act "mine" (self := false) = .err "no_self"
#guard alone act "Q" = noBase
-- Found nowhere, in Main around it, or outside every class.
#guard alone act "nowhere" = noBase
#guard alone act "LIMIT" = noBase
#guard alone act "count" = noBase
#guard alone act "Node" = noBase
#guard alone act "PI" = noBase
-- A function that is called by name goes before every member, so the base is not asked.
#guard called "len" = some (.language (n "len"))
-- In a class in it: its own names, then those of Broken, then the base of Broken.
#guard alone play "play" = decl 2 33 [.param ⟨⟨2, 28⟩, 0⟩]
#guard alone play "calm" = decl 2 30 [.param ⟨⟨2, 28⟩, 0⟩]
#guard alone play "nowhere" = noBase
-- After a dot, of the type, and of `super`.
#guard dot h broken "mine" = decl 2 29 [int]
#guard dot h broken "nowhere" = noBase
#guard of h (.decl ⟨2, 28⟩ []) "nowhere" = noBase
#guard of h (.decl ⟨2, 28⟩ []) "new" = noBase
#guard run (above (site act) 0 (n "mine")) = noBase
-- The rest of the project does not notice.
#guard alone pick "nowhere" = .err "undeclared"
#guard alone pick "Broken" = .thing (.type (.decl ⟨2, 28⟩ []))

-- `super`.
#guard run (above (site pick) 0 (n "hp")) = decl 1 1
#guard run (above (site pick) 0 (n "count")) = .err "no_member"
#guard run (above (site total false) 0 (n "hp")) = .err "no_self"

end Problems.Table.Names
