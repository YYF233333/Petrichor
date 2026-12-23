import Problems.Table.Engine

/-
Examples for functions as values (docs/spec 03 §3.3 and §3.4.1), in the project of
Problems/Table/Engine.lean with these classes more:

    class_name Hero extends Node2D                       interface Hittable
    signal pressed                                           func hit(by: Node) -> int
    signal hurt(by: Enemy)
    signal moved(x: int, y: int)                         class_name User extends Node2D
    pub func plain() -> void                             var hero: Hero
    pub func on_hurt(by: Node) -> int                    var target: Hittable
    pub func on_boss(by: Boss) -> void                   var act: func(int) -> int
    pub func far(x: int, y: int = 0) -> void             var run: async func() -> void
    pub func many(x: int, ...more: String) -> int        func f()
    pub func strange() -> Result[int, int]               var loot: Loot
    pub static func twice(x: int) -> int                 var odd: Result[int, int]
    pub func take(x: Result[int, int]) -> void           var cb: Callable
    pub async func wait() -> void                        var sig: Signal
                                                         @reflect signal quiet
    class_name Loot extends Resource
    signal pressed
    pub func plain() -> void

`go e` works `e` out in `User.f`, and `inHero e` in a method of Hero.
-/

namespace Problems.Table.Function
open Check Out Types Syntax
open Front (Decl DeclView Fact HostFunc HostMember HostParam)
open Problems.Table.Walk (Is l int flt str bool intT strT)
open Problems.Table.Engine

def class_ (name : String) : Decl := { kind := .cls, parent := none, name := some (w name) }
def in_ (file : UInt32) (kind : Front.DeclKind) (name : String) (params : List Front.ParamDecl := []) : Decl :=
  { kind, parent := some ⟨file, 0⟩, name := some (w name), typed := true, body := kind == .func, pub := true, params }
def param (name : String) (default rest : Bool := false) : Front.ParamDecl :=
  { name := some (w name), typed := true, default, elided := false, rest }

def decls : List (DeclId × Decl) :=
  [(⟨5, 0⟩, class_ "Hero"),
   (⟨5, 1⟩, in_ 5 .signal "pressed"), (⟨5, 2⟩, in_ 5 .signal "hurt" [param "by"]), (⟨5, 3⟩, in_ 5 .signal "moved" [param "x", param "y"]),
   (⟨5, 4⟩, in_ 5 .func "plain"), (⟨5, 5⟩, in_ 5 .func "on_hurt" [param "by"]), (⟨5, 6⟩, in_ 5 .func "on_boss" [param "by"]),
   (⟨5, 7⟩, in_ 5 .func "far" [param "x", param "y" true]), (⟨5, 8⟩, in_ 5 .func "many" [param "x", param "y" false true]),
   (⟨5, 9⟩, in_ 5 .func "strange"), (⟨5, 10⟩, { in_ 5 .func "twice" [param "x"] with static := true }),
   (⟨5, 11⟩, { in_ 5 .func "wait" with async := true }), (⟨5, 12⟩, in_ 5 .func "take" [param "x"]),
   (⟨6, 0⟩, { class_ "Hittable" with kind := .iface }), (⟨6, 1⟩, { in_ 6 .func "hit" [param "by"] with body := false }),
   (⟨7, 0⟩, class_ "User"), (⟨7, 1⟩, in_ 7 .var "hero"), (⟨7, 2⟩, in_ 7 .var "target"), (⟨7, 3⟩, in_ 7 .var "act"), (⟨7, 4⟩, in_ 7 .func "f"),
   (⟨7, 5⟩, in_ 7 .var "run"), (⟨7, 6⟩, in_ 7 .var "loot"), (⟨7, 7⟩, in_ 7 .var "odd"), (⟨7, 8⟩, in_ 7 .var "cb"), (⟨7, 9⟩, in_ 7 .var "sig"),
   (⟨7, 10⟩, { in_ 7 .signal "quiet" with annotations := [w "reflect"] }),
   (⟨8, 0⟩, class_ "Loot"), (⟨8, 1⟩, in_ 8 .signal "pressed"), (⟨8, 2⟩, in_ 8 .func "plain")]

def callable (name : String) : Option HostMember :=
  match name with
  | "call_deferred" => some (.method { params := [], rest := some .variant, result := .void })
  | "is_valid" => some (fn [] (.builtin .bool))
  | "is_same" => some (fn [p (.builtin .bareCallable)] (.builtin .bool))
  | "get_name" => some (fn [] (.builtin .stringName))
  | "get_connections" => some (fn [] (.builtin .bareArray))
  | _ => none

def fact : (f : Fact) → f.Ans
  | .decl x => (decls.lookup x).or (Engine.fact (.decl x))
  | .members x => if x.file < 5 then Engine.fact (.members x) else (decls.filter (·.2.parent == some x)).map (·.1)
  | .named x m => if x.file < 5 then Engine.fact (.named x m) else (decls.filter fun e => e.2.name == some m && e.2.parent == some x).map (·.1)
  | .global n => if n = w "Hero" then [.decl ⟨5, 0⟩] else if n = w "Hittable" then [.decl ⟨6, 0⟩] else Engine.fact (.global n)
  | .hostMember (.builtin .bareCallable) n | .hostMember (.builtin .bareSignal) n => (callable (words.getD n.toNat "")).map (none, ·)
  | .operators _ op b => if op = SyntaxKinds.BinaryOp.equal.code && b matches .bareCallable | .bareSignal then [(some (.builtin b), .builtin .bool)] else []
  | .hostMember (.cls c) n =>
    if n = w "tween_callback" then some (some (engine "Node"), fn [p (.builtin .bareCallable)] .void) else Engine.fact (.hostMember (.cls c) n)
  | f => Engine.fact f

def func (ps : List View) (r : View) (async : Bool := false) (opt : List View := []) (rest : Option View := none) : View := .mkFunc async ps opt rest r

def item : (i : Front.Item) → i.Ans
  | .type ⟨5, 2⟩ _ => some enemy
  | .type ⟨5, 3⟩ _ => some intT
  | .type ⟨5, 5⟩ .result => some intT
  | .type ⟨5, 5⟩ _ => some node
  | .type ⟨5, 6⟩ (.param _) => some boss
  | .type ⟨5, 7⟩ (.param _) => some intT
  | .type ⟨5, 8⟩ (.param i) => some (if i = 0 then intT else .array strT)
  | .type ⟨5, 8⟩ .result => some intT
  | .type ⟨5, 9⟩ .result | .type ⟨5, 12⟩ (.param _) | .type ⟨7, 7⟩ _ => some (.result intT intT)
  | .type ⟨5, 10⟩ _ => some intT
  | .type ⟨5, _⟩ .result => some .void
  | .type ⟨6, 1⟩ .result => some intT
  | .type ⟨6, 1⟩ _ => some node
  | .type ⟨7, 1⟩ _ => some (script 5)
  | .type ⟨7, 2⟩ _ => some (.iface ⟨6, 0⟩ [])
  | .type ⟨7, 3⟩ _ => some (func [intT] intT)
  | .type ⟨7, 5⟩ _ => some (func [] .void true)
  | .type ⟨7, 6⟩ _ => some (script 8)
  | .type ⟨7, 8⟩ _ => some (.builtin .bareCallable)
  | .type ⟨7, 9⟩ _ => some (.builtin .bareSignal)
  | .type ⟨7, 4⟩ .result | .type ⟨8, _⟩ .result => some .void
  | .base ⟨8, 0⟩ => some ⟨engine "Resource", []⟩
  | .cls ⟨8, 0⟩ => ⟨{ base := ⟨engine "Resource", []⟩, implements := [], depth := 3 }, false⟩
  | i => Engine.item i

def view : DeclView := ⟨fact, item⟩
def go (e : Expr) (goal : Option View := none) : Is := Engine.go e goal ⟨7, 4⟩ (script 7) view
def inHero (e : Expr) (goal : Option View := none) : Is := Engine.go e goal ⟨5, 4⟩ (script 5) view

/-- `on.m`, `m` alone and `C.m`. -/
def ofHero (m : String) (more : List Link := []) : Expr := .postfix (l 0) (nm 1 "hero") (dot 2 m :: more)
def own (m : String) (more : List Link := []) : Expr := match more with | [] => nm 0 m | ls => .postfix (l 0) (nm 1 m) ls
def static (C m : String) : Expr := .postfix (l 0) (nm 1 C) [dot 2 m]
/-- `hero.signal.does(e)`, whose first argument has the node 20. -/
def with_ (signal does : String) (args : List Expr) : Expr := ofHero signal [dot 3 does, call 4 args]
def heros (n : Nat) (m : String) : Expr := .postfix (l n) (nm (n + 1) "hero") [dot (n + 2) m]

/-- A call without a value is right as a statement. -/
def fine (e : Expr) (goal : Option View := none) : Bool := go e goal = .err [("no_value", 0)]

/-! ## Taking one (§3.3 point 3) -/

#guard go (ofHero "plain") = .a (func [] .void)
#guard go (ofHero "far") = .a (func [intT] .void (opt := [intT]))
#guard go (ofHero "many") = .a (func [intT] intT (rest := some strT))
#guard inHero (own "plain") = .a (func [] .void)
#guard inHero (own "twice") = .a (func [intT] intT)
#guard go (.postfix (l 0) (nm 1 "target") [dot 2 "hit"]) = .a (func [node] intT)
-- Of a class whose objects are counted.
#guard go (.postfix (l 0) (nm 1 "loot") [dot 2 "plain"]) = .a (func [] .void)
#guard go (.postfix (l 0) (nm 1 "loot") [dot 2 "pressed"]) = .a (.signal (some []) [])
-- Of the engine.
#guard go (ofHero "tween_callback") = .a (func [.builtin .bareCallable] .void)
#guard inHero (own "tween_callback") = .a (func [.builtin .bareCallable] .void)
-- In front of arguments it is called, and nothing is taken.
#guard fine (ofHero "far" [call 4 [int 20]])
#guard fine (ofHero "far" [dot 3 "call", call 4 [int 20]])
#guard go (ofHero "far" [dot 3 "call", call 4 []]) = .err [("arg_count", 4)]
-- To the engine, if it can hold what goes through (§6.3.3).
#guard go (ofHero "plain") (some (.builtin .bareCallable)) = .a (.builtin .bareCallable)
#guard fine (ofHero "tween_callback" [call 4 [heros 20 "plain"]])
#guard go (ofHero "strange") (some (.builtin .bareCallable)) = .err [("mismatch", 0)]
-- Its class is not initialized yet, and who calls the value does not know it (§5.2.1 point 3).
#guard go (static "Hero" "twice") = .unwritten ["classes"]
#guard go (ofHero "wait") = .unwritten ["tasks"]

/-! ## `connect` and its kin (§3.4.1) -/

#guard fine (with_ "pressed" "connect" [heros 20 "plain"])
#guard fine (with_ "pressed" "connect" [heros 20 "plain", int 30])
-- One that gives something back, though no engine could hold it, and one that takes more than comes.
#guard fine (with_ "pressed" "connect" [heros 20 "strange"])
#guard fine (with_ "hurt" "connect" [heros 20 "on_hurt"])
#guard fine (with_ "moved" "connect" [heros 20 "far"])
#guard fine (with_ "moved" "disconnect" [heros 20 "far"])
#guard go (with_ "moved" "is_connected" [heros 20 "far"]) = .a (.builtin .bool)
#guard fine (.postfix (l 0) (nm 1 "loot") [dot 2 "pressed", dot 3 "connect", call 4 [heros 20 "plain"]])
-- `pressed.connect(plain)` in Loot, where `self` is only lent.
#guard Engine.go (.postfix (l 0) (nm 1 "pressed") [dot 3 "connect", call 4 [nm 20 "plain"]]) none ⟨8, 2⟩ (script 8) view = .err [("no_value", 0)]
#guard go (with_ "hurt" "connect" [heros 20 "on_boss"]) = .err [("mismatch", 20)]
#guard go (with_ "hurt" "connect" [heros 20 "plain"]) = .err [("mismatch", 20)]
#guard go (with_ "pressed" "connect" [nm 20 "act"]) = .err [("mismatch", 20)]
#guard go (with_ "moved" "is_connected" [int 20]) = .err [("mismatch", 20)]
-- An async one that is not known to be a method of an object.
#guard go (with_ "pressed" "connect" [nm 20 "run"]) = .err [("mismatch", 20)]

/-! ## Handed to a method of an array -/

def mapped (f : Expr) : Expr := .postfix (l 0) (.array (l 5) [int 6]) [dot 2 "map", call 4 [f]]
#guard go (mapped (nm 20 "act")) = .a (.array intT)
-- A `Callable` does not say what it gives, so it is no `func(int) -> U` for any U.
#guard go (mapped (nm 20 "cb")) = .err [("overload", 4)]

/-! ## The other members of `Callable` (§3.3 point 1) -/

#guard fine (ofHero "far" [dot 3 "call_deferred", call 4 [int 20]])
#guard fine (ofHero "many" [dot 3 "call_deferred", call 4 [int 20, str 21, str 22]])
#guard go (ofHero "far" [dot 3 "call_deferred", call 4 []]) = .err [("arg_count", 4)]
#guard go (ofHero "far" [dot 3 "call_deferred", call 4 [str 20]]) = .err [("no_value", 0), ("mismatch", 20)]
#guard go (ofHero "plain" [dot 3 "is_valid", call 4 []]) = .a (.builtin .bool)
#guard go (ofHero "plain" [dot 3 "is_same", call 4 [heros 20 "far"]]) = .a (.builtin .bool)
-- What it gives is dropped. Every other member hands the function over as it is.
#guard fine (ofHero "strange" [dot 3 "call_deferred", call 4 []])
#guard go (ofHero "strange" [dot 3 "is_valid", call 4 []]) = .err [("lacks", 3)]
#guard go (ofHero "take" [dot 3 "call_deferred", call 4 [nm 20 "odd"]]) = .err [("no_value", 0), ("lacks", 3)]
#guard go (.postfix (l 0) (nm 1 "run") [dot 2 "call_deferred", call 4 []]) = .err [("no_member", 2)]
#guard go (.postfix (l 0) (nm 1 "run") [dot 2 "call", call 4 []]) = .a (.task .void)

/-! ## The other members of `Signal` (§3.4.1) -/

#guard go (ofHero "hurt" [dot 3 "get_name", call 4 []]) = .a (.builtin .stringName)
#guard go (.postfix (l 0) (nm 1 "sig") [dot 3 "get_name", call 4 []]) = .a (.builtin .stringName)
#guard go (ofHero "hurt" [dot 3 "nowhere"]) = .err [("no_member", 3)]
-- The engine has only the connections of the signals that it knows.
#guard go (.postfix (l 0) (nm 1 "quiet") [dot 3 "get_connections", call 4 []]) = .a (.builtin .bareArray)
#guard go (ofHero "hurt" [dot 3 "get_connections", call 4 []]) = .err [("mismatch", 3)]

/-! ## `==` with what the engine has (§3.5.1) -/

def same (a b : Expr) (op : SyntaxKinds.BinaryOp := .equal) : Expr := .binary (l 0) a [(op, b)]

#guard go (same (heros 20 "plain") (nm 30 "cb")) = .a (.builtin .bool)
#guard go (same (nm 30 "cb") (heros 20 "plain") .notEqual) = .a (.builtin .bool)
#guard go (same (nm 30 "cb") (nm 31 "cb")) = .a (.builtin .bool)
#guard go (same (nm 30 "sig") (nm 31 "quiet")) = .a (.builtin .bool)
#guard go (same (nm 30 "sig") (heros 20 "pressed")) = .err [("no_operator", 999)]
#guard go (same (heros 20 "strange") (nm 30 "cb")) = .err [("no_operator", 999)]
#guard go (same (nm 30 "sig") (nm 31 "cb")) = .err [("no_operator", 999)]

end Problems.Table.Function
