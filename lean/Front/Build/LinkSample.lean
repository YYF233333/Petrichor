import Front.Verify.Dispatch
import Front.Build.Link
import Language.Words

/-
Files that use each other, linked, and what has to be refused.

The files are written as Core-E text. Their maker goes on from the tables that it is given, as the
generator does, so in the closed program their types and rows have other numbers than by themselves.
-/

namespace Front.Build.LinkSample
open Front.Check.Program
open CoreK

/-! ## A maker of Core-E text -/

/-- `now` without its last row, if `was` has one of that key. -/
def merged (was now : Program) : Program :=
  let one {α κ : Type} [BEq κ] (key : α → κ) (a b : Array α) : Array α := match b.back? with
    | some x => if b.size > a.size && a.any (key · == key x) then a else b
    | none => b
  { now with
    typeDecls := one TypeDecl.name was.typeDecls now.typeDecls, decls := one (·.name) was.decls now.decls
    storages := one (fun s => (s.name, s.targs)) was.storages now.storages
    requests := one (fun r => (r.name, r.targs)) was.requests now.requests, contracts := one (·.name) was.contracts now.contracts }

def goOn (sigma : Program) : P (Program × Array CoreE.EEntry) := do
  let mut sig := sigma
  let mut entries := #[]
  for _ in [:(← tokenBudget)] do
    if let some next ← parseSigmaRow sig then sig := merged sig next
    else if (← peek) == .eof then break
    else entries := entries.push (← CoreE.parseEntryE sig)
  return ({ sig with types := (← get).types }, entries)

def maker (name text : String) (owners : List (String × String)) : Link.Maker where
  path := s!"res://{name.toLower}.pet"
  root := s!"script.{name}"
  run sigma := do
    let toks ← Link.failed name (lex text)
    let tyMap := (sigma.types.toList.zipIdx).foldl (fun m (n, i) => m.insert n (UInt32.ofNat i)) {}
    let ((sigma, entries), _) ← Link.failed name ((goOn sigma).run { toks, types := sigma.types, tyMap })
    return { sigma, entries, owners, lines := [(.code "hurt" (some .func) (.node 5), 4)] }
  fits _ := .ok ()

/-! ## The files -/

def rows : String := "type Task[R] = class
type Object = class
type Node = class extends Object
type script.Fighter = class extends Node bound
decl script.Fighter concrete at \"f1\"
storage rt.binding_live.script.Fighter(script.Fighter): bool ro shared empty BindingTerminated
storage rt.depth(): int ro
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
request rt.fail.CallDepth(Site) fails CallDepth { failed(Fault) fault }
call direct pre depthOk(@rt.depth()) else CallDepth
contract script.Fighter.self.hurt(Ctx, script.Fighter, int) -> () ctx sync slot delta 1 pre @rt.binding_live.script.Fighter(#1) else BindingTerminated { ok fault }
contract script.Fighter.func.hurt(Ctx, script.Fighter, int) -> () ctx sync delta 1 { ok fault }
"

/-- `heal` has the signature of `hurt`. The first row has the types in another order than the other file. -/
def fighterText (left : String) : String := "contract script.Fighter.func.heal(Ctx, script.Fighter, int) -> () ctx sync delta 1 { ok fault }
contract script.Fighter.func._ready(Ctx, script.Fighter) -> () ctx sync delta 1 { ok fault }
" ++ rows ++ "storage member.script.Fighter.hp(script.Fighter): int shared pre @rt.binding_live.script.Fighter(#0) else BindingTerminated empty SlotEmpty
request rt.fail.SlotEmpty(Site) fails SlotEmpty { failed(Fault) fault }
contract script.Fighter.class.attach(Ctx, script.Fighter) -> () ctx sync final { ok fault }
impl script.Fighter: script.Fighter.self.hurt = script.Fighter.func.hurt
impl script.Fighter: class.attach = script.Fighter.class.attach

script.Fighter.func.hurt(ctx: Ctx, self: script.Fighter, n: int) -> () {
    scope s { seq(op[swapIn member.script.Fighter.hp](self, " ++ left ++ ") @hurt#func_5, values()) }
}

script.Fighter.func.heal(ctx: Ctx, self: script.Fighter, n: int) -> () { values() }

script.Fighter.func._ready(ctx: Ctx, self: script.Fighter) -> () {
    op[dispatch script.Fighter.self.hurt](ctx, self, 4) @_ready#func_3
}

script.Fighter.class.attach(ctx: Ctx, self: script.Fighter) -> () {
    scope s { seq(op[swapIn member.script.Fighter.hp](self, 10) @hp#decl_0, values()) }
}
"

/-- `super.hurt(n / 2)`, where `calls` and `half` are as the source has them. -/
def armoredText (calls half : String) : String := rows ++ "type script.Armored = class extends script.Fighter bound
decl script.Armored concrete at \"a1\"
request rt.fail.IntDivByZero(Site) fails IntDivByZero { failed(Fault) fault }
contract script.Armored.func.hurt(Ctx, script.Armored, int) -> () ctx sync delta 1 { ok fault }
contract script.Armored.class.attach(Ctx, script.Armored) -> () ctx sync final { ok fault }
impl script.Armored: script.Fighter.self.hurt = script.Armored.func.hurt
impl script.Armored: class.attach = script.Armored.class.attach
property script.Armored: \"Armor\" [64, 0] \"\"
property script.Armored: \"plate\" [4102, 0] \"\"

script.Armored.func.hurt(ctx: Ctx, self: script.Armored, n: int) -> () {
    op[direct " ++ calls ++ "](ctx, op[view script.Fighter](self) @hurt#func_5, " ++ half ++ ") @hurt#func_5
}

script.Armored.class.attach(ctx: Ctx, self: script.Armored) -> () { values() }
"

def outside : List (String × String) := [("Object", "engine"), ("Node", "engine"), ("rt.depth", "library")]
def fighterNames : List (String × String) := ["script.Fighter", "member.script.Fighter.hp", "rt.binding_live.script.Fighter",
  "script.Fighter.func.hurt", "script.Fighter.self.hurt", "script.Fighter.class.attach", "script.Fighter.func.heal",
  "script.Fighter.func._ready", "script.Fighter.func.gone"].map (·, "res://fighter.pet")
def armoredNames : List (String × String) := ["script.Armored", "script.Armored.func.hurt", "script.Armored.class.attach"].map (·, "res://armored.pet")

def outsideWithTask : List (String × String) := ("Task", "library") :: outside

def fighterBy (left : String) : Link.Maker := maker "Fighter" (fighterText left) (outsideWithTask ++ fighterNames)
def fighter : Link.Maker := fighterBy "op[subInt](op[load member.script.Fighter.hp](self) @hurt#func_5, n) @hurt#func_5"
def armoredBy (calls := "script.Fighter.func.hurt") (half := "op[divInt](n, 2) @hurt#func_6_0") (before := "")
    (owners := outsideWithTask ++ fighterNames ++ armoredNames) : Link.Maker :=
  maker "Armored" (before ++ armoredText calls half) owners
def armored : Link.Maker := armoredBy
/-- An abstract class without a method: a file without an entry. -/
def lonely : Link.Maker := maker "Lonely" "type Object = class
type Node = class extends Object
type script.Lonely = class extends Node bound
decl script.Lonely abstract at \"l1\"
" (outside ++ [("script.Lonely", "res://lonely.pet")])

/-! ## Linked -/

abbrev Linked := Except Link.Why Emitted

def link (makers : List Link.Maker) : List Linked := Link.link true makers

def bytes : Linked → List UInt8
  | .ok e => e.artifact.toList ++ e.lines.toList
  | .error _ => []

def decoded? (x : Linked) : Option (Program × KArtifact.Admission) := do (KArtifact.decode (← x.toOption).artifact).toOption

/-- A `d` stands for a program of its own, a `p` for a part, an `r` for a file that rests on `fighter.pet`, and an `s` for one
that the generator or a check has stopped. -/
def outcome (makers : List Link.Maker) : String := String.join <| (link makers).map fun
  | .error (.stop _) => "s"
  | .error (.rests p) => if p == "res://fighter.pet" then "r" else "?"
  | x@(.ok _) => match decoded? x with
    | some (_, .whole) => "d"
    | some (_, .part) => "p"
    | _ => "?"

#guard outcome [fighter, armored, lonely] == "dpd"
-- What a file gets does not depend on the order, nor on files that it does not use.
#guard (link [fighter, armored, lonely]).map bytes == ((link [lonely, armored, fighter]).map bytes).reverse
#guard (link [fighter]).map bytes == ((link [fighter, armored]).take 1).map bytes
-- Another body in a file changes that file alone.
#guard ((link [fighterBy "3", armored]).drop 1).map bytes == ((link [fighter, armored]).drop 1).map bytes
#guard ((link [fighterBy "3", armored]).take 1).map bytes != ((link [fighter, armored]).take 1).map bytes
-- A file without a program takes along those that need it alone.
#guard outcome [{ fighter with run := fun _ => throw { at_ := none, text := "" } }, armored, lonely] == "srd"
#guard outcome [armored, lonely] == "rd"
#guard outcome [fighter, armoredBy (half := "true"), lonely] == "dsd"
#guard outcome [fighter, armoredBy (owners := outsideWithTask ++ armoredNames), lonely] == "dsd"
#guard outcome [fighter, armoredBy (calls := "script.Fighter.func.gone")
  (before := "contract script.Fighter.func.gone(Ctx, script.Fighter, int) -> () ctx sync delta 1 { ok fault }\n"), lonely] == "dsd"
#guard outcome [fighter, { armored with fits := fun _ => .error "" }, lonely] == "dsd"

/-! ## Parts that are none -/

def programOf (i : Nat) : Program := (((link [fighter, armored])[i]?).bind decoded?).elim emptyProgram (·.1)
def whole : Program :=
  let made : Except Stop Program := do
    let a ← armored.run emptyProgram
    let f ← fighter.run a.sigma
    Link.failed "" (CoreE.lowerChecked (Link.closed f.sigma (a.entries ++ f.entries)))
  made.toOption.getD emptyProgram

/-- What is wrong with the two parts, the second of them changed. -/
def wrong (change : Program → Program) : String :=
  match whole.checkParts #[programOf 0, (change (programOf 1)).link] with
  | .ok () => ""
  | .error e => e

def names (words : String) (text : String) : Bool := (text.splitOn words).length == 2

def renamed (p : Program) (old new : String) : Program :=
  let name (n : String) := if n == old then new else n
  { p with
    contracts := p.contracts.map fun c => { c with name := name c.name }
    units := p.units.map fun u => { u with names := u.names.map name }
    entries := p.entries.map fun e => { e with blocks := e.blocks.map fun b => { b with edge := match b.edge with
      | .call (.op o) xs l arms => .call (.op { o with name := name o.name }) xs l arms
      | x => x } } }

#guard wrong id == ""
#guard (whole.checkParts #[programOf 1, programOf 0]).isOk
-- By itself a part is no program that may run.
#guard !(check (programOf 1)).isOk
#guard !(whole.checkParts #[programOf 1]).isOk && !(whole.checkParts #[programOf 0, programOf 1, programOf 1]).isOk
-- Another method of the same signature.
#guard names "entry script.Armored.func.hurt" (wrong (renamed · "script.Fighter.func.hurt" "script.Fighter.func.heal"))
/-- `p` without the rows of `name`, or only without saying whose they are. -/
def lacking (name : String) (rows : Bool) (p : Program) : Program :=
  let p := { p with units := p.units.map fun u => { u with names := u.names.filter (· != name) } }
  if rows then { p with contracts := p.contracts.filter (·.name != name), storages := p.storages.filter (·.name != name) } else p

#guard names "entry script.Armored.func.hurt" (wrong (lacking "script.Fighter.func.hurt" false))
#guard names "both have script.Fighter.self.hurt" (wrong (lacking "script.Fighter.self.hurt" false))
-- What is not there cannot differ. So each name that is used has its row.
#guard names "names script.Fighter.func.hurt and has no contract" (wrong (lacking "script.Fighter.func.hurt" true))
#guard names "names script.Fighter.self.hurt and has no contract" (wrong (lacking "script.Fighter.self.hurt" true))
#guard names "reads rt.binding_live.script.Fighter and has no row" (wrong (lacking "rt.binding_live.script.Fighter" true))
#guard names "reads rt.depth and has no row" (wrong (lacking "rt.depth" true))
#guard names "names the type Node and has no row" (wrong fun p => { p with typeDecls := p.typeDecls.filter (·.name != "Node") })
#guard names "type script.Fighter without its declaration" (wrong fun p => { p with decls := p.decls.filter (·.name != "script.Fighter") })
#guard names "entry script.Armored.func.hurt" (wrong fun p => { p with requests := p.requests.filter (·.name != "rt.fail.CallDepth") })
#guard names "is not of res://other.pet" (wrong fun p =>
  { p with units := p.units.map fun u => { u with name := if u.name == "res://fighter.pet" then "res://other.pet" else u.name } })
#guard names "declaration of script.Fighter" (wrong fun p => { p with decls := p.decls.map fun d => { d with print := "f2" } })
#guard names "contract script.Fighter.self.hurt" (wrong fun p => { p with contracts := p.contracts.map fun c => { c with delta := some false } })
#guard names "what its classes implement" (wrong fun p => { p with impls := p.impls.pop })
#guard names "what its classes implement" (wrong fun p => { p with impls := p.impls.reverse })
#guard names "have other properties" (wrong fun p => { p with properties := #[] })
#guard names "have other properties" (wrong fun p => { p with properties := p.properties.map fun _ => p.properties[0]! })
#guard names "entry script.Armored.func.hurt" (wrong fun p => { p with entries := p.entries.map fun e => { e with vars := e.vars.reverse } })
-- A row whose number is another than its name has.
#guard !(whole.checkParts #[programOf 0, { programOf 1 with entries := (programOf 1).entries.map fun e =>
  { e with blocks := e.blocks.map fun b => { b with edge := match b.edge with
    | .ask o xs l arms => .ask { o with ref := o.ref + 1 } xs l arms
    | x => x } } }]).isOk

/-! ## Rows that say another thing than the declarations

`Base` has `m` and `n` of one signature. `Sub` extends it and lists the interface `I`, which asks for `m`. `Grand` extends
`Sub` and has an `m` of its own. `CoreK.check` takes each of these programs. -/

def fn (file path : UInt32) (name : String) (body : Bool := true) : Func :=
  { req := [], opt := [], rest := none, ret := .void, async := false, decl := ⟨file, path⟩, name, kind := .method, body }

def cls (file : UInt32) (name : String) (base : Option UInt32) (funcs : List Func) (implements : List UInt32 := [])
    (isIface := false) : Class :=
  { decl := ⟨file, 0⟩, name := { file := .cls name }, path := "", outer := none, isAbstract := false
    parent := if isIface then none else some (base.elim (.engine Word.Object) fun n => .script ⟨n, 0⟩)
    display := name, counts := !isIface, initializer := none, startup := none, implements := implements.map (fun n => (⟨n, 0⟩, [])), members := [], funcs, fills := []
    statics := [], properties := [], surface := "" }

def family : List Class :=
  [cls 1 "Base" none [fn 1 1 "m", fn 1 2 "n"], cls 2 "I" none [fn 2 1 "m" false] (isIface := true), cls 3 "Sub" (some 1) [] [2],
    cls 4 "Grand" (some 3) [fn 4 1 "m"]]

def familyText (inside : String) : String :=
  let live (c : String) := s!"pre @rt.binding_live.script.{c}(#1) else BindingTerminated"
  let slot (c m : String) := s!"contract script.{c}.self.{m}(Ctx, script.{c}) -> () ctx sync slot delta 1 {live c} \{ ok fault }\n"
  let entry (c what marks inside : String) : String × String :=
    (s!"contract script.{c}.{what}(Ctx, script.{c}) -> () ctx sync {marks} \{ ok fault }\n",
      s!"\nscript.{c}.{what}(ctx: Ctx, self: script.{c}) -> () \{ {inside} }\n")
  let entries := [entry "Base" "func.m" "delta 1" "values()", entry "Base" "func.n" "delta 1" "values()", entry "Grand" "func.m" "delta 1" "values()",
    entry "Sub" "as.I.self.m" "delta 0" s!"op[direct {inside}](ctx, op[view script.Base](self) @ℓ) @ℓ"] ++
    ["Base", "Sub", "Grand"].map (entry · "class.attach" "final" "values()")
  "type Task[R] = class
type Object = class
type Node = class extends Object
type script.Base = class extends Node bound
type script.I = interface
type script.Sub = class extends script.Base bound implements [script.I]
type script.Grand = class extends script.Sub bound
decl script.Base concrete at \"\"
decl script.I interface at \"\"
decl script.Sub concrete at \"\"
decl script.Grand concrete at \"\"
storage rt.binding_live.script.Base(script.Base): bool ro shared empty BindingTerminated
storage rt.binding_live.script.Grand(script.Grand): bool ro shared empty BindingTerminated
storage rt.binding_live.script.I(script.I): bool ro shared empty BindingTerminated
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
" ++ slot "Base" "m" ++ slot "Base" "n" ++ slot "Grand" "m" ++
    s!"contract script.I.self.m(Ctx, Unowned[script.I]) -> () ctx sync slot delta 1 {live "I"} \{ ok fault }\n" ++
    String.join (entries.map (·.1)) ++ String.join (["Base", "Sub", "Grand"].map fun c => s!"impl script.{c}: class.attach = script.{c}.class.attach\n") ++
    String.join (entries.map (·.2))

/-- `(owner, key, entry)`, without the `script.` of each. -/
abbrev Rows := List (String × String × String)

def right : Rows := [("Base", "Base.self.m", "Base.func.m"), ("Base", "Base.self.n", "Base.func.n"), ("Sub", "I.self.m", "Base.func.m"),
  ("Grand", "Grand.self.m", "Grand.func.m"), ("Grand", "Base.self.m", "Grand.func.m"), ("Grand", "I.self.m", "Grand.func.m")]

/-- `right`, but that the entry for the key of the owner is this one, or none. -/
def but (owner key : String) (entry : Option String) : Rows := right.filterMap fun (o, k, e) =>
  if o == owner && k == key then entry.map (o, k, ·) else some (o, k, e)

/-- What the declarations of `all` say against the rows of `text`. The program may run, or else that is what is said. -/
def judged (all : List Class) (text : String) (rows : Rows) : String :=
  let said : Except String Unit := do
    let p ← CoreE.parse text
    let impls := rows.map fun (o, k, e) => { owner := s!"script.{o}", key := s!"script.{k}", entry := s!"script.{e}" }
    let k ← CoreE.lowerChecked { p with sigma := { p.sigma with impls := p.sigma.impls ++ impls.toArray } }
    (check k).mapError (s!"not admitted: {·.show}")
    let classes : Classes := { all := .ofList (all.map fun c => (c.decl, c)) }
    all.forM fun c => (Verify.Classes.answers classes c k).mapError ("declared: " ++ ·)
  match said with
  | .ok () => ""
  | .error e => e

def against (rows : Rows) (inside := "script.Base.func.m") : String := judged family (familyText inside) rows

/-- info: "" -/
#guard_msgs in #eval against right
-- By an entry between, which calls the method that is meant.
/-- info: "" -/
#guard_msgs in #eval against (but "Sub" "I.self.m" "Sub.as.I.self.m")
/-- info: "declared: script.Sub.as.I.self.m calls [script.Base.func.n], and script.Base.func.m answers for script.I.self.m of script.Sub" -/
#guard_msgs in #eval against (but "Sub" "I.self.m" "Sub.as.I.self.m") (inside := "script.Base.func.n")
/-- info: "declared: script.Base.self.m of script.Base is script.Base.func.n, and script.Base.func.m answers for it" -/
#guard_msgs in #eval against (but "Base" "Base.self.m" "Base.func.n")
-- Called as an `I`, an object of `Grand` would run the `m` of `Base`.
/-- info: "declared: script.I.self.m of script.Grand is script.Base.func.m, and script.Grand.func.m answers for it" -/
#guard_msgs in #eval against (but "Grand" "I.self.m" none)
/-- info: "declared: script.Base.self.m of script.Grand is script.Base.func.m, and script.Grand.func.m answers for it" -/
#guard_msgs in #eval against (but "Grand" "Base.self.m" none)

/-! ## Static functions, chosen by an object

`Sub` extends `Base`, and each has a static `s`. -/

def makers : List Class :=
  let s (file : UInt32) : Func := { fn file 1 "s" with kind := .static }
  [cls 1 "Base" none [s 1], cls 2 "Sub" (some 1) [s 2]]

/-- `inside` is the code of the entry that `Sub` has in the slot of `Base`. -/
def makersText (inside : String) : String :=
  let sets (c : String) := s!"op[ask rt.ensure_class[script.{c}]](ctx, op[type script.{c}]() @ℓ) @ℓ"
  let calls (c : String) := s!"op[direct script.{c}.func.s](ctx) @ℓ"
  let slot (c : String) := s!"contract script.{c}.self.s(Ctx, script.{c}) -> () ctx sync slot delta 0 pre @rt.binding_live.script.{c}(#1) else BindingTerminated \{ ok fault }
storage rt.binding_live.script.{c}(script.{c}): bool ro shared empty BindingTerminated
request rt.ensure_class[script.{c}](Ctx, Type[script.{c}]) yields \{ ready() failed(Fault) fault }
contract script.{c}.func.s(Ctx) -> () ctx sync delta 1 \{ ok fault }
contract script.{c}.class.attach(Ctx, script.{c}) -> () ctx sync final \{ ok fault }
impl script.{c}: class.attach = script.{c}.class.attach\n"
  let between (c asked : String) := s!"contract script.{c}.as.{asked}.self.s(Ctx, script.{c}) -> () ctx sync delta 0 \{ ok fault }\n"
  let code (c asked inside : String) := s!"\nscript.{c}.as.{asked}.self.s(ctx: Ctx, self: script.{c}) -> () \{ {inside} }\n"
  let own (c : String) := s!"\nscript.{c}.func.s(ctx: Ctx) -> () \{ values() }
\nscript.{c}.class.attach(ctx: Ctx, self: script.{c}) -> () \{ values() }\n"
  let right (c : String) := s!"seq({sets c}, {calls c})"
  "type Task[R] = class
type Object = class
type Node = class extends Object
type script.Base = class extends Node bound
type script.Sub = class extends script.Base bound
decl script.Base concrete at \"\"
decl script.Sub concrete at \"\"
request rt.fail.BindingTerminated(Site) fails BindingTerminated { failed(Fault) fault }
" ++ slot "Base" ++ slot "Sub" ++ between "Base" "Base" ++ between "Sub" "Sub" ++ between "Sub" "Base" ++ own "Base" ++ own "Sub" ++
    code "Base" "Base" (right "Base") ++ code "Sub" "Sub" (right "Sub") ++
    code "Sub" "Base" (((inside.replace "SETS_BASE" (sets "Base")).replace "SETS" (sets "Sub")).replace "CALLS" (calls "Sub"))

def chosen (inside : String) (above := "Sub.as.Base.self.s") : String := judged makers (makersText inside)
  [("Base", "Base.self.s", "Base.as.Base.self.s"), ("Sub", "Sub.self.s", "Sub.as.Sub.self.s"), ("Sub", "Base.self.s", above)]

/-- info: "" -/
#guard_msgs in #eval chosen "seq(SETS, CALLS)"
/-- info: "declared: script.Sub.as.Base.self.s calls script.Sub.func.s before script.Sub is set up" -/
#guard_msgs in #eval chosen "CALLS"
/-- info: "declared: script.Sub.as.Base.self.s calls script.Sub.func.s before script.Sub is set up" -/
#guard_msgs in #eval chosen "seq(SETS_BASE, CALLS)"
/-- info: "declared: script.Sub.as.Base.self.s calls script.Sub.func.s before script.Sub is set up" -/
#guard_msgs in #eval chosen "seq(CALLS, SETS)"
-- The entry of `Sub` for its own slot does the same.
/-- info: "" -/
#guard_msgs in #eval chosen "seq(SETS, CALLS)" (above := "Sub.as.Sub.self.s")
-- `x.s()` on a `Sub` that is seen as a `Base` would run the `s` of `Base`.
/-- info: "declared: script.Base.self.s of script.Sub is script.Base.as.Base.self.s, and script.Sub.func.s answers for it" -/
#guard_msgs in #eval chosen "seq(SETS, CALLS)" (above := "Base.as.Base.self.s")

end Front.Build.LinkSample
