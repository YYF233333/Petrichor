/-
What the runner of the cases counts, on the trial program and on what is nearly that.

A run on a program that is not accepted must never be counted as the same, whatever it shows. So
each program here gives the lines that the case asks for, and only the first may count.
-/
import Meaning.Cases
import Meaning.Refused

namespace Meaning.Counted
open Meaning.Trial (B)

/-- The class of the file, which the trial's Core-E does not make. -/
def made : String := "type script.A = class extends RefCounted bound
request object.new[script.A](Type[script.A]) yields { made(script.A) failed(Fault) fault }
request object.deliver[script.A](script.A) take [0] yields { done(script.A) failed(Fault) fault }
request value.drop[script.A](script.A) take [0] yields releases { done() }
contract script.A.class.new(Ctx) -> (script.A) delta 0 { ok fault stop }
"
def new : String := "
script.A.class.new(ctx: Ctx) -> (script.A) {
    let (made_0) = op[ask object.new[script.A]](op[type script.A]() @ℓ) @ℓ in
    let (made_1) = op[ask object.deliver[script.A]](made_0) @ℓ in
    made_1
}
"

def trialCase (name : String) (seen : List String) (rules := "4.3.2.1") : Cases.Case :=
  { line := 1, rules, title := name, steps := [{ call := none }, { call := some (name, []), seen }] }

def case_ := trialCase "go" ["right", "index", "[1, 2, 15]"]

def right : String := Trial.right ++ Trial.index ++ Trial.size ++ Trial.write

def handed (p : Program) (s : Source) (update : String := right) : Handed :=
  { name := "t", program := p, files := [HandedFile.make "t.pet" s [] (.text (made ++ Trial.coreText (-1) update Trial.copied ++ new))] }

/-- §2.1.1.1 The file with `signal xs()` as its last item, a form outside of the slice, and the tree that leaves it out. -/
def signalled : Source :=
  Trial.source (Trial.items (-1) ++ [return .signal (← Trial.node) none false (Trial.ident "xs") none])
def withSignal : Program :=
  let last := (signalled.node.items.getLast?.map (·.id)).getD 0
  { Trial.program (-1) with files := (Trial.program (-1)).files.map ({ · with outside := [⟨.node last, Trial.cls, "a signal"⟩] }) }

def count (h : Handed) (cases : List Cases.Case := [case_]) : Cases.Total := ({} : Cases.Total).add (Cases.judge h "" cases)

-- Accepted: the case and the comparison are the same.
def whole := count (handed (Trial.program (-1)) Trial.ours)
#guard whole.accepted == 1 && whole.cases.same == 1 && whole.core.same == 1 && whole.good
-- The same runs beside a signal: nothing is the same, and it is no success.
def beside := count (handed withSignal signalled)
#guard (withSignal.report [signalled]).breaches.isEmpty && !(withSignal.report [signalled]).accepted
#guard beside.accepted == 0 && beside.outside == 1 && beside.left == [("a signal", 1)]
#guard beside.cases.same == 0 && beside.core.same == 0 && beside.cases.partSame == 1 && beside.core.partSame == 1 && !beside.good
-- A difference stays one, under its own name.
def besideWrong := count (handed withSignal signalled (Trial.index ++ Trial.right ++ Trial.size ++ Trial.write))
#guard besideWrong.core.partDiffers == 1 && besideWrong.core.differs == 0 && !besideWrong.good
#guard (count (handed (Trial.program (-1)) Trial.ours (Trial.index ++ Trial.right ++ Trial.size ++ Trial.write))).core.differs == 1
-- A tree that breaks a rule is not run, though its run would show the same: the source has the signal, and the tree is silent.
def silent := count (handed (Trial.program (-1)) signalled)
#guard silent.breach == 1 && silent.cases.notRun == 1 && silent.core.notRun == 1 && silent.cases.same + silent.cases.partSame == 0 && !silent.good
-- Every case is counted, also one that nothing can run.
def missing := count (handed (Trial.program (-1)) Trial.ours) [case_, trialCase "gone" ["1"]]
#guard missing.cases.runs == 2 && missing.core.runs == 2 && missing.cases.notRun == 1 && missing.core.notRun == 1 && missing.cases.same == 1
-- Nothing to look at is no success.
#guard !({} : Cases.Total).good && !(({} : Cases.Total).add { name := "", standing := .unread "" }).good

/-! ## When an object goes away -/

section
open Meaning.Refused (func var ty nm act print ident id source mirror)

def itemRef : Types.ClassRef := .script ⟨1, 0⟩
def itemTy : Types.Ty := .cls itemRef []
def string : Types.Ty := .builtin .string
def top : Types.Ty := .cls (.script ⟨0, 0⟩) []

def claims : Refused.Claims where
  value s l :=
    if s == "name" then .read (.member l (.here itemTy) ⟨⟨1, 0⟩, id s⟩) string
    else if s == "x" then .read (.member l (.here top) ⟨⟨0, 0⟩, id s⟩) itemTy
    else .read (.local l 0 (id s)) string
  new s := if s == "Item" then some (itemRef, itemTy) else none
  type := fun
    | "Item" => (.cls itemRef, itemTy)
    | "String" => (.builtin .string, string)
    | "void" => (.void, .void)
    | _ => (.builtin .int, .builtin .int)

def itemFile : List (B Syntax.Item) := [
  return .className (← Trial.node) (ident "Item") none,
  var "name" (some (ty "String")) none false true,
  func "_init" [("n", ty "String")] (ty "void") [return .assign (← Trial.node) .equal (← nm "name") (← nm "n")] false true]

def item (s : String) : B Syntax.Expr := do
  return .postfix (← Trial.node) (← nm "Item") [.member (← Trial.node) (ident "new"), .call (← Trial.node) [.value (← Trial.quoted s)]]
def let_ (x s : String) : B Syntax.Stmt := return .var (← Trial.node) (ident x) none true (some (← item s))
def say (s : String) : B Syntax.Stmt := print (Trial.quoted s)
def f (body : List (B Syntax.Stmt)) (name := "f") : B Syntax.Item := func name [] (ty "void") body false

def drops (items : List (B Syntax.Item)) : Handed :=
  let files := [source items, source itemFile]
  { name := "t", program := mirror claims files
    files := files.zipIdx.map fun (s, i) =>
      HandedFile.make (if i == 0 then "t.pet" else "item.pet") s [] (.missing "a check") }

/-- The first object is the host's. Each following `Item` gets the next number as it is made. -/
def observed (h : Handed) (calls : List String := ["f"]) : Option (List Obs) :=
  let p := h.program
  if !(p.reportOf (h.files.map (·.source))).accepted then none else
  (p.run p.start none (.new :: calls.map fun name => .call name [])).toOption.map (·.log.toList)

-- §4.3.1.1b §4.3.1.2d A variable holds the item until the block ends. A statement lets it go sooner.
def atTheEnd := drops [f [let_ "a" "a", say "end"]]
def atOnce := drops [f [act (item "a"), say "end"]]
#guard observed atTheEnd matches some [.made _ _, .made 1 _, .line "end", .gone 1]
#guard observed atOnce matches some [.made _ _, .made 1 _, .gone 1, .line "end"]
-- §4.3.1.2d Both variables let go at the end of the block (their relative order is unspecified).
def two := drops [f [let_ "a" "a", let_ "b" "b"]]
#guard (observed two).any fun os => os.contains (.gone 1) && os.contains (.gone 2) && os.length == 5

-- §4.3.1.2b The old value of a member goes in the call that replaces it.
def swap : B Syntax.Stmt := return .assign (← Trial.node) .equal (← nm "x") (← item "new")
def x : B Syntax.Item := var "x" (some (ty "Item")) (some (item "old")) false
def inF := drops [x, f [swap, say "f"], f [say "g"] "g"]
def inG := drops [x, f [say "f"], f [swap, say "g"] "g"]
#guard observed inF ["f", "g"] matches
  some [.made _ _, .made 1 _, .made 2 _, .gone 1, .line "f", .line "g"]
#guard observed inG ["f", "g"] matches
  some [.made _ _, .made 1 _, .line "f", .made 2 _, .gone 1, .line "g"]

-- A notification left out of the tree can print. The runner cannot decide the case.
def whole_ : Handed :=
  let h := atTheEnd
  let s := source (itemFile ++ [func "_notification" [("what", ty "int")] (ty "void") [say "drop"] false])
  let last := (s.node.items.getLast?.map (·.id)).getD 0
  { h with
    files := h.files.zipIdx.map fun (x, i) => if i == 1 then { x with source := s.node } else x
    program := { h.program with files := h.program.files.zipIdx.map fun (x, i) =>
      if i == 1 then { x with outside := [⟨.node last, ⟨1, 0⟩, "the engine calls it"⟩] } else x } }
#guard let t := count whole_ [trialCase "f" ["end"] "4.3.1.2d"]
  t.outside == 1 && t.cases.notRun == 1 && !t.good

end

/-! ## Integer operations and 32-bit storage -/

section
open CoreK (Value)
open Types (Ty)

/-- What an action by itself gives, or the kind of its error. -/
def alone (x : M Value) (p : Program := { files := [], names := [] }) : Except String Value :=
  match p.alone x {} with
  | (.ok v, _) => .ok v
  | (.error (.later what), _) => .error what
  | (.error _, s) => .error (s.world.log.toList.getLast?.map (fun | .fault kind _ => kind | _ => "?") |>.getD "?")

-- §3.5.1c, ch3/bits.pet. The bit set in both operands is absent from the result.
#guard alone (operate (.node 0) .bitXor (.builtin .int) (.builtin .int) (.int 6) (.int 3))
  matches .ok (.int 5)

def whole2 (x y : Int) : Value := .engine "Vector2i" [(Int64.ofInt x).toUInt64, (Int64.ofInt y).toUInt64]
def by_ (op : SyntaxKinds.BinaryOp) (v : Value) (n : Int64) := alone (operate (.node 0) op (.builtin .vector2i) (.builtin .int) v (.int n))
-- §4.4.1c, ch4/numbers.pet, "a vector of int is divided by the whole int".
#guard by_ .divide (whole2 10 (-20)) 4294967296 matches .ok (.engine "Vector2i" [0, 0])
#guard (by_ .modulo (whole2 10 (-20)) 4294967296).toOption == some (whole2 10 (-20))
#guard (by_ .divide (whole2 7 (-7)) 2).toOption == some (whole2 3 (-3))
#guard (by_ .divide (whole2 (-2147483648) 0) (-1)).toOption == some (whole2 (-2147483648) 0)
#guard by_ .modulo (whole2 1 2) 0 matches .error "IntDivByZero"

/-- What a variable of the engine's type has when `new` is written into it behind the names or numbers of its parts. -/
def after (start new : Value) (parts : List (String ⊕ Int64)) : Except String Value :=
  let names := parts.filterMap fun | .inl x => some x | _ => none
  let steps := parts.map fun
    | .inl x => Step.field (.node 0) (.ofNat (names.idxOf x)) (.builtin .int)
    | .inr i => .index (.node 0) (.mk (.unary (.node 0) .negate (.mk (.lit (.node 0) (.int (-i)) (.builtin .int)) .same (.builtin .int)) (.builtin .int)) .same (.builtin .int)) (.builtin .int)
  let p : Program := { files := [], names := names.zipIdx.map fun (x, i) => (.ofNat i, x) }
  alone (p := p) do
    declare 0 (some start)
    declare 1 (some new)
    let _ ← (Stmt.assign (.node 0) (.mk (.local (.node 0) 0 0) (.builtin .vector2i) steps) (.mk (.read (.local (.node 0) 1 0) (.builtin .int)) .same (.builtin .int))).run ⟨p⟩
    readLocal 0
def engine (t : String) (xs : List Float) : Value := .engine t (xs.map (·.toBits))
def real (x : Float) : Value := .float x.toBits
def tenth : Float := (0.1 : Float).toFloat32.toFloat
-- §4.4.1d, ch4/numbers.pet, "a narrower place keeps the low bits of an int and the nearest value of a float": the low 32 bits of an `int`, by name and by number, also in a rectangle.
#guard (after (whole2 0 0) (.int 4294967297) [.inl "x"]).toOption == some (whole2 1 0)
#guard (after (whole2 0 0) (.int 4294967295) [.inr 1]).toOption == some (whole2 0 (-1))
#guard (after (.engine "Rect2i" [1, 2, 3, 4]) (.int 4294967303) [.inl "size", .inl "x"]).toOption == some (.engine "Rect2i" [1, 2, 7, 4])
#guard (after (.engine "Rect2i" [1, 2, 3, 4]) (whole2 8 9) [.inl "position"]).toOption == some (.engine "Rect2i" [8, 9, 3, 4])
-- The nearest `float` of single precision, which 0.5 is and 0.1 is not.
#guard tenth != 0.1
#guard (after (engine "Vector2" [0, 0]) (real 0.1) [.inl "y"]).toOption == some (engine "Vector2" [0, tenth])
#guard (after (engine "Color" [0, 0, 0, 1]) (real 0.5) [.inr 2]).toOption == some (engine "Color" [0, 0, 0.5, 1])
#guard (after (engine "Transform3D" (List.replicate 12 0)) (real 0.1) [.inl "basis", .inl "y", .inl "z"]).toOption
  == some (engine "Transform3D" [0, 0, 0, 0, 0, tenth, 0, 0, 0, 0, 0, 0])
#guard (after (engine "Transform3D" (List.replicate 12 0)) (real 0.5) [.inl "origin", .inl "x"]).toOption
  == some (engine "Transform3D" [0, 0, 0, 0, 0, 0, 0, 0, 0, 0.5, 0, 0])
-- §4.5.1a: no part is counted from the end.
#guard after (whole2 0 0) (.int 1) [.inr (-1)] matches .error "IndexOutOfRange"
#guard after (whole2 0 0) (.int 1) [.inr 2] matches .error "IndexOutOfRange"

/-! ## Copies of packed arrays, and hashes -/

/-- `PackedInt32Array(p)` for a `p` with a 1 in it, which then gets a 9. -/
def copyOf (t : Types.Builtin) : Except String Value :=
  let p : Program := { files := [], names := [] }
  alone do
    let own ← keep (← fromWorld (·.newBox (.array #[.int 1]) (.builtin .packedInt32Array)))
    declare 0 (some own)
    let copy ← (Expr.packed (.node 0) ⟨.node 0, 0⟩ (.read (.local (.node 0) 0 0) (.builtin .packedInt32Array)) (.builtin t)).eval ⟨p⟩
    let _ ← (Env.mk p).callOn (.node 0) own (.builtin .packedInt32Array) "append" [.builtin .int] [.int 9]
    return .text .string ((← world).shown .plain copy ++ " " ++ (← world).shown .plain own)
-- §4.5.1d
#guard copyOf .packedInt32Array matches .ok (.text .string "[1] [1, 9]")
-- One of another kind is not stated.
#guard copyOf .packedInt64Array matches .error _

/-! ## Keys -/

namespace Keys

/-- A value that a world has yet to be given: containers by what is in them. -/
inductive Made where
  | of (v : Value)
  | array (t : Types.Builtin) (items : List Made)
  | dict (items : List (Made × Made))

def Made.put : Nat → World → Made → World × Value
  | 0, w, _ => (w, .unit)
  | n + 1, w, m => match m with
    | .of v => (w, v)
    | .array t ms =>
      let (w, xs) := ms.foldl (fun (w, xs) m => let (w, x) := m.put n w; (w, xs.push x)) (w, #[])
      w.newBox (.array xs) (.builtin t)
    | .dict ms =>
      let (w, es) := ms.foldl (fun (w, es) (k, x) => let (w, k) := k.put n w; let (w, x) := x.put n w; (w, es.push (k, x))) (w, #[])
      w.newBox (.dict es) (.builtin .bareDict)

def text (s : String) : Made := .of (.text .string s)
def name (s : String) : Made := .of (.text .name s)
def number (n : Int64) : Made := .of (.int n)
def nan : Made := .of (.float (0.0 / 0.0 : Float).toBits)
/-- Whether `b` finds the key `a` in a bare dictionary, and in one of the type `Dictionary[Variant, Variant]`. -/
def finds (a b : Made) : Bool × Bool :=
  let (w, a) := a.put 9 {}
  let (w, b) := b.put 9 w
  let (w, bare) := w.newBox (.dict #[(a, .unit)]) (.builtin .bareDict)
  let (w, own) := w.newBox (.dict #[(a, .unit)]) (.dict .variant .variant)
  ((w.entry? bare b).isSome, (w.entry? own b).isSome)
def turned (x y : Made) : Made × Made := (.dict [(text "a", x), (text "b", y)], .dict [(text "b", y), (text "a", x)])
def list (ms : List Made) : Made := .array .bareArray ms
-- §4.4.4.1b What Godot 4.8 (6b1d992) answers to `d.has(b)` behind `d[a] = 1`, beside the rule of the language (§4.4.2).
#guard finds (turned (number 1) (number 2)).1 (turned (number 1) (number 2)).2 == (false, true)
#guard finds (text "a") (name "a") == (true, true) && finds (list [text "a"]) (list [name "a"]) == (false, true)
#guard finds (.dict [(text "a", number 1)]) (.dict [(name "a", number 1)]) == (true, true) && finds (.dict [(number 1, text "a")]) (.dict [(number 1, name "a")]) == (false, true)
#guard finds (.dict [(list [text "a"], number 1)]) (.dict [(list [name "a"], number 1)]) == (false, true)
#guard finds nan nan == (true, true) && finds (list [nan]) (list [nan]) == (false, true) && finds (.dict [(nan, number 1)]) (.dict [(nan, number 1)]) == (true, true)
#guard finds (.array .packedFloat64Array [nan]) (.array .packedFloat64Array [nan]) == (true, true)
  && finds (list [.array .packedFloat64Array [nan]]) (list [.array .packedFloat64Array [nan]]) == (true, true)
#guard finds (.of (.float 0)) (.of (.float (-0.0 : Float).toBits)) == (true, true) && finds (number 1) (.of (.float (1.0 : Float).toBits)) == (false, false)
#guard finds (.of (.engine "Vector2" [0, 0])) (.of (.engine "Vector2" [(-0.0 : Float).toBits, 0])) == (true, true)
#guard finds (list []) (list []) == (true, true) && finds (.array .packedInt64Array [number 1]) (list [number 1]) == (false, false)
-- The keys of a key stand in another order, and yet both have one hash.
#guard finds (.dict [(list [text "a"], number 1), (list [name "a"], number 1)]) (.dict [(list [name "a"], number 1), (list [text "a"], number 1)]) == (true, true)
/-- `a == b` for two bare dictionaries with these entries. -/
def equals (a b : List (Made × Made)) : Bool :=
  let (w, a) := (Made.dict a).put 9 {}
  let (w, b) := (Made.dict b).put 9 w
  w.equal (.builtin .bareDict) (.builtin .bareDict) a b && w.equal (.builtin .bareDict) (.builtin .bareDict) b a
/-- `{{"a": 1, "b": 2}: x, {"b": 2, "a": 1}: y}`: to the language both keys are one. -/
def twice (x y : Int64) : List (Made × Made) := let (a, b) := turned (number 1) (number 2); [(a, number x), (b, number y)]
-- §4.4.2h Each entry goes with one of the other.
#guard equals (twice 1 2) (twice 2 1) && equals (twice 1 1) (twice 1 1) && !equals (twice 1 2) (twice 1 1) && !equals (twice 1 2) (twice 2 2)

end Keys

/-- Moments of a run with a value of each: `{"a": 1, &"b": [x]}` in one order or the other, with one array or two. -/
def moments : List (World × Value) :=
  let table (x : Int64) (turned shared : Bool) (spare : Nat) : World × Value :=
    let w := (List.range spare).foldl (fun w _ => (w.newBox (.array #[]) (.builtin .bareArray)).1) ({} : World)
    let (w, inner) := w.newBox (.array #[.int x]) (.builtin .bareArray)
    let (w, other) := if shared then (w, inner) else w.newBox (.array #[.int x]) (.builtin .bareArray)
    let es := [(.text .string "a", inner), (.text (if turned then .string else .name) "b", other)]
    w.newBox (.dict (if turned then es.reverse else es).toArray) (.builtin .bareDict)
  [table 1 false true 0, table 1 true true 3, table 1 false false 1, table 2 false true 0]
/-- Whether a hash keeps what §4.4.3.2 asks, as far as these moments show it. -/
def keepsHash (h : World → Value → UInt64) : Bool :=
  moments.all fun (w, a) => moments.all fun (w', b) => !w.sameKey w' a b || h w a == h w' b
-- The first three are the same key, and the fourth is another one.
#guard moments.map (fun (w', b) => moments.any fun (w, a) => w.sameKey w' a b && a != b) == [true, true, true, false]
example : World.IsHash fun _ _ => 0 := fun _ _ _ _ _ => rfl
#guard keepsHash fun w v => .ofNat ((w.dict? v).elim 0 (·.size))
-- One by the text knows the order and the kind of a text, and one by the numbers of the containers what is shared.
#guard !keepsHash fun w v => hash (w.shown .plain v)
#guard !keepsHash fun w v => .ofNat ((w.dict? v).elim 0 fun es => (es.toList.map (·.2)).eraseDups.length)

end

/-! ## Containers behind bare ones -/

section
open CoreK (Value)
open Types (Ty)

/-- §6.1.2.2c §6.1.2.2e What a method of the bare container leaves in one that was made with the type `ty`, and the errors. -/
def through (ty : Ty) (has : Items) (name : String) (args : List Value) : List Value × List String :=
  let p : Program := { files := [], names := [] }
  let act : M Unit := do
    let box ← keep (← fromWorld (·.newBox has ty))
    let bare : Ty := if (entryOf ty).isSome then .builtin .bareDict else .builtin .bareArray
    let _ ← (Env.mk p).callOn (.node 0) box bare name (args.map fun _ => .variant) args
  let (_, s) := p.alone act {}
  ((s.world.boxes[0]?.map (·.items.values)).getD [], s.world.log.toList.map fun | .fault kind _ => kind | _ => "?")
def any (v : Value) : Value := .variant v
def number (x : Float) : Value := .float x.toBits
def name (s : String) : Value := .text .name s
def ints := through (.array (.builtin .int)) (.array #[.int 1, .int 2])
-- §3.1.1.2e §6.1.2.1a, ch6/encode.pet, "through a plain array only what the array below it may hold gets in, and nothing is cut to fit".
#guard [.text .string "a", number 1.5].all fun v => ints "append" [any v] == ([.int 1, .int 2], ["ElementType"])
#guard ints "set" [.int 0, any (.text .string "a")] == ([.int 1, .int 2], ["ElementType"])
#guard ints "append" [any (.int 3)] == ([.int 1, .int 2, .int 3], []) && ints "append" [any (.bool true)] == ([.int 1, .int 2], ["ElementType"])
-- ch6/encode.pet, "what an assignment converts is converted on its way through a plain array". An `int` goes into an `Array[float]` as a `float`, and texts take the kind of the array.
def floats := through (.array (.builtin .float)) (.array #[number 0.5])
#guard floats "append" [any (.int 1)] == ([number 0.5, number 1], []) && floats "set" [.int 0, any (.int 2)] == ([number 2], [])
  && floats "append" [any (.bool false)] == ([number 0.5], ["ElementType"])
#guard through (.array (.builtin .nodePath)) (.array #[]) "append" [any (.text .string "a//b")] == ([.text .path "a/b"], [])
#guard through (.array (.builtin .stringName)) (.array #[name "n"]) "append" [any (.text .string "a")] == ([name "n", name "a"], [])
#guard through (.array (.builtin .string)) (.array #[.text .string "t"]) "append" [any (name "b")] == ([.text .string "t", .text .string "b"], [])
#guard through (.array (.builtin .nodePath)) (.array #[]) "append" [any (name "a")] == ([], ["ElementType"])
-- §3.5.2.2 The verifier has a type for each method that the slice lets in, on an array and on a dictionary.
def int : Ty := .builtin .int
def ofTables : List String := ["has_all", "get_or_add", "keys", "values", "merge", "merged", "find_key"]
#guard (Trial.program 0).hier.any fun H => containerMethods.all fun m =>
  (ofTables.contains m || (arrayMethod H (.array int) int m).isSome) && (!engineHas "methods:Dictionary" m || (dictMethod H (.dict int int) int int m 1).isSome)

/-- §4.5.1d What a copy of `[[1], o]` shows when the inner array gets a 9 behind that. `o`: an object of this class. -/
def copied (cls name : String) (args : List Value) : Except String String :=
  let p : Program := { files := [], names := [] }
  let act : M String := do
    let inner ← keep (← fromWorld (·.newBox (.array #[.int 1]) (.array (.builtin .int))))
    let o ← keep (← fromWorld (·.newObject cls true []))
    let box ← keep (← fromWorld (·.newBox (.array #[inner, o]) (.builtin .bareArray)))
    let copy ← (Env.mk p).callOn (.node 0) box (.builtin .bareArray) name (args.map fun | .bool _ => .builtin .bool | _ => .builtin .int) args
    let _ ← (Env.mk p).callOn (.node 0) inner (.array (.builtin .int)) "append" [.builtin .int] [.int 9]
    return (← world).shown .plain copy
  match (p.alone act {}).1 with
  | .ok s => .ok s
  | .error (.later what) => .error what
  | .error _ => .error "an error"
-- ch4/tables-containers.pet, "a deep copy goes its own way, a flat one shares what is inside".
#guard [("duplicate", []), ("duplicate", [.bool true]), ("duplicate_deep", []), ("duplicate_deep", [.int 1])].map (fun (m, args) => copied "RefCounted" m args)
  matches [.ok "[[1, 9], <RefCounted#0>]", .ok "[[1], <RefCounted#0>]", .ok "[[1], <RefCounted#0>]", .ok "[[1], <RefCounted#0>]"]
-- Godot 4.8 keeps the resource in the first two of these, and makes a new one in the last, also of one from a file.
#guard [("duplicate", [.bool true]), ("duplicate_deep", [.int 0]), ("duplicate_deep", [])].map (fun (m, args) => copied "Gradient" m args)
  matches [.ok "[[1], <Gradient#0>]", .ok "[[1], <Gradient#0>]", .ok "[[1], <Gradient#1>]"]
-- §4.5.1e1: new places behind a bare array are filled by its own type, those of a bare one with nothing.
#guard ints "resize" [.int 3] == ([.int 1, .int 2, .int 0], []) && floats "resize" [.int 2] == ([number 0.5, number 0], [])
#guard through (.array (.cls (.engine 0) [])) (.array #[]) "resize" [.int 1] == ([.unit], [])
#guard through (.builtin .bareArray) (.array #[.int 1]) "resize" [.int 2] == ([.int 1, .unit], [])
-- ch6/received.pet, "keys and values on their way through a plain dictionary, or from one".
def table := through (.dict (.builtin .string) (.builtin .float)) (.dict #[(.text .string "a", number 0.5)])
#guard table "set" [any (name "a"), any (.int 1)] == ([.text .string "a", number 1], [])
#guard table "set" [any (.text .string "b"), any (.text .string "text")] == ([.text .string "a", number 0.5], ["ElementType"])
def intTable := through (.dict (.builtin .int) (.builtin .string)) (.dict #[(.int 1, .text .string "a"), (.int 2, .text .string "b")])
#guard intTable "erase" [any (number 1.2)] == ([.int 1, .text .string "a", .int 2, .text .string "b"], [])
#guard intTable "erase" [any (number 1.0)] == ([.int 2, .text .string "b"], [])
#guard intTable "get_or_add" [any (number 1.7), any (.text .string "n")] == ([.int 1, .text .string "a", .int 2, .text .string "b"], ["ElementType"])

/-- §6.1.2.2e Whether nothing is stated of this value on its way through a bare array into one of the type `t`. -/
def isOpen (t : Ty) (v : Value) : Bool :=
  let p : Program := { files := [], names := [] }
  let act : M Value := do
    let box ← keep (← fromWorld (·.newBox (.array #[]) (.array t)))
    (Env.mk p).callOn (.node 0) box (.builtin .bareArray) "append" [.variant] [v]
  (p.alone act {}).1 matches .error (.later "§6.1.2: receiving this type")
-- An object, a container and a `T?` are not stated yet. An object among numbers is certain to be wrong.
#guard isOpen (.cls (.engine 0) []) (any (World.ref 0 true)) && isOpen (.array (.builtin .int)) (any (.handle 0)) && isOpen (.option (.cls (.engine 0) [])) (any .unit)
#guard !isOpen (.builtin .float) (any (World.ref 0 true)) && floats "append" [any (World.ref 0 true)] == ([number 0.5], ["ElementType"])

/-- §6.1.2.2d §6.1.2.2f `items[0]` of the type `t`, where the object behind it has another script now than the reference in the array. -/
def readAgain (ty t : Ty) (item : Value) : Option Value :=
  let (w, v) := ({} : World).newObject "Unit" true []
  let w := { w with objects := w.objects.modify 0 ({ · with binding := 7 }) }
  let (w, box) := w.newBox (.array #[item]) ty
  if v == .bound 0x8000000000000001 1 then w.read box t item else none
def unit : Ty := .cls (.engine 0) []
def old : Value := .bound 0x8000000000000001 1
-- ch6/shared.pet, "an array that the engine could share asks each object anew, one that only this language has keeps the reference".
#guard readAgain (.array unit) unit old == some (.bound 0x8000000000000001 7)
#guard readAgain (.array (.struct_ ⟨0, 0⟩ [])) (.struct_ ⟨0, 0⟩ []) (.product [old]) == some (.product [old])
-- §6.1.2.2f: the outside can leave nothing where an object has to be.
#guard readAgain (.array unit) unit .unit == none && (readAgain (.array (.option unit)) (.option unit) none_).isSome

-- §3.2.4 §4.5.1f3: `1` among the items `1.0`, and `1.0` in a Variant among `1`. Godot 4.8 says the same of the first two.
def asked (ty : Ty) (has : Items) (name : String) (type : Ty) (x : Value) : String :=
  let p : Program := { files := [], names := [] }
  let act : M String := do
    let box ← keep (← fromWorld (·.newBox has ty))
    let v ← (Env.mk p).callOn (.node 0) box ty name [type] [x]
    return (← world).shown .plain v
  match (p.alone act {}).1 with | .ok s => s | .error _ => "an error"
def ones := Items.array #[any (number 1), any (.int 1)]
#guard asked (.array .variant) ones "find" int (.int 1) == "1" && asked (.builtin .bareArray) ones "find" int (.int 1) == "1"
#guard asked (.array .variant) ones "count" .variant (any (number 1)) == "1" && asked (.array .variant) ones "has" int (.int 2) == "false"
#guard asked (.array (.builtin .float)) (.array #[number 1, number 1]) "count" .variant (any (.int 1)) == "2"
#guard asked (.array (.option int)) (.array #[some_ (.int 1)]) "has" .variant (any (number 1)) == "true"
#guard asked (.dict int .variant) (.dict #[(.int 4, any (number 1)), (.int 5, any (.int 1))]) "find_key" int (.int 1) == "Some(5)"
#guard asked (.dict int (.builtin .float)) (.dict #[(.int 4, number 1)]) "find_key" int (.int 1) == "Some(4)"
/-- §4.4.2b Whether the Variants with `[a]` and `[b]` in them are equal. -/
def within (a b : Value) : Bool :=
  let (w, x) := ({} : World).newBox (.array #[any a]) (.builtin .bareArray)
  let (w, y) := w.newBox (.array #[any b]) (.builtin .bareArray)
  w.equal .variant .variant (any x) (any y)
#guard ({} : World).equal (.option int) .variant (some_ (.int 1)) (any (number 1)) && !within (.int 1) (number 1) && within (.int 1) (.int 1) && within (.text .string "a") (name "a") && ({} : World).equal .variant .variant (any (.int 1)) (any (number 1))

-- §3.1.1.3a §3.1.1.5 A whole number as one with a fraction within `T?`, and a truth value as what it is in a `Variant`.
#guard convert (.option int) (.option (.builtin .float)) (some_ (.int 1)) == some_ (number 1) && convert (.builtin .bool) .variant (.bool true) == any (.bool true)
#guard convert (.option int) (.option .variant) none_ == some_ (any .unit)
  && convert (.option (.option int)) (.option .variant) none_ == none_
  && convert (.option (.option int)) (.option .variant) (some_ none_) == some_ (any .unit)
#guard [Value.unit, .obj 0].all fun v =>
  ({} : World).equal (.option int) .variant none_ (any v)
    && !({} : World).equal (.option (.option int)) .variant none_ (any v)
    && ({} : World).isItem false .variant (.option int) (any v) none_
-- §3.1.1.2c, ch3/paths.pet, and what Godot 4.8 makes of these.
#guard [("a//b", "a/b"), ("/a/", "/a"), ("//", "/"), ("a:b:", "a:b"), ("a:", "a"), (":b", ":b"), ("a::b", ""), ("", ""), ("/a//b:x:y", "/a/b:x:y")].all fun (s, t) =>
  convert (.builtin .string) (.builtin .nodePath) (.text .string s) == .text .path t && literal (.nodePath s) (.builtin .nodePath) == .text .path t

/-- §4.3.1.4, ch4/containers-go.pet: the objects that go as a method takes them out of an array of four. -/
def takenOut (name : String) (args : List Value) : List Nat :=
  let p : Program := { files := [], names := [] }
  let act : M Nat := do
    let items ← (List.range 4).mapM fun _ => fromWorld (·.newObject "script.Item" true [])
    let box ← fromWorld (·.newBox (.array items.toArray) (.builtin .bareArray))
    onWorld (·.hold box)
    let other ← keep (← fromWorld (·.newBox (.array #[]) (.builtin .bareArray)))
    let args := if name == "assign" then [other] else args
    let _ ← (Env.mk p).callOn (.node 0) box (.builtin .bareArray) name (args.map fun _ => if name == "assign" then .builtin .bareArray else int) args
    return (← world).log.size
  match p.alone act {} with
  | (.ok n, s) => (s.world.log.toList.take n).filterMap fun | .gone i => some i | _ => none
  | _ => []
-- §4.3.1.4, ch4/containers-go.pet: the quiet host releases every removed object of an array.
#guard (takenOut "resize" [.int 1]).mergeSort == [1, 2, 3] && (takenOut "clear" []).mergeSort == [0, 1, 2, 3] && (takenOut "assign" []).mergeSort == [0, 1, 2, 3]

-- §6.1.1e §6.1.2.2c: `Array[Node?]` is one of `Node`, and what is in an inner array the outer one does not say.
#guard mark (.option unit) == some unit && mark (.array (.builtin .int)) == some (.builtin .bareArray) && mark .variant == some .variant
-- §6.1.1e §6.1.2.3c: `Array[int?]`, `Dictionary[String, float?]` and `Dictionary[Variant, int]` are the language's own.
#guard (mark (.option (.builtin .int))).isNone && (mark (.dict (.builtin .string) (.option (.builtin .float)))).isNone
  && (mark (.dict .variant (.builtin .int))).isNone && (mark (.dict (.builtin .float) (.builtin .int))).isSome

end

/-! ### A number that the engine would cut off -/

/-- What `node.process_priority = i` shows, and what the property has behind it. -/
def priority (i : Int64) : Option (List String × Option CoreK.Value) :=
  let E : Env := { program := { files := [], names := [] } }
  let node : Object := { cls := "Node", counted := false, slots := [], props := [("process_priority", .int 0)] }
  match E.program.alone (E.store (.node 0) (.int i) (.prop (World.ref 0 false) "process_priority")) { objects := #[node] } with
  | (.error (.later _), _) => none
  | (_, s) => some (s.world.log.toList.map fun o => (Obs.showsAll [o]).headD "", (s.world.objects[0]?).bind (·.props.lookup "process_priority"))
-- §6.2.2d: `int32`, so the case of ch6/engine.pet, "a whole number that the engine would cut off does not go there", and the two last numbers that go.
#guard (priority 5).map (·.2) == some (some (.int 5))
#guard (priority 1099511627776).map (·.2) == some (some (.int 0)) && ((priority 1099511627776).any fun (l, _) => l.length == 1 && (l.headD "").startsWith "! NarrowInt")
#guard (priority 2147483647).map (·.2) == some (some (.int 2147483647)) && (priority 2147483648).map (·.2) == some (some (.int 0))
#guard (priority (-2147483648)).map (·.2) == some (some (.int (-2147483648))) && (priority (-2147483649)).map (·.2) == some (some (.int 0))
-- The engine cuts it off, so a program without a look at the number shows another one.
#guard Host.kept "process_priority" (.int 1099511627776) == .int 0 && Host.kept "process_priority" (.int 2147483648) == .int (-2147483648)

end Meaning.Counted
