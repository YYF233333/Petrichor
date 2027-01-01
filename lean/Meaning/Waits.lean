/-
Runs that wait, that never end, and that the outside changes the world of. The programs are trees written by hand, as the
verifier takes neither `await` nor `while` yet. What is expected is worked out from the clause that stands beside it.

Each course is one that is legal (`Program.Course`): nothing is shown by a host that no program could have.
-/
import Meaning.Course
import Meaning.Trial

namespace Meaning.Waits
open CoreK (Value)
open Types (Ty)
open Meaning.Trial (n as_ lit cls item itemTy int ints)

/-! ## The program -/

def names : List String := ["axis", "a", "b", "bump", "ever", "spin", "both", "add", "give", "lend", "take", "turns", "item", "keeps", "d", "said", "line", "node", "ranked", "process_priority", "coloured", "offsets", "colours", "g", "Holder", "_init", "held",
  "swapped", "items", "emptied", "clear", "Base", "Sub", "_notification", "what", "dies", "Dying", "keeper", "kept", "Unit", "Elite", "hp", "hit", "hits",
  "sets", "lost", "again", "units", "u", "deep", "Struct", "first", "grown", "resize", "Gradient", "loses", "rests", "opens", "empties", "lifts", "gives", "copies", "gs", "duplicate_deep", "keyed", "table", "fails", "Broken", "nodes", "failsToo", "BrokenToo", "Last", "any", "rows", "one", "Keeper", "rows", "xs", "i", "append",
  "print", "Item", "new", "S", "Object", "RefCounted", "Resource", "PackedScene", "Node"]
def id (s : String) : Types.NameId := .ofNat (names.idxOf s)
def vec : Ty := .builtin .vector2i
def rows : Ty := .array vec
def var (i : UInt32) (x : Local) (s : String) (t : Ty) : Expr := .read (.local (n i) x (id s)) t
def print (i : UInt32) (es : List Expr) : Stmt := .expr (n i) (.print (n (i + 1)) ⟨n (i + 2), id "print"⟩ es)
def wait (i : UInt32) (f : String) : Expr := .await (n i) ⟨cls, id f⟩ [] int
/-- A static function of the class, whose places are those of its name. -/
def func (f : String) (params : List (String × Ty)) (body : List Stmt) (ret : Ty := .void) : Func where
  head := { loc := n 0, name := id f }
  piece := f
  static := true
  params := params.map fun (x, t) => { loc := n 0, name := id x, type := none, ty := t }
  type := none
  ret
  root := 0
  body

/-- `rows[-1][await axis()] += 3`. `rows[-1]` is node 2, the index behind it node 5, and the statement node 1. -/
def bumps : Stmt := .update (n 1) .add
  (.mk (.item (n 2) (var 3 0 "rows" rows) (as_ (lit 4 (-1)))) vec [.index (n 5) (as_ (wait 6 "axis")) int]) .same int (as_ (lit 7 3)) int .same

/-
static async func axis() -> int, a() -> int, b() -> int
static async func bump(rows: Array[Vector2i]) -> void: rows[-1][await axis()] += 3
static async func ever(rows: Array[Vector2i]) -> void:
	while true: rows[-1][await axis()] += 3
static func spin() -> void:
	while true: print("x")
static async func both() -> void: print(await a(), await b())
static func add(xs: Array[int], i: int) -> void: xs.append(i)
static async func give(xs: Array[int]) -> void: add(xs, await a())
static func take(item: Item, i: int) -> void: print(i)
static async func lend() -> void: take(Item.new(), await a())
static async func turns() -> void:
	while true:
		var item := Item.new()
		take(item, await a())
static async func keeps(d: Dictionary[Item, Item]) -> void: await a()

Who runs `axis`, `a` and `b` chapter 5 says. Here the outside answers for them.
-/
def p : Program where
  names := names.zipIdx.map fun (s, i) => (.ofNat i, s)
  files := [{ classes := [
    { loc := n 0, name := none, id := cls, key := "script.A", base := .engine (id "RefCounted")
      funcs := [func "axis" [] [] int, func "a" [] [] int, func "b" [] [] int,
        func "bump" [("rows", rows)] [bumps],
        func "ever" [("rows", rows)] [.loop (n 0) (.lit (n 8) (.bool true) (.builtin .bool)) [bumps]],
        func "spin" [] [.loop (n 0) (.lit (n 1) (.bool true) (.builtin .bool)) [print 2 [.lit (n 5) (.string "x") (.builtin .string)]]],
        func "both" [] [print 0 [wait 3 "a", wait 4 "b"]],
        func "add" [("xs", ints), ("i", int)] [.expr (n 0) (.method (n 1) (var 2 0 "xs" ints) ⟨n 3, id "append"⟩ [as_ (var 4 1 "i" int)] .void)],
        func "give" [("xs", ints)] [.expr (n 0) (.call (n 1) (.static (n 2) .bare ⟨cls, id "add"⟩) [as_ (var 3 0 "xs" ints), as_ (wait 4 "a")] .void)],
        func "take" [("item", itemTy), ("i", int)] [print 0 [var 3 1 "i" int]],
        func "lend" [] [.expr (n 0) (.call (n 1) (.static (n 2) .bare ⟨cls, id "take"⟩)
          [as_ (.new (n 3) [⟨n 4, id "Item"⟩] ⟨n 5, id "new"⟩ (.script item) [] [] itemTy), as_ (wait 6 "a")] .void)],
        func "keeps" [("d", .dict itemTy itemTy)] [.expr (n 0) (wait 1 "a")],
        func "turns" [] [.loop (n 0) (.lit (n 1) (.bool true) (.builtin .bool)) [
          .var (n 2) 0 (id "item") none itemTy (some (as_ (.new (n 3) [⟨n 4, id "Item"⟩] ⟨n 5, id "new"⟩ (.script item) [] [] itemTy))),
          .expr (n 6) (.call (n 7) (.static (n 8) .bare ⟨cls, id "take"⟩) [as_ (var 9 0 "item" itemTy), as_ (wait 10 "a")] .void)]]] },
    { loc := n 0, name := some (id "Item"), outer := some cls, id := item, key := "script.A.Item", base := .engine (id "RefCounted") }] }]

/-! ## Courses, and what they show -/

def v (x y : Int) : Value := .engine "Vector2i" [(Int64.ofInt x).toUInt64, (Int64.ofInt y).toUInt64]
/-- A world in which the outside holds one container, behind `spare` others that nobody can reach. -/
def world (ty : Ty) (xs : List Value) (spare : Nat := 0) : World :=
  let w := (List.range spare).foldl (fun w _ => (w.newBox (.array #[]) ints).1) p.start
  let (w, x) := w.newBox (.array xs.toArray) ty
  { w.hold x with theirs := [x] }
def example_ : World := world rows [v 1 2]

def Value.shows : Value → String
  | .engine _ xs => toString (xs.map fun x => x.toInt64.toInt)
  | .int i => toString i
  | .float x => toString (Float.ofBits x)
  | .handle b => s!"box {b}"
  | v => ((World.object? v).map fun n => s!"o{n}").getD "?"
/-- `!` a request, `.` an end, and behind them the containers in reach. An error is by its kind and the node of its place. -/
def Seen.shows : Seen → String
  | .asks (.tells (.fault k (.code f _ (.node i)))) _ => s!"{k} at {f}:{i}"
  | .asks (.tells o) _ => o.shows
  | .asks (.wait f xs) r => s!"! {p.text f.name}({", ".intercalate (xs.map Value.shows)})" ++ inReach r
  | .asks (.next left) _ => s!"? one of {left}"
  | .asks (.slot _) _ => "? a slot"
  | .asks (.copy r cls mode) _ => s!"? copy {cls} {Value.shows r} by {mode}"
  | .ends (.ok _) r => "." ++ inReach r
  | .ends (.error .fault) r => ". fault" ++ inReach r
  | .ends (.error .cancelled) r => ". cancelled" ++ inReach r
  | .ends (.error (.later what)) _ => s!"nothing is stated: {what}"
where
  /-- The items of each. -/
  inReach (r : Reach) : String := String.join (r.boxes.map fun
    | some b => " " ++ toString (b.items.values.map Value.shows)
    | none => " -")

/-- One way to run a program, in a world. -/
structure Setting where
  program : Program := p
  form : Form := p.form
  world : World := example_
  pickFirst : Bool := false

def Setting.names (s : Setting) : Names := (s.world.reach {}).1
def Setting.start (s : Setting) : Reach := (s.world.reach {}).2
def Setting.meaning (s : Setting) : Meaning := s.form.meaning s.world s.names
def Setting.first (s : Setting) : Session := { world := s.world, names := s.names }

/-- What the outside does. What it is told of on the way there it answers without a change. -/
inductive Act where
  | enter (e : HostEntry) (change : Reach → Reach := fun r => r)
  /-- The answer to the `k`-th wait. -/
  | wait (k : Nat) (a : Answer) (change : Reach → Reach)
  /-- The answer to the question which entry goes next. -/
  | next (i : Nat) (change : Reach → Reach := fun r => r)
  /-- The answer to what it is told now. -/
  | done (change : Reach → Reach)
  /-- The answer to what it is asked now. -/
  | says (a : Answer) (change : Reach → Reach := fun r => r)
  /-- It answers the oldest thing that it was told. -/
  | oldest
  /-- It does `a` where it is told `text`, before it answers that. -/
  | at_ (text : String) (a : Act)

/-- A course so far, and where it has led. -/
structure Course where
  moves : List Move := []
  now : Session

/-- What the outside is told of or asked for and has not answered, the newest first, with its number, up to a question for an entry. -/
def Course.heard (c : Course) (pickFirst : Bool := false) : List (Nat × Ask) :=
  ((pending c.moves c.now.seen).filter fun (_, q) => !(q matches .wait ..)).takeWhile fun (_, q) =>
    q matches .tells _ | .slot _ | .copy .. || (pickFirst && q matches .next _)

def Setting.then_ (s : Setting) (steps : Nat) (c : Course) (what : What) (change : Reach → Reach := fun r => r) : Course :=
  let m : Move := ⟨what, change (reachNow s.start c.now.seen)⟩
  { moves := c.moves ++ [m], now := s.form.move steps c.now m }

/-- Nothing but `done` (or `nth 0` when `pickFirst`) to what it is told or asked for, until that is `text`. -/
def Setting.quiet (s : Setting) (steps : Nat) (text : Option String) : Nat → Course → Course
  | 0, c => c
  | fuel + 1, c => match c.heard s.pickFirst with
    | (n, q) :: _ =>
      let ans : Answer := if q matches .next _ then .nth 0 else .done
      if c.now.cut || text == some (Seen.shows (.asks q {})) then c else s.quiet steps text fuel (s.then_ steps c (.answer n ans))
    | [] => c

def Setting.act (s : Setting) (steps : Nat) (c : Course) (a : Act) (text : Option String := none) : Course :=
  let nth (c : Course) (ok : Ask → Bool) (k : Nat) : Nat :=
    ((c.now.seen.zipIdx.filterMap fun | (.asks q _, n) => if ok q then some n else none | _ => none)[k]?).getD 999
  let before := c
  let c := s.quiet steps text 200 c
  match a with
  | .enter e change => s.then_ steps c (.enter e) change
  | .wait k a change => s.then_ steps c (.answer (nth c (· matches .wait ..) k) a) change
  | .next i change => s.then_ steps c (.answer (((pending c.moves c.now.seen).head?.map (·.1)).getD 999) (.nth i)) change
  | .done change => s.then_ steps c (.answer (((c.heard s.pickFirst).head?.map (·.1)).getD 999) .done) change
  | .says a change => s.then_ steps c (.answer (((c.heard s.pickFirst).head?.map (·.1)).getD 999) a) change
  | .oldest => s.then_ steps c (.answer (((c.heard s.pickFirst).getLast?.map (·.1)).getD 999) .done)
  | .at_ text a => s.act steps before a (some text)

/-- The course that the acts make, as `steps` steps show it, and at its end nothing that it was told of is without an answer. -/
def Setting.course (s : Setting) (acts : List Act) (steps : Nat := 100) : Course :=
  s.quiet steps none 200 (acts.foldl (fun c a => s.act steps c a) { now := s.first })

def call (f : String) (args : List Value := []) : Act := .enter (.step none (.call f args))
def answer (k : Nat) (a : Answer) (change : Reach → Reach := fun r => r) : Act := .wait k a change
def wakes (k : Nat) (x : Int64 := 0) := answer k (.value (.int x))

/-- The outside writes other items into the container, makes it read-only, and lets go of it. -/
def becomes (xs : List Value) (r : Reach) : Reach := { r with boxes := r.boxes.map (·.map ({ · with items := .array xs.toArray })) }
def frozen (r : Reach) : Reach := { r with boxes := r.boxes.map (·.map ({ · with readOnly := true })) }
def leaves (r : Reach) : Reach := { r with holds := [] }

def Setting.shows (s : Setting) (acts : List Act) (steps : Nat := 100) : List String :=
  ((s.meaning steps (s.course acts).moves).filter fun seen => !(s.pickFirst && seen matches .asks (.next _) _)).map Seen.shows
def Setting.legal (s : Setting) (c : Course) : Bool := s.program.courseIn s.start s.meaning 100 c.moves
/-- The course is legal, and shows this. -/
def Setting.gives (s : Setting) (acts : List Act) (want : List String) : Bool := s.legal (s.course acts) && s.shows acts == want
/-- The holds that are left on the container, which nobody sees. -/
def Setting.left (s : Setting) (acts : List Act) : List Nat :=
  ((s.course acts).now.world.boxes.map (·.holds)).toList

def here : Setting := {}
def bump : Act := call "bump" [.handle 0]

/-! ## `rows[-1][await axis()] += 3`, whatever the outside does while it waits (§4.3.2.2c, §4.3.1.1b) -/

/-- What the outside does, and what is seen of it by the clause. -/
def five : List (List Act × List String) := [
  ([bump, wakes 0], ["! axis() [[1, 2]]", ". [[4, 2]]"]),
  -- The example of the text: -1 is the place that it names after the wait, and the vector is the one that is there then.
  ([bump, answer 0 (.value (.int 0)) (becomes [v 9 9, v 20 21])], ["! axis() [[1, 2]]", ". [[9, 9], [23, 21]]"]),
  ([bump, answer 0 (.value (.int 0)) (becomes [])], ["! axis() [[1, 2]]", "IndexOutOfRange at bump:2", ". fault []"]),
  ([bump, answer 0 (.value (.int 0)) frozen], ["! axis() [[1, 2]]", "ReadOnly at bump:2", ". fault [[1, 2]]"]),
  ([bump, answer 0 .cancelled], ["! axis() [[1, 2]]", ". cancelled [[1, 2]]"])]
#guard five.all fun (acts, want) => here.gives acts want && here.left acts == [1]
-- §4.3.1.1b: the statement holds the array, so it is there behind the wait also where nobody else holds it, and goes at the end.
#guard here.gives [bump, answer 0 (.value (.int 1)) leaves] ["! axis() [[1, 2]]", ". -"]
#guard here.left [bump, answer 0 (.value (.int 1)) leaves] == [0]
-- §4.3.2.2c §4.5.1a: a vector has no part 2 and none from its end. The task itself can fail, and says nothing more here (§4.1.3.1b).
#guard here.gives [bump, wakes 0 2] ["! axis() [[1, 2]]", "IndexOutOfRange at bump:5", ". fault [[1, 2]]"]
#guard here.gives [bump, wakes 0 (-1)] ["! axis() [[1, 2]]", "IndexOutOfRange at bump:5", ". fault [[1, 2]]"]
#guard here.gives [bump, answer 0 .failed] ["! axis() [[1, 2]]", ". fault [[1, 2]]"]
-- §4.3.2.2c: both wrong at once. The place in the array is looked for first, and a write is refused last.
#guard here.gives [bump, answer 0 (.value (.int 9)) (becomes [])] ["! axis() [[1, 2]]", "IndexOutOfRange at bump:2", ". fault []"]
#guard here.gives [bump, answer 0 (.value (.int 9)) frozen] ["! axis() [[1, 2]]", "IndexOutOfRange at bump:5", ". fault [[1, 2]]"]
-- §4.1.3.1d Two that wait at once, answered in either order: each adds to what is there then.
#guard here.gives [bump, bump, wakes 0 0, wakes 1 1] ["! axis() [[1, 2]]", "! axis() [[1, 2]]", ". [[4, 2]]", ". [[4, 5]]"]
#guard here.gives [bump, bump, wakes 1 1, wakes 0 0] ["! axis() [[1, 2]]", "! axis() [[1, 2]]", ". [[1, 5]]", ". [[4, 5]]"]
#guard here.left [bump, bump, wakes 1 1, wakes 0 0] == [1]

/-! ## `while true`, with a wait in each round and without one (§4.3.1.1c) -/

def ever : Act := call "ever" [.handle 0]
/-- The outside wakes it `n` times in turn, and changes nothing. -/
def woken (n : Nat) : List Act := ever :: (List.range n).map (wakes ·)
/-- What is seen of `n` rounds that are over and of the wait in the next one. -/
def rounds (n : Nat) : List String := (List.range (n + 1)).map fun k => s!"! axis() [[{1 + 3 * k}, 2]]"
#guard here.gives (woken 60) (rounds 60)

/-- One step goes into the function, and one into each round. So `n` steps come to `n - 1` waits, and show nothing behind them,
whatever else the outside does. -/
def cutIn (n : Nat) : List String := here.shows (woken 60) n
#guard cutIn 0 == [] && cutIn 1 == [] && cutIn 2 == rounds 0 && cutIn 6 == rounds 4 && cutIn 51 == rounds 49 && cutIn 100 == rounds 60
-- What fewer steps show is the beginning of what more show, as `Form.meaning_more` proves for every program and course.
#guard ([1, 2, 6, 51, 100].zip [2, 6, 51, 100, 200]).all fun (n, k) => (cutIn n).isPrefixOf (cutIn k)
/-- §4.1.3.1 At the cut nothing is let go: the array has the hold of the outside, that of the parameter and that of the statement. -/
def heldAt (steps : Nat) : List Nat :=
  (((here.course (woken 60)).moves.foldl (here.form.move steps) here.first).world.boxes.map (·.holds)).toList
#guard heldAt 6 == [3]

/-- The outside makes the array longer while it waits, and cancels, after `n` rounds. -/
def longerThenCancel (n : Nat) : List Act :=
  (woken n).append [answer n .cancelled fun r => becomes (((r.boxes.head?.join).map (·.items.values)).getD [] ++ [v 50 50]) r]
def ending (n : Nat) : List String := rounds n ++ [s!". cancelled [[{1 + 3 * n}, 2], [50, 50]]"]
-- In the first round, after two, and in a late one. Nothing is written behind the cancelling, and one hold is left.
#guard [0, 2, 40].all fun n => here.gives (longerThenCancel n) (ending n) && here.left (longerThenCancel n) == [1]
-- Made longer and woken: from then on -1 is the new item.
#guard here.gives [ever, wakes 0, answer 1 (.value (.int 0)) (becomes [v 4 2, v 50 50])]
  ["! axis() [[1, 2]]", "! axis() [[4, 2]]", "! axis() [[4, 2], [53, 50]]"]

-- §4.3.1.2d: the variables of a round go at its end, before the next one, and also where the round is cancelled.
#guard here.gives [call "turns", wakes 0 5, answer 1 .cancelled]
  ["made 0: script.A.Item", "! a() [[1, 2]]", "5", "gone 0", "made 1: script.A.Item", "! a() [[1, 2]]", "gone 1", ". cancelled [[1, 2]]"]

/-- A loop that never asks. Each number of steps shows more lines, and none an end. -/
def spun (n : Nat) : List String := here.shows [call "spin"] n
#guard spun 1 == [] && spun 2 == ["x"] && spun 51 == List.replicate 50 "x" && (spun 51).isPrefixOf (spun 400)

/-! ## A wait among the arguments (§4.1.1.1b, §4.3.1.1b) -/

-- `print(await a(), await b())`: `b` starts when `a` is over, and the line comes behind both.
#guard here.gives [call "both", wakes 0 5, wakes 1 7] ["! a() [[1, 2]]", "! b() [[1, 2]]", "57", ". [[1, 2]]"]
#guard here.gives [call "both", answer 0 .failed] ["! a() [[1, 2]]", ". fault [[1, 2]]"]
#guard here.gives [call "both", wakes 0 5, answer 1 .cancelled] ["! a() [[1, 2]]", "! b() [[1, 2]]", ". cancelled [[1, 2]]"]

def numbers : Setting := { world := world ints [.int 1] }
def give : Act := call "give" [.handle 0]
-- `add(xs, await a())`: the array was taken before the wait, and what is in it is what is there then.
#guard numbers.gives [give, wakes 0 5] ["! a() [1]", ". [1, 5]"]
#guard numbers.gives [give, answer 0 (.value (.int 5)) (becomes [.int 7, .int 8])] ["! a() [1]", ". [7, 8, 5]"]
#guard numbers.gives [give, answer 0 .cancelled (becomes [])] ["! a() [1]", ". cancelled []"] && numbers.left [give, answer 0 .cancelled] == [1]
-- `take(Item.new(), await a())`: the item is held while it waits, and goes where the statement ends, also when that is by cancelling.
#guard here.gives [call "lend", wakes 0 5] ["made 0: script.A.Item", "! a() [[1, 2]]", "5", "gone 0", ". [[1, 2]]"]
#guard here.gives [call "lend", answer 0 .cancelled] ["made 0: script.A.Item", "! a() [[1, 2]]", "gone 0", ". cancelled [[1, 2]]"]

/-! ## Multiple holds go in whatever order the host chooses (§4.3.1.4) -/

/-- The outside holds a dictionary with three entries, each of an object and another one, and nothing else holds these. -/
def table : Setting where
  world :=
    let w := (List.range 6).foldl (fun w _ => (w.newObject "script.A.Item" true []).1) p.start
    let o (n : Nat) : Value := World.ref n true
    let (w, d) := w.newBox (.dict #[(o 0, o 1), (o 2, o 3), (o 4, o 5)]) (.dict itemTy itemTy)
    { w.hold d with theirs := [d], log := #[] }
/-- The outside lets go of it while it waits, so it goes at the end of the function. -/
def keeps : List Act := [call "keeps" [.handle 0], answer 0 (.value (.int 0)) leaves]
def takes (i : Nat) : Act := .next i
def lines (go : List Nat) : List String := go.map fun n => s!"gone {n}"
/-- What is seen behind the answer to the wait. -/
def Setting.behind (s : Setting) (acts : List Act) : List String := (s.shows acts).drop 1
def lawful (s : Setting) (acts : List Act) : Bool := s.legal (s.course acts)
-- In `releaseItems (.dict es)`, the pending list is `[o5, o4, o3, o2, o1, o0]`. Any permutation of all 6 holds is legal.
#guard [([0, 0, 0, 0, 0], [5, 4, 3, 2, 1, 0]), ([5, 4, 3, 2, 1], [0, 1, 2, 3, 4, 5]), ([1, 0, 2, 0, 1], [4, 5, 1, 3, 0, 2])].all fun (picks, go) =>
  let acts := keeps ++ picks.map takes
  let want := (picks.zipIdx.flatMap fun (_, k) => [s!"? one of {6 - k}", s!"gone {go[k]!}"]) ++ [s!"gone {go[5]!}", ". -"]
  lawful table acts && table.behind acts == want

/-! ## What the outside sees, and what it may do -/

-- §4.2.1b: a world with three more containers, which the outside cannot reach. All it sees is the same.
def elsewhere : Setting := { world := world rows [v 1 2] 3 }
#guard here.start == elsewhere.start && here.world.boxes.size != elsewhere.world.boxes.size
#guard (five.map (·.1) ++ [woken 5, longerThenCancel 2, [bump, bump, wakes 1 1, wakes 0 0]]).all fun acts => here.shows acts == elsewhere.shows acts

/-- Whether the last of these acts is legal behind the others, which are. -/
def refuses (s : Setting) (acts : List Act) : Bool :=
  s.legal (s.course acts.dropLast) && !s.legal (s.course acts)
def box (f : Box → Box) (r : Reach) : Reach := { r with boxes := r.boxes.map (·.map f) }
#guard [
  -- 6b1d992 core/variant/array.cpp:915 and :123: the type of an array stays, and so does one that is read-only.
  [bump, answer 0 (.value (.int 0)) (box ({ · with ty := ints }))],
  [bump, answer 0 (.value (.int 0)) (becomes [.int 1])],
  [bump, answer 0 .failed frozen, .enter (.step none (.call "bump" [.handle 0])) (becomes [v 3 3])],
  [bump, answer 0 .failed frozen, .enter (.step none (.call "bump" [.handle 0])) (box ({ · with readOnly := false }))],
  -- §4.2.1b: it cannot reach what it let go of, nor hand in what is not there.
  [bump, answer 0 (.value (.int 0)) leaves, bump],
  [call "bump" [.handle 1]],
  -- §4.3.1.1b: one answer to each request, of the type of the task, and to no other number.
  [bump, wakes 0, wakes 0], [bump, answer 0 (.value (.bool true))], [bump, wakes 1], [wakes 0],
  -- §2.6.1a: arguments as the parameters take them.
  [call "bump"], [call "bump" [.int 1]], [call "give" [.handle 0]], [call "missing"],
  -- 32 bits in each part of a `Vector2i`.
  [bump, answer 0 (.value (.int 0)) (becomes [v 4294967296 0])]].all (refuses here)
-- §4.3.1.4: of six pending holds it takes one that is there, and does nothing else meanwhile.
#guard [keeps ++ [takes 6], keeps ++ [call "lend"], keeps ++ [answer 0 (.value (.int 0))], keeps ++ [.next 0 fun r => { r with holds := [.obj 0x8000000000000001] }]].all
  (refuses table)
-- It may make an array of its own, hold it, and put it where the type allows.
def another (r : Reach) : Reach := { r with holds := r.holds ++ [.handle 1], boxes := r.boxes ++ [some { ty := rows, items := .array #[v 8 8] }] }
#guard here.gives [bump, answer 0 (.value (.int 0)) another, call "bump" [.handle 1], wakes 1 1]
  ["! axis() [[1, 2]]", ". [[4, 2]] [[8, 8]]", "! axis() [[4, 2]] [[8, 8]]", ". [[4, 2]] [[8, 11]]"]

/-! ## Wrong rules, which these checks have to refuse

`rows[-1][await axis()] += 3` once more by hand, from the same operations, right and with one thing wrong. -/

inductive Slip where
  | none
  /-- The vector and its place are read before the wait. -/
  | all
  /-- -1 becomes a place before the wait, and the vector is read behind it. -/
  | place
  /-- The vector is read before the wait, and -1 becomes a place behind it. -/
  | vector
  /-- It waits once more than it has to. -/
  | twice
  /-- The task goes on when it is cancelled. -/
  | cancelled
  /-- The statement lets go of nothing when it is cancelled. -/
  | holds

def byHand (slip : Slip) (box : Value) : M Value := do
  let E : Env := ⟨p⟩
  let root : Root := .item box (-1)
  let wait : M Value := do
    if slip matches .twice then let _ ← waitFor (n 6) ⟨cls, id "axis"⟩ []
    waitFor (n 6) ⟨cls, id "axis"⟩ []
  let whole (inside : M Value → M Value) : M Value := inside do
    let _ ← keep box
    let before ← if slip matches .all | .place | .vector then some <$> E.fetch (n 2) vec true root else pure none
    let .int i ← (if slip matches .cancelled then tryCatch wait fun _ => pure (.int 0) else wait) | later "an index is an int"
    let (place, vector) ← match slip, before with
      | .all, some (place, vector) => pure (place, vector)
      | .place, some (place, _) => E.fetch (n 2) vec true place
      | .vector, some (_, vector) => do
        let (place, _) ← E.fetch (n 2) vec true root
        pure (place, vector)
      | _, _ => E.fetch (n 2) vec true root
    let old ← Inner.get [.index (n 5) i] vector
    let new ← operate (n 1) .add int int old (.int 3)
    E.store (n 2) (← Inner.set new [.index (n 5) i] vector) place
    return .unit
  layer (.node 0) none (.code "bump" (some .func)) none [box] (whole (if slip matches .holds then fun x => x else statement))

def slipped (slip : Slip) : Setting where
  form := fun steps w e => match e with
    | .step _ (.call "bump" [box]) => p.act steps (byHand slip box) { world := w, frame := { place := fun _ => .none } }
    | _ => .cut

/-- The courses of the first part in which a rule does not show what the clause says, or leaves another number of holds. -/
def noticed (slip : Slip) : List Nat :=
  (five.zipIdx.filter fun ((acts, want), _) => !((slipped slip).shows acts == want && (slipped slip).left acts == [1])).map (·.2 + 1)
-- By hand and right, it does what the rule does. Each mistake shows: what is read too early only where the array became longer
-- (2), and going on after the end only where the task is cancelled (5). That a hold is kept nobody sees here, only the count of
-- holds in the world tells it.
#guard noticed .none == []
#guard [Slip.all, .place, .vector, .twice, .cancelled, .holds].map noticed == [[2], [2], [2], [1, 2, 3, 4], [5], [1, 2, 3, 4, 5]]

-- §3.1.1.2c: the outside gives no path that is written otherwise.
#guard [("a/b", true), ("a//b", false), ("a::b", false)].all fun (s, ok) =>
  ({ files := [], names := [] } : Program).fits {} 9 (.builtin .nodePath) (.text .path s) == ok

end Meaning.Waits
