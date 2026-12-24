/-
The command behind tests/cases/entry.py: puts programs through `entry` and runs the cases of those that it accepts.

    lake env lean --run Meaning/EntryMain.lean PROGRAMS

PROGRAMS has all programs one after the other: a line `project NAME`, and for each file a line `file SIZE PATH` or `reading SIZE PATH`
with that many bytes behind it and a line break. The first file has the cases with steps.

A program that is not accepted is cut: each member that has something `unsettled` or refused in it goes, and `entry` is asked again, until
nothing is left to take out. What remains is a program of its own, whose cases run where their functions are still there. So the
functions and the verifier are tried on more than the few files in which every form has a rule, and a refusal of one member does not hide
that of another. Each line that is written is JSON.
-/
import Meaning.Cases
import Meaning.Entry

namespace Meaning.EntryMain
open Lean (Json toJson)

/-- The programs of the file. -/
partial def projects (bytes : ByteArray) : List (String × List Text) :=
  go 0 []
where
  line (at_ : Nat) : String × Nat :=
    let stop := (bytes.findIdx? (· == 10) at_).getD bytes.size
    ((String.fromUTF8? (bytes.extract at_ stop)).getD "", stop + 1)
  go (at_ : Nat) (found : List (String × List Text)) : List (String × List Text) :=
    if bytes.size ≤ at_ then found.reverse.map fun (n, fs) => (n, fs.reverse) else
    let (l, next) := line at_
    match l.splitOn " ", found with
    | "project" :: name, _ => go next ((" ".intercalate name, []) :: found)
    | kind :: size :: path, (n, fs) :: rest =>
      let path := " ".intercalate path
      let size := size.toNat!
      let part := bytes.extract next (next + size)
      let fs := if kind == "file" then { path, bytes := part : Text } :: fs
        else fs.map fun f => if f.path == path then { f with reading := String.fromUTF8? part } else f
      go (next + size + 1) ((n, fs) :: rest)
    | _, _ => found.reverse

def Spot.json (s : Spot) : Json := toJson [toJson s.what, toJson s.file, toJson s.byte, toJson s.stop]

def told : Verdict → List (String × Json)
  | .accepted _ => [("says", "accepted")]
  | .illegal why => [("says", "illegal"), ("why", toJson (why.map Spot.json))]
  | .unsettled forms => [("says", "unsettled"), ("why", toJson (forms.map Spot.json))]
  | .misread why file lines => [("says", "misread"), ("why", why), ("file", file), ("lines", toJson lines)]
  | .rejected why => [("says", "rejected"), ("why", toJson (why.map Spot.json))]

/-! ## Cutting -/

/-- The members of a class, with those of its inner classes that stand alone, by the bytes that they take. The innermost comes last. -/
partial def ranges (o : Opened) : List (Nat × Nat) :=
  members (Judge.rootItems o.source.root)
where
  members (items : List Syntax.Item) : List (Nat × Nat) := items.flatMap fun i =>
    let id := Judge.declared.itemId i
    let range := do
      let first ← o.source.words[(← o.source.firsts[id.toNat]?).toNat]?
      let last ← o.source.words[(← o.source.stops[id.toNat]?).toNat - 1]?
      return (first.place, last.stop)
    range.toList ++ match i with
      | .class_ _ _ _ _ _ _ _ (.block _ items) => members items
      | _ => []

/-- The file without the members that have one of these bytes, and how many went. Every other byte stands where it stood. -/
def without (f : Text) (at_ : List Nat) : Text × Nat :=
  match Grammar.read f.bytes with
  | .error _ => (f, 0)
  | .ok s =>
    let all := ranges ⟨f, s⟩
    let gone := (at_.filterMap fun b => (all.filter fun (first, stop) => first ≤ b && b < stop).getLast?).eraseDups
    -- §1.2.2b: a `;` behind it separates it from nothing any more.
    let gone := gone.map fun (first, stop) => (first, stop + ((f.bytes.extract stop f.bytes.size).toList.takeWhile fun b => b == 59 || b == 32).length)
    let bytes := gone.foldl (init := f.bytes) fun bytes (first, stop) =>
      (List.range (stop - first)).foldl (init := bytes) fun bytes i => if bytes.get! (first + i) == 10 then bytes else bytes.set! (first + i) 32
    ({ f with bytes }, gone.length)

/-- How many functions a program has. -/
def functions (fs : List Text) : Nat :=
  (fs.map fun f => match Grammar.read f.bytes with
    | .ok s => count (Judge.rootItems s.root)
    | .error _ => 0).sum
where
  count (items : List Syntax.Item) : Nat := (items.filter (· matches .func ..)).length   -- Those of inner classes go with these.

/-- What is left of a program when nothing in it is without an answer, what `entry` says of that, and what was refused on the way. -/
def cut (fs : List Text) : Nat → List Spot → List Text × Verdict × List Spot
  | 0, refused => (fs, entry fs, refused)
  | n + 1, refused =>
    let go (spots refused : List Spot) :=
      let next := fs.zipIdx.map fun (f, i) => without f ((spots.filter fun (s : Spot) => s.file == i).map Spot.byte)
      if next.all (·.2 == 0) then (fs, entry fs, refused) else cut (next.map (·.1)) n refused
    match entry fs with
    | .unsettled forms => go forms refused
    | .illegal why | .rejected why => go why (refused ++ why)
    | v => (fs, v, refused)

/-! ## Running -/

/-- The byte of the first file at which the place of an error begins. -/
def byteOf (p : Program) (o : Opened) (loc : CoreK.Loc) : Option Nat := do
  let file ← p.files.head?
  let .code piece role spot := loc | none
  let root ← match role with
    | some .func => (file.classes.flatMap (·.funcs)).findSome? fun f => if f.piece == piece then some f.root else none
    | some .init => (file.classes.flatMap (fun c => c.vars ++ c.statics ++ c.consts) ++ file.structs.flatMap (·.fields)).findSome? fun v =>
        if v.piece == piece then v.init.map (·.1) else none
    | _ => none
  let id := match spot with | .node id | .name id | .operator id _ => id
  return (o.bytes (root + id)).1

def cases (p : Program) (f : Text) : List Json :=
  match Grammar.read f.bytes, String.fromUTF8? f.bytes with
  | .ok s, some text =>
    let at_ (loc : CoreK.Loc) (piece : String) : Bool := match byteOf p ⟨f, s⟩ loc, Cases.find text piece with
      | some b, some (first, stop) => first ≤ b && b < stop
      | _, _ => false
    let quote (loc : CoreK.Loc) : String := match byteOf p ⟨f, s⟩ loc with
      | some b => s!"byte {b}, line {(Reading.Lines.of f.bytes s).lineOf b}"
      | none => reprStr loc
    (Cases.cases text).filterMap fun c =>
      if c.steps.all (·.seen.isEmpty) then none else some (Json.mkObj ([("line", toJson c.line), ("title", toJson s!"{c.rules}: {c.title}")] ++
        match c.run p false at_ quote with
        | .same => [("gave", "same")]
        | .differs want got => [("gave", "different"), ("want", toJson want), ("got", toJson got)]
        | .notRun why => [("gave", "not run"), ("why", toJson why)]))
  | _, _ => []

def answer (name : String) (fs : List Text) : Json :=
  let whole := entry fs
  let ran (v : Verdict) (fs : List Text) := match v, fs with
    | .accepted p, f :: _ => [("cases", toJson (cases p f))]
    | _, _ => []
  -- The lines that a reading names are those of the whole file.
  let rest := if whole matches .accepted _ || fs.any (·.reading.isSome) then [] else
    let (left, v, refused) := cut fs 40 []
    [("cut", Json.mkObj (told v ++ ran v left ++ [("functions", toJson (functions left)), ("refused", toJson (refused.map Spot.json)),
      ("left", toJson (left.map fun f => (String.fromUTF8? f.bytes).getD ""))]))]
  Json.mkObj ([("name", toJson name), ("functions", toJson (functions fs)), ("reading", toJson (fs.any (·.reading.isSome))),
    ("reads", toJson (fs.all fun f => (Grammar.read f.bytes) matches .ok _))] ++ told whole ++ ran whole fs ++ rest)

end Meaning.EntryMain

open Meaning EntryMain in
def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "EntryMain.lean PROGRAMS"; return 2
  let out ← IO.getStdout
  for (name, fs) in projects (← IO.FS.readBinFile path) do
    out.putStrLn (answer name fs).compress
    out.flush
  return 0
