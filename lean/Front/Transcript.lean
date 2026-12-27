module

public import Front.Facts
public import Front.Wire
public import Std.Data.HashMap.Lemmas

public section

/-
What was asked and answered about a project, for tests. The bytes are by the rules
of Front.Wire.

`front-test` writes the transcripts of the sample projects (tests/front/projects),
whose answers are worked out by hand. The tests of C++ read the same projects from
their files, play the calls back, and give the same answers to the same questions.
The other way round, C++ writes what it answers about a project, and `front-check`
holds that to what Lean expects of it (`Transcript.wrong`).

The two sides number names, files and declarations differently, so a transcript
says what its numbers stand for. Whoever reads it for a project of its own puts its
numbers in their place.
-/

namespace Front
open Types

/-- What the numbers stand for. -/
structure Numbers where
  /-- Each name in the transcript. -/
  names : List (NameId × String)
  /-- By their `res://` path. The prelude has the empty one. -/
  files : List (UInt32 × String)
  /-- The declarations of each file, each one before those in it, in the order of
  the source. So the `i`-th of a file is the same one on both sides. -/
  decls : List (UInt32 × List DeclId)
  deriving Inhabited

abbrev Question := Fact ⊕ Item

@[expose, reducible] def Question.Ans : Question → Type
  | .inl f => f.Ans
  | .inr i => i.Ans

abbrev Answered := (q : Question) × q.Ans

/-- A call that works out an item, on the answers to all that it waits for. -/
structure Call where
  item : Item
  /-- What it asks, in order, with the answers. -/
  asked : List Answered
  /-- The first item that it asks for next, where that item waits for this one in
  turn. A call without it runs to its end. -/
  waits : Option Item

structure Transcript where
  numbers : Numbers
  /-- What each item is, worked out by its call or put in its place on a cycle. -/
  items   : List Answered
  calls   : List Call
  /-- Every item waits for the next one, and the last for the first. -/
  cycles  : List (List Item)
  /-- All the facts of the project, whether a call asks for them or not. A question
  that is not here has "nothing there" for an answer. Of a member that a class
  inherits, the one for the class that declares it is enough. -/
  facts   : List Answered

namespace Wire
open Codec

def numbers : Codec Numbers :=
  ((list (word.pair string)).pair ((list (word.pair string)).pair (list (word.pair (list declId))))).iso
    (fun (a, b, c) => ⟨a, b, c⟩) (fun x => (x.names, x.files, x.decls)) (fun _ => rfl)

def answerTo : (q : Question) → Codec q.Ans
  | .inl f => answer f
  | .inr i => result i

/-- The answer is `sized`, so that it can be compared as it stands. -/
def answered : Codec Answered := question.dependent fun q => sized (answerTo q)

def call : Codec Call :=
  (item.pair ((list answered).pair (option item))).iso
    (fun (a, b, c) => ⟨a, b, c⟩) (fun x => (x.item, x.asked, x.waits)) (fun _ => rfl)

def transcript : Codec Transcript :=
  (numbers.pair ((list answered).pair ((list call).pair ((list (list item)).pair (list answered))))).iso
    (fun (a, b, c, d, e) => ⟨a, b, c, d, e⟩) (fun x => (x.numbers, x.items, x.calls, x.cycles, x.facts))
    (fun _ => rfl)

end Wire

/-! ## The file of a transcript

Its first word is a hash of the language's words. With another list of them each number of
a name stands for another one, and nothing in the rest would say so. -/

/-- FNV-1a over the words, each with a line break (C++: transcript.cpp). -/
def wordsHash : UInt32 :=
  words.foldl (init := 0x811C9DC5) fun h w =>
    (w ++ "\n").foldl (init := h) fun h c => (h ^^^ c.val) * 0x01000193

def Transcript.toFile (t : Transcript) : ByteArray :=
  Wire.transcript.put t (Codec.word.put wordsHash .empty)

def Transcript.ofFile (bytes : ByteArray) : Except String Transcript :=
  match Codec.word.get bytes 0 with
  | .refused _ => .error "it is empty"
  | .ok hash next =>
    if hash ≠ wordsHash then
      .error "it was written with another list of the language's words, so its numbers stand for other names; write it again"
    else match Wire.transcript.get bytes next with
      | .refused place => .error s!"the bytes from {place} on are not what Front.Transcript writes"
      | .ok t next => if next = bytes.size then .ok t else .error s!"there is something after its end at {next}"

/-! ## The project that a transcript tells of -/

/-- The call for `i` may ask `q`. -/
def DeclView.inOrder (v : DeclView) (i : Item) : Question → Bool
  | .inl f => v.mayAskFact i f
  | .inr j => v.mayAsk i j

/-- `_0`, `_1`, ... have numbers from here on. A transcript does not list them:
that C++'s table of names gives back what it got is for a test of its own. -/
def positions : Nat := 2 ^ 31

/-- Names that Lean asks for and the transcript does not have get numbers from here on,
by their hash. -/
def unlisted : Nat := 2 ^ 30

namespace Transcript
variable (t : Transcript)

abbrev Table := Std.HashMap ByteArray ByteArray

def table (answers : List Answered) : Table :=
  .ofList (answers.map fun ⟨q, a⟩ => (Wire.question.encode q, (Wire.answerTo q).encode a))

/-- The answer about the member `n` of the class `c`, or else of the nearest above it. -/
def memberFrom (facts : Table) (n : NameId) : Nat → ClassRef → Option (ClassRef × ByteArray)
  | 0, _ => none
  | k + 1, c =>
    match facts[Wire.question.encode (.inl (.hostMember (.cls c) n))]? with
    | some b => some (c, b)
    | none =>
      match (facts[Wire.question.encode (.inl (.hostClass c))]?.bind (Wire.answer (.hostClass c)).decode).getD none with
      | some { base := some b, .. } => memberFrom facts n k b
      | _ => none

def view (facts items : Table) (names : Std.HashMap String NameId) (texts : Std.HashMap NameId String) : DeclView where
  fact
    | .name s => names[s]?.getD <| match s.toList with
      | '_' :: cs => if cs.all Char.isDigit then .ofNat (positions + Nat.ofDigitChars 10 cs 0) else other s
      | _ => other s
    | .text n => texts[n]?.getD (if positions ≤ n.toNat then s!"_{n.toNat - positions}" else "")
    | .hostMember (.cls c) n =>
      ((memberFrom facts n 64 c).bind fun (c, b) => (Wire.answer (.hostMember (.cls c) n)).decode b).getD default
    | f => (facts[Wire.question.encode (.inl f)]?.bind (Wire.answer f).decode).getD default
  item i := (items[Wire.question.encode (.inr i)]?.bind (Wire.result i).decode).getD default
where
  other (s : String) : NameId := .ofNat (unlisted + (hash s).toNat % 2 ^ 29)

def project : DeclView :=
  view (table t.facts) (table t.items) (.ofList (t.numbers.names.map fun (n, s) => (s, n))) (.ofList t.numbers.names)

def seen : Seen where
  decls := t.facts.filterMap fun | ⟨.inl (.decl d), _⟩ => some d | _ => none
  outer := t.facts.filterMap fun | ⟨.inl (.members d), _⟩ => some d | _ => none
  named := t.facts.filterMap fun | ⟨.inl (.named d n), _⟩ => some (d, n) | _ => none
  globals := t.facts.filterMap fun | ⟨.inl (.global n), _⟩ => some n | _ => none
  hosts := t.facts.filterMap fun | ⟨.inl (.hostClass c), _⟩ => some c | _ => none
  members := t.facts.filterMap fun | ⟨.inl (.hostMember h n), _⟩ => some (h, n) | _ => none
  resources := t.facts.filterMap fun | ⟨.inl (.resource w p), _⟩ => some (w, p) | _ => none

/-- What C++ has done wrong: facts that break `FactsOk`, questions out of order, and
answers in a call that are not those of the project. -/
def wrong : List Wrong :=
  let v := t.project
  let order := t.calls.flatMap fun c =>
    let asked := c.asked.map (·.1) ++ (c.waits.map .inr).toList
    Wrong.among s!"asked by {reprStr c.item}" asked (v.inOrder c.item)
  let facts := table t.facts
  let items := table t.items
  let answers := t.calls.flatMap fun c =>
    let other := c.asked.filter fun ⟨q, a⟩ =>
      let bytes := Wire.question.encode q
      (facts[bytes]?.or items[bytes]?).any (· != (Wire.answerTo q).encode a)
    Wrong.among s!"answered to {reprStr c.item}" (other.map (·.1)) fun _ => false
  v.wrongFacts t.seen ++ v.wrongNames ++ order ++ answers

end Transcript
end Front
