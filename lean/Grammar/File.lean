/-
A whole file: spec 01 §1.4.1, `file` and items 1b to 1d. `Grammar.read` is the syntax of
the language: from the bytes of a file to its tree, or to why there is none.
-/
import Grammar.Members
import Front.Tree

namespace Grammar
open Syntax SyntaxKinds
open Types (NameId)

/-- [1.4.1.1b] At the begin of a file they belong to its class. -/
def ofFile : List String := ["tool", "icon", "static_unload", "parent", "owner"]

/-- [1.4.1.1c] Whether an `@abstract` before this belongs to it: a method or an inner class. -/
def takesAbstract : Read Bool := do
  let _ ← takes (.word "pub")
  if ← isNext (.word "class") then return true
  let _ ← takes (.word "static")
  let _ ← takes (.word "async")
  isNext (.word "func")

/-- [1.4.1] `annotation | note` before the head of a file. The first annotation of a member ends
them ([1.4.1.1d]). -/
def beforeHead (deeper : Deeper) : Read (Option Piece) := do
  let left ← get
  let first := left.index
  match ← next, ← ahead 0 with
  | .sign "@", .word name =>
    if !ofFile.contains name && !regions.contains name && name != "abstract" then return none
    let (_, note) ← annotation deeper
    if regions.contains name && !(← atLine) then refuse "1.4.1.1e" "a line break follows the directive"
    nextLine
    if name == "abstract" then
      let behind ← get
      if ← takesAbstract then
        set left
        return none
      set behind
    return some ⟨first, .note, .annotation note⟩
  | .literal (.string _), _ =>
    let item ← placed do take; return .comment
    if !(← atLine) then refuse "1.4.1.2a" "a line break follows the text"
    nextLine
    return some ⟨first, .note, item⟩
  | _, _ => return none

/-- [1.4.1] `file`. Its first line stands at the margin ([1.2.2a]). -/
def file (deeper : Deeper) : Read (List Item) := do
  if (← get).here.token == .end_ then return []
  nextLine
  let front ← many (beforeHead deeper)
  let line ← if ← atLine then pure [] else members deeper
  let more ← linesAt 0 (members deeper)
  inPlace true [] (front ++ line ++ more)

/-- [1.1.5] What can be read with so many levels left. -/
def levels : Nat → Deeper
  | 0 => .none
  | n + 1 =>
    let deeper := levels n
    { expr := expr deeper
      type := type deeper
      pattern := pattern deeper
      statements := statements deeper
      members := members deeper }

/-- [1.3.2c] A `9223372036854775808` that is not the operand of a `-`. -/
def strayLimit (root : Raw) : Option UInt32 :=
  root.nodes.findSome? fun node =>
    if node.data matches .unary .negate then none
    else (node.parts.find? (·.data matches .value .twoTo63)).map (·.loc.first)

/-- The names of a file, each once, by where they first stand, and their numbers. -/
def namesOf (words : List Word) : Array String × Std.HashMap String NameId :=
  words.foldl (init := (#[], {})) fun (names, numbers) word => match word.token with
    | .word text => if numbers.contains text then (names, numbers)
        else (names.push text, numbers.insert text names.size.toUInt32)
    | _ => (names, numbers)

/-- What a source is: its tree, its words and its names, by their numbers in the tree. -/
structure Source where
  root : Root
  words : Array Word
  names : Array String

/-- The syntax of the language. -/
def read (bytes : ByteArray) : Except Refusal Source := do
  let (words, last) ← wordsOf bytes
  let (names, numbers) := namesOf words
  let all := (words ++ [last]).toArray
  let (here, behind) := match words with
    | [] => (last, [])
    | first :: more => (first, more ++ [last])
  let (items, _) ← file (levels 256) { names := numbers, words := all } { here, behind }
  let root := Root.file ⟨0, 0, all.size.toUInt32, false⟩ items
  match strayLimit root.raw with
  | some index => match all[index.toNat]? with
    | some word => throw ⟨word.place, "1.3.2c", "more than 2^63 - 1"⟩
    | none => throw ⟨last.place, "1.3.2c", "more than 2^63 - 1"⟩
  | none => return { root, words := all, names }

end Grammar
