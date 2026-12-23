/-
A whole file: spec 01 §1.4.1, `file` and items 1b to 1d. `Grammar.read` is the syntax of
the language: from the bytes of a file to its tree, or to why there is none.
-/
import Grammar.Members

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
def beforeHead (deeper : Deeper) : Read (Option Item) := do
  let left ← get
  match ← next, ← ahead 0 with
  | .sign "@", .word name =>
    if !ofFile.contains name && !regions.contains name && name != "abstract" then return none
    let (_, note) ← annotation deeper
    if regions.contains name && !(← atLine) then refuse "1.4.1.1e" "a line break has to follow"
    nextLine
    let behind ← get
    if name == "abstract" && (← takesAbstract) then
      set left
      return none
    set behind
    return some (.annotation note)
  | .literal (.string _), _ =>
    let text ← placed do take; return .comment
    if !(← atLine) then refuse "1.4.1.2a" "a line break has to follow"
    nextLine
    return some text
  | _, _ => return none

/-- [1.4.1] `file`. Its first line stands at the margin ([1.2.2a]). -/
def file (deeper : Deeper) : Read (List Item) := do
  if (← get).here.token == .end_ then return []
  nextLine
  let front ← many (beforeHead deeper)
  let line ← if ← atLine then pure [] else members deeper true
  return front ++ line ++ (← linesAt 0 (members deeper true))

/-- [1.1.5] What can be read with so many levels left. -/
def levels : Nat → Deeper
  | 0 => .none
  | n + 1 =>
    let deeper := levels n
    { left := n + 1
      expr := fun rank => inside (expr deeper rank)
      type := inside (type deeper)
      pattern := inside (pattern deeper)
      statements := fun inBlock => inside (statements deeper inBlock)
      members := inside (members deeper false) }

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

/-- The syntax of the language. A source that is none is refused at the first word up to which no
source can begin. -/
def read (bytes : ByteArray) : Except Refusal Source := do
  let { words, last, refusal } := wordsOf bytes
  let (names, numbers) := namesOf words
  let (here, behind) := match words with
    | [] => (last, [])
    | first :: more => (first, more ++ [last])
  let size := words.length + 1
  match file (levels 256) { names := numbers, size } { here, behind }, refusal with
  | .error first, some second => throw (if first.place < second.place then first else second)
  | .error first, none => throw first
  | .ok _, some second => throw second
  | .ok (items, _), none =>
    return { root := .file ⟨0, 0, size.toUInt32, false⟩ items, words := (words ++ [last]).toArray, names }

end Grammar
