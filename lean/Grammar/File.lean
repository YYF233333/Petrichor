/-
A whole file: spec 01 §1.4.1, `file` and items 1b to 1d. `Grammar.read` is the syntax of
the language: from the bytes of a file to its tree, or to why there is none.
-/
module

public import Grammar.Members

public section

namespace Grammar
open Syntax SyntaxKinds
open Types (NameId)

/-- [1.4.1.1b] At the begin of a file they belong to its class. -/
def ofFile : List String := ["tool", "icon", "static_unload", "parent", "owner"]

/-- [1.4.1.1c] Whether an `@abstract` before this belongs to a method or an inner class. Texts, regions, groups and
`@warning_ignore` can stand before that one. -/
def takesAbstract (deeper : Deeper) : Read Bool := do
  let _ ← many do
    match ← next, ← ahead 0 with
    | .literal (.string _), _ =>
      take
      nextLine
      return some ()
    | .sign "@", .word name =>
      if name != "warning_ignore" && !regions.contains name && !exportGroups.contains name then return none
      let _ ← annotation deeper
      nextLine
      return some ()
    | _, _ => return none
  let _ ← takes (.word "pub")
  if ← isNext (.word "class") then return true
  let _ ← takes (.word "static")
  let _ ← takes (.word "async")
  isNext (.word "func")

/-- [1.4.1] `annotation | note` before the head of a file. The first annotation of a member ends
them, which a `@warning_ignore` is unless `ignores` ([1.4.1.1d]). With each its name, if it has one. -/
def beforeHead (deeper : Deeper) (ignores : Bool) : Read (Option (String × Item)) := do
  let left ← get
  match ← next, ← ahead 0 with
  | .sign "@", .word name =>
    if !ofFile.contains name && !regions.contains name && name != "abstract" && !(ignores && name == "warning_ignore") then
      return none
    let (_, note) ← annotation deeper
    if regions.contains name && !(← atLine) then refuse "1.4.1.1e" "a line break has to follow"
    nextLine
    let behind ← get
    if name == "abstract" && (← takesAbstract deeper) then
      -- The declaration reads its own annotations. A text can stand before it here only.
      set (if behind.here.token matches .literal (.string _) then { behind with owed := [name] } else left)
      return if behind.here.token matches .literal (.string _) then some (name, .annotation note) else none
    set { behind with ofHead := left.index :: behind.ofHead }
    return some (name, .annotation note)
  | .literal (.string _), _ =>
    let text ← placed do take; return .comment
    if !(← atLine) then refuse "1.4.1.2a" "a line break has to follow"
    nextLine
    return some ("", text)
  | _, _ => return none

/-- [1.4.1] `file`. Its first line stands at the margin ([1.2.2a]). -/
def file (deeper : Deeper) : Read (List Item) := do
  if (← get).here.token == .end_ then return []
  nextLine
  -- [1.4.1.1d] A `@warning_ignore` belongs to the head if a part of the head or the end stands behind it.
  either
    (do
      let front ← many (beforeHead deeper true)
      if front.any (·.1 == "warning_ignore") &&
          ![.word "class_name", .word "extends", .word "implements", .end_].contains (← get).here.token then
        refuse "1.4.1.1d" "a part of the head is missing"
      rest (front.map (·.2)))
    (do rest ((← many (beforeHead deeper false)).map (·.2)))
where
  rest (front : List Item) : Read (List Item) := do
    let line ← if ← atLine then pure [] else members deeper true false
    return front ++ line ++ (← linesAt 0 (members deeper true false))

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
      members := fun one => inside (members deeper false one) }

/-- The names of a file, each once, by where they first stand, and their numbers. -/
def namesOf (words : List Word) : Array String × Std.HashMap String NameId :=
  words.foldl (init := (#[], {})) fun (names, numbers) word => match word.token with
    | .word text => if numbers.contains text then (names, numbers)
        else (names.push text, numbers.insert text names.size.toUInt32)
    | _ => (names, numbers)

/-- What a source is: its tree, its words, and its names, each once, by where they first stand. -/
structure Source where
  root : Root
  words : Array Word
  names : Array String
  /-- The first word of each node and the one behind its last, by the node's number. -/
  firsts : Array UInt32
  stops : Array UInt32
  /-- Every annotation, in the order of the file, also one that the tree has no place for. -/
  notes : List Annotation
  /-- The first word of each that is about the class of the file. Others in front of it are about what follows. -/
  ofHead : List UInt32

/-- What the words `found` are, with the numbers that `numbers` has for their names. -/
def sourceOf (found : Words) (names : Array String) (numbers : Std.HashMap String NameId) : Except Refusal Source := do
  let { words, last, refusal } := found
  let (here, behind) := match words with
    | [] => (last, [])
    | first :: more => (first, more ++ [last])
  let size := words.length + 1
  match file (levels 256) { names := numbers, size } { here, behind }, refusal with
  | .error first, some second => throw (if first.place < second.place then first else second)
  | .error first, none => throw first
  | .ok _, some second => throw second
  | .ok (items, left), none =>
    return { root := .file ⟨0, 0, size.toUInt32, false⟩ items, words := (words ++ [last]).toArray, names, firsts := left.firsts.reverse.toArray
             -- Every number is one of the nodes, so none is out of bounds.
             stops := left.stops.foldl (fun all (id, stop) => all.setIfInBounds id.toNat stop) (.replicate left.firsts.length size.toUInt32)
             notes := left.notes.reverse, ofHead := left.ofHead }

/-- The syntax of the language. A source that is none is refused at the first word up to which no
source can begin. In the tree a name has the number of its place in `Source.names`. -/
def read (bytes : ByteArray) : Except Refusal Source :=
  let found := wordsOf bytes
  let (names, numbers) := namesOf found.words
  sourceOf found names numbers

/-- The same, with the number that `number` has for each name, as for a project of several files. -/
def readNamed (number : String → NameId) (bytes : ByteArray) : Except Refusal Source :=
  let found := wordsOf bytes
  let names := (namesOf found.words).1
  sourceOf found names (names.foldl (fun all name => all.insert name (number name)) {})

end Grammar
