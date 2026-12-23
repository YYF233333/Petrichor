/-
How the productions of spec 01 §1.4 to §1.6 read the words of a file.

`Read α` takes words off the front and gives what they are, or refuses the source.
What stands around the place decides which line breaks count (§1.1 item 3, §1.2),
so it is an input: `Around`. The rest are the words of every grammar: one after
another, separated by commas, in brackets, this or else that.
-/
import Grammar.Lines
import Std.Data.HashMap

namespace Grammar
open Syntax SyntaxKinds
open Types (NameId)

/-- What stands around a place. -/
structure Around where
  /-- The last thing opened is a bracket, so a line break is a blank ([1.1.3a]). -/
  inBrackets : Bool := false
  /-- A bracket is open around the lambda whose body this is, so a comma or a closing
  bracket ends the body ([1.2.4a], [1.2.4c]). -/
  enclosed : Bool := false
  /-- How far in the line stands that the statement or the member began with. A block
  in it stands deeper ([1.2.2b1], [1.2.4b]). -/
  width : Nat := 0
  /-- An `if` of the same line, around this place, could take an `else` in the next
  one, if this one ends here ([1.2.3b]). -/
  openIf : Bool := false
  /-- Every name of the file with its number. -/
  names : Std.HashMap String NameId
  /-- All words of the file. -/
  words : Array Word

/-- What is left to read. -/
structure Left where
  /-- The next word. -/
  here : Word
  behind : List Word
  /-- How many words stand before it. -/
  index : UInt32 := 0
  /-- What the first line that stands deeper began with ([1.2.1]). -/
  tabs : Option Bool := none
  /-- Nothing was read since a block ended. -/
  afterBlock : Bool := false

abbrev Read := ReaderT Around (StateT Left (Except Refusal))

/-! ## Words -/

def refuse {α : Type} (clause what : String) : Read α := do
  throw ⟨(← get).here.place, clause, what⟩

/-- Refuses the word of a number. -/
def refuseAt {α : Type} (index : UInt32) (clause what : String) : Read α := do
  match (← read).words[index.toNat]? with
  | some word => throw ⟨word.place, clause, what⟩
  | none => refuse clause what

/-- [1.2.2b] Whether the next word begins a line that counts. -/
def atLine : Read Bool := do
  return !(← read).inBrackets && (← get).here.start.isSome

/-- The next word, or `newline` where the line ends before it. -/
def next : Read Token := do
  if ← atLine then return .newline else return (← get).here.token

/-- The word that stands `n + 1` behind the next one, in the same line. -/
def ahead (n : Nat) : Read Token := do
  let left ← get
  let between := left.here :: left.behind.take (n + 1)
  if !(← read).inBrackets && between.any (·.start.isSome) then return .newline
  match left.behind[n]? with
  | some word => return word.token
  | none => return .end_

/-- Goes behind the next word. -/
def take : Read Unit := do
  let left ← get
  if ← atLine then refuse "1.4" "the line ends too early"
  match left.behind with
  | word :: behind =>
    set { left with here := word, behind, index := left.index + 1, afterBlock := false }
  | [] => refuse "1.4" "the file ends too early"

def isNext (token : Token) : Read Bool := return (← next) == token

/-- Takes the word if it is the next one, and says whether it was. -/
def takes (token : Token) : Read Bool := do
  if ← isNext token then take; return true else return false

/-- What the chapter writes between quotes, a word or a sign. -/
def written (text : String) : Token :=
  if signs.contains text then .sign text else .word text

def need (text : String) : Read Unit := do
  if !(← takes (written text)) then refuse "1.4" s!"`{text}` is missing"

def nameId (text : String) : Read NameId := do
  match (← read).names[text]? with
  | some id => return id
  | none => refuse "1.3.1" "a name without a number"

/-! ## Places

A node of the tree says which words it is made of. Its `id` is left 0: how the
nodes are numbered says nothing about the source. -/

/-- What `part` reads, with its place. -/
def placed {α : Type} (part : Read (Loc → α)) : Read α := do
  let first := (← get).index
  let make ← part
  return make ⟨0, first, (← get).index, false⟩

/-- The place from a word on up to here. -/
def since (first : UInt32) : Read Loc := return ⟨0, first, (← get).index, false⟩

/-! ## Names -/

/-- [1.3.1a], [1.3.1b] -/
def Token.identifier? : Token → Option String
  | .word text => if reserved.contains text then none else some text
  | _ => none

/-- [1.4.1] `member_name`, and the parts of a node's path: reserved words too ([1.3.1b]). -/
def Token.memberName? : Token → Option String
  | .word text => some text
  | _ => none

def ident (which : Token → Option String) : Read Ident := do
  match which (← next) with
  | some text =>
    let name := ⟨← nameId text, (← get).index⟩
    take
    return name
  | none => refuse "1.3.1b" "a name is missing"

def identifier : Read Ident := ident Token.identifier?

/-- [1.3.1c1] A name that is declared and that code can then use by itself. -/
def declared : Read Ident := do
  if ← isNext (.word "None") then refuse "1.3.1c1" "`None` cannot be declared"
  identifier

/-! ## One after another -/

/-- From `start` on, `step` after `step` as long as there is one. Each takes a word at
least, so there are no more of them than words. -/
def repeated {σ : Type} (start : σ) (step : σ → Read (Option σ)) : Read σ := do
  go ((← read).words.size + 1) start
where
  go : Nat → σ → Read σ
    | 0, _ => refuse "1.4" "something is read without end"
    | n + 1, state => do
      match ← step state with
      | some state => go n state
      | none => return state

/-- As many as `item` gives. -/
def many {α : Type} (item : Read (Option α)) : Read (List α) := do
  let found ← repeated [] fun found => do return (← item).map (· :: found)
  return found.reverse

/-- `item { "," item }`, outside of brackets. -/
def separated {α : Type} (item : Read α) : Read (List α) := do
  let first ← item
  return first :: (← many do if ← takes (.sign ",") then return some (← item) else return none)

/-- What `inner` reads between two brackets, over any line breaks ([1.1.3a]). -/
def brackets {α : Type} (first last : String) (inner : Read α) : Read α := do
  need first
  withReader ({ · with inBrackets := true }) do
    let value ← inner
    need last
    return value

/-- [1.4] A list in brackets, which can end in a comma, and whether it does. -/
def listed {α : Type} (first last : String) (item : Read α) : Read (List α × Bool) :=
  brackets first last do
    if ← isNext (.sign last) then return ([], false)
    let one ← item
    let more ← many do
      if (← isNext (.sign ",")) && (← ahead 0) != .sign last then take; return some (← item)
      else return none
    return (one :: more, ← takes (.sign ","))

def list {α : Type} (first last : String) (item : Read α) : Read (List α) := do
  return (← listed first last item).1

/-- A list with an item at least. -/
def list1 {α : Type} (first last : String) (item : Read α) : Read (List α) := do
  match ← list first last item with
  | [] => refuse "1.4" "the brackets are empty"
  | items => return items

def optional {α : Type} (there : Read Bool) (item : Read α) : Read (Option α) := do
  if ← there then return some (← item) else return none

/-- What `one` reads, or what `other` does where `one` refuses the words. If both do,
the one that came further says why. -/
def either {α : Type} (one other : Read α) : Read α := fun around left =>
  match one around left with
  | .ok found => .ok found
  | .error first => match other around left with
    | .ok found => .ok found
    | .error second => .error (if first.place > second.place then first else second)

/-- What `one` reads, or nothing where it refuses the words. -/
def attempt {α : Type} (one : Read α) : Read (Option α) := fun around left =>
  match one around left with
  | .ok (found, left) => .ok (some found, left)
  | .error _ => .ok (none, left)

/-! ## One level further in -/

/-- [1.4.1.1a] What an item is for the head of its class. -/
inductive Standing where
  | className | extends_ | implements
  /-- A text or a region of ignored warnings, which can stand between the others. -/
  | note
  | member
  deriving DecidableEq

/-- An item of a class or a file, and the number of its first word. -/
structure Piece where
  first : UInt32
  standing : Standing
  item : Item

/-- [1.1.5] What can be read inside of itself: each of these is one level deeper than
what asks for it. -/
structure Deeper where
  /-- An expression whose operators all bind tighter than this rank (Grammar.Ranks). -/
  expr : (rank : Nat) → Read Expr
  type : Read TypeExpr
  pattern : Read Pattern
  /-- The statements in a line of a block, or behind a `:`. -/
  statements : (inBlock : Bool) → Read (List Stmt)
  /-- The members in a line of an inner class. -/
  members : Read (List Piece)

/-- [1.1.5] -/
def Deeper.none : Deeper :=
  let over {α : Type} : Read α := refuse "1.1.5" "more than 256 levels"
  ⟨fun _ => over, over, over, fun _ => over, over⟩

end Grammar
