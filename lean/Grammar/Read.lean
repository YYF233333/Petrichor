/-
How the productions of spec 01 §1.4 to §1.6 read the words of a file.

`Read α` takes words off the front and gives what they are, or refuses the source.
What stands around the place decides which line breaks count (§1.1 item 3, §1.2),
so it is an input: `Around`. The rest are the words of every grammar: one after
another, separated by commas, in brackets, this or else that.
-/
module

public import Grammar.Lines
public import Std.Data.HashMap

public section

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
  /-- The number of the word behind the `-` that stands directly before this place ([1.3.2c]). -/
  minus : Option UInt32 := none
  /-- Every name of the file with its number. -/
  names : Std.HashMap String NameId
  /-- How many words the file has. -/
  size : Nat

/-- [1.4.1.1a] What the order of a class's head depends on. -/
inductive Had where
  | className | extends_ | implements | member
  deriving DecidableEq

/-- What is left to read, and what later places depend on. -/
structure Left where
  /-- The next word. -/
  here : Word
  behind : List Word
  /-- The byte behind the last word. -/
  last : Nat := 0
  /-- How many words stand before the next one. -/
  index : UInt32 := 0
  /-- Whether the first line that stands deeper began with tabs ([1.2.1]). -/
  tabs : Option Bool := none
  /-- Nothing was read since a block ended ([1.2.4f]). -/
  afterBlock : Bool := false
  /-- The annotations that stand before here, while what they are about does not yet ([1.4.1.1e]). -/
  owed : List String := []
  /-- What the class around has had so far. -/
  had : List Had := []
  /-- The accessors of the variable that is being read, `true` for a `set` ([2.2.4]). -/
  accessors : List Bool := []
  /-- How many levels there are below what is being read, as far as it is read ([1.1.5]). -/
  height : Nat := 0
  /-- The first word of each node so far, the last one first, and how many there are. The file is the first. -/
  firsts : List UInt32 := [0]
  nodes : UInt32 := 1
  /-- The number of each node that is read, with the word behind its last one. -/
  stops : List (UInt32 × UInt32) := []
  /-- The annotations so far, the last one first. -/
  notes : List Annotation := []
  /-- The first word of each that is about the class of the file ([1.4.1.1b] to [1.4.1.1d]). -/
  ofHead : List UInt32 := []

abbrev Read := ReaderT Around (StateT Left (Except Refusal))

/-! ## Words -/

/-- [1.2.2b] Whether the next word begins a line that counts. -/
def atLine : Read Bool := do
  return !(← read).inBrackets && (← get).here.start.isSome

/-- Refuses the next word. The end of a line is a word, too, and stands behind the last one of
the line; a block ends with the last of its lines. So a refusal stands at the first word up to
which no source can begin. -/
def refuse {α : Type} (clause what : String) : Read α := do
  let left ← get
  throw ⟨if ← atLine then left.last else left.here.place, clause, what⟩

/-- Refuses how far in the next line stands. -/
def refuseLine {α : Type} (clause what : String) : Read α := do
  throw ⟨(← get).here.place, clause, what⟩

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
    set { left with here := word, behind, last := left.here.stop, index := left.index + 1, afterBlock := false }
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

A node of the tree says which words it is made of, and has a number of its own. Members and
statements that stand behind one another have growing numbers. Else how the nodes are numbered
says nothing about the source. -/

/-- The number of a node that begins with the word `first`. -/
def numbered (first : UInt32) : Read UInt32 := do
  let left ← get
  set { left with firsts := first :: left.firsts, nodes := left.nodes + 1 }
  return left.nodes

/-- The place of the node `id` from the word `first` on up to here. -/
def ended (id first : UInt32) : Read Loc := do
  let left ← get
  set { left with stops := (id, left.index) :: left.stops }
  return ⟨id, first, left.index, false⟩

/-- What `part` reads, with its place. -/
def placed {α : Type} (part : Read (Loc → α)) : Read α := do
  let first := (← get).index
  let id ← numbered first
  let make ← part
  return make (← ended id first)

/-- The place from a word on up to here. -/
def since (first : UInt32) : Read Loc := do ended (← numbered first) first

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
  go ((← read).size + 1) start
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

/-- [1.4] A list in brackets, which can end in a comma, and whether it does. An item can depend
on those before it, the last of them first. `empty`: the list can be without any. -/
def listed {α : Type} (first last : String) (empty : Bool) (item : (before : List α) → Read α) :
    Read (List α × Bool) :=
  brackets first last do
    if ← isNext (.sign last) then
      if empty then return ([], false) else refuse "1.4" "the brackets are empty"
    let found ← repeated [← item []] fun found => do
      if !(← isNext (.sign ",")) || (← ahead 0) == .sign last then return none
      take
      return some ((← item found) :: found)
    return (found.reverse, ← takes (.sign ","))

def list {α : Type} (first last : String) (item : Read α) : Read (List α) := do
  return (← listed first last true fun _ => item).1

/-- A list with an item at least. -/
def list1 {α : Type} (first last : String) (item : Read α) : Read (List α) := do
  return (← listed first last false fun _ => item).1

def optional {α : Type} (there : Read Bool) (item : Read α) : Read (Option α) := do
  if ← there then return some (← item) else return none

/-- What `one` reads, or what `other` does where `one` refuses the words. Where both do, the
one that came further says why. -/
def either {α : Type} (one other : Read α) : Read α := fun around left =>
  match one around left with
  | .ok found => .ok found
  | .error first => match other around left with
    | .ok found => .ok found
    | .error second => .error (if first.place > second.place then first else second)

/-! ## One level further in -/

/-- [1.1.5] What can be read inside of itself, one level below what asks for it. -/
structure Deeper where
  /-- How many levels can stand below what asks for these. -/
  left : Nat
  /-- An expression whose operators all bind tighter than this rank (Grammar.Ranks). -/
  expr : (rank : Nat) → Read Expr
  type : Read TypeExpr
  pattern : Read Pattern
  /-- The statements in a line of a block, or behind a `:`. -/
  statements : (inBlock : Bool) → Read (List Stmt)
  /-- The members in a line of an inner class. `one`: the line is that of the class itself. -/
  members : (one : Bool) → Read (List Item)

/-- [1.1.5] -/
def Deeper.none : Deeper :=
  let over {α : Type} : Read α := refuse "1.1.5a" "more than 256 levels"
  ⟨0, fun _ => over, over, over, fun _ => over, fun _ => over⟩

/-- [1.1.5a] What `part` reads stands a level below what asks for it. -/
def inside {α : Type} (part : Read α) : Read α := do
  let before := (← get).height
  modify ({ · with height := 0 })
  let found ← part
  modify fun left => { left with height := max before (left.height + 1) }
  return found

/-- [1.1.5b] What is read of an expression becomes a part of a longer one, and stands a level below it. -/
def lower (deeper : Deeper) : Read Unit := do
  let height := (← get).height + 1
  if height > deeper.left then refuse "1.1.5b" "more than 256 levels"
  modify ({ · with height })

end Grammar
