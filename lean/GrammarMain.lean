import Grammar.File
import Front.TreeDecode

/-!
Reads files by chapter 1 of the spec (`Grammar.read`).

    grammar show FILE            its tree as text, with the bytes where each node stands
    grammar trees [LIST]         for each file: its tree as text without places, on one line
    grammar places [LIST]        the same with places
    grammar lines                the same as `trees` for each line of the standard input, which is a
                                 source with the character 1 in place of its line breaks
    grammar words                the words of each of these lines, with a tab behind each
    grammar wire FOLDER [LIST]   for each file its tree in the bytes of Front.TreeWire

LIST names a file with a path in each line, `-` or nothing the standard input. Each line of the
output begins with the path and a tab. A file that is refused has `!`, the byte, line and column,
the clause of the spec, and why.

`wire` writes `N.tree` for the Nth path, from 0 on: the bytes of the tree. Beside it `N.words` has a
line for each word that a node counts by, with its first byte and the one behind it, and `N.names`
a line for each name. A word here is no blank, comment or line break, so the numbers are not those
of a parser that counts these.
-/

open Syntax SyntaxKinds Grammar

/-! ## Numbers for the nodes, in preorder -/

mutual

def number : Raw → UInt32 → Raw × UInt32
  | .slots kind form loc attrs data a b c d e, id =>
    let (a, next) := numberSlot a (id + 1)
    let (b, next) := numberSlot b next
    let (c, next) := numberSlot c next
    let (d, next) := numberSlot d next
    let (e, next) := numberSlot e next
    (.slots kind form { loc with id } attrs data a b c d e, next)
  | .list kind form loc attrs data items, id =>
    let (items, next) := numberItems items (id + 1)
    (.list kind form { loc with id } attrs data items, next)
  | .chain loc first rest, id =>
    let (first, next) := number first (id + 1)
    let (rest, next) := numberOperands rest next
    (.chain { loc with id } first rest, next)

def numberSlot : Option Raw → UInt32 → Option Raw × UInt32
  | none, id => (none, id)
  | some part, id => let (part, next) := number part id; (some part, next)

def numberItems : List Raw → UInt32 → List Raw × UInt32
  | [], id => ([], id)
  | item :: rest, id =>
    let (item, next) := number item id
    let (rest, next) := numberItems rest next
    (item :: rest, next)

def numberOperands : List (BinaryOp × Raw) → UInt32 → List (BinaryOp × Raw) × UInt32
  | [], id => ([], id)
  | (op, operand) :: rest, id =>
    let (operand, next) := number operand id
    let (rest, next) := numberOperands rest next
    ((op, operand) :: rest, next)

end

/-! ## A tree as text -/

structure Show where
  names : Array String
  /-- The words, if the places are to be shown. -/
  words : Option (Array Word)

def Show.name (how : Show) (id : UInt32) : String := (how.names[id.toNat]?).getD "?"

def lastPart (name : String) : String := (name.splitOn ".").getLast?.getD name

def Show.data (how : Show) : Data → String
  | .nothing => ""
  | .name (some ident) => " " ++ how.name ident.name
  | .name none => " -"
  | .segment id => " " ++ how.name id
  | .root (some id) => " " ++ how.name id
  | .root none => " super"
  | .value (.int value) => s!" int {value}"
  | .value .twoTo63 => " int 2^63"
  | .value (.float bits) => s!" float {bits}"
  | .value (.string value) => s!" string {repr value}"
  | .value (.stringName value) => s!" stringName {repr value}"
  | .value (.nodePath value) => s!" nodePath {repr value}"
  | .value (.bool value) => s!" {value}"
  | .value .null => " null"
  | .value .none => " None"
  | .path path => s!" {repr (path.getD "?")}"
  | .key key => s!" {repr key}"
  | .unary op => " " ++ lastPart (reprStr op)
  | .assign op => " " ++ lastPart (reprStr op)

def Show.place (how : Show) (loc : Loc) : String :=
  match how.words with
  | none => ""
  | some words =>
    let first := (words[loc.first.toNat]?.map (·.place)).getD 0
    let last := (words[loc.stop.toNat - 1]?.map (·.stop)).getD 0
    s!"@{first}-{last}"

def kindName (kind : NodeKind) : String := lastPart (reprStr kind)

mutual

def Show.tree (how : Show) : Raw → String
  | .slots kind _ loc attrs data a b c d e =>
    let mark := if attrs == 0 then "" else s!" #{attrs}"
    s!"({kindName kind}{how.place loc}{mark}{how.data data}{how.slot 0 a}{how.slot 1 b}{how.slot 2 c}{how.slot 3 d}{how.slot 4 e})"
  | .list kind _ loc attrs data items =>
    let mark := if attrs == 0 then "" else s!" #{attrs}"
    s!"({kindName kind}{how.place loc}{mark}{how.data data}{how.items items})"
  | .chain loc first rest => s!"(binary{how.place loc} {how.tree first}{how.operands rest})"

def Show.slot (how : Show) (place : Nat) : Option Raw → String
  | none => ""
  | some part => s!" {place}:{how.tree part}"

def Show.items (how : Show) : List Raw → String
  | [] => ""
  | item :: rest => " " ++ how.tree item ++ how.items rest

def Show.operands (how : Show) : List (BinaryOp × Raw) → String
  | [] => ""
  | (op, operand) :: rest => s!" {lastPart (reprStr op)} {how.tree operand}{how.operands rest}"

end

/-! ## Files -/

def tokenText : Token → String
  | .word name => s!"word {name}"
  | .sign name => s!"sign {name}"
  | .literal value => (Show.data ⟨#[], none⟩ (.value value)).trimAscii.toString
  | .end_ | .newline => ""

/-- The words of a source, a tab behind each, and why it has no more of them. -/
def wordsText (source : ByteArray) : String :=
  let found := wordsOf source
  let why := match found.refusal with
    | some no => s!"! {no.place} {no.clause} {no.what}"
    | none => ""
  String.join (found.words.map (tokenText ·.token ++ "\t")) ++ why

def lineOf (bytes : ByteArray) (place : Nat) : String :=
  let before := bytes.toList.take place
  let line := before.count 10 + 1
  let column := (before.reverse.takeWhile (· != 10)).length + 1
  s!"{line}:{column}"

/-- Of `Raw.isWhole` two conditions are older than the spec: that an enum has a case (02 §2.1.4), and a `match`
a branch (01 §1.4.2). -/
def isWhole (r : Raw) : Bool :=
  r.isWhole || match r.kind with
    | .enumDecl => !filled (r.part Slot.Enum.values) && filled (r.part Slot.Enum.typeParams)
    | .matchStmt => !filled (r.part Slot.Match.branches)
    | _ => false

/-- The tree of a file with its nodes numbered, or why there is none. What the tree itself is to
keep to (`Raw.check` of Front.TreeDecode) is held here. -/
def readFile (bytes : ByteArray) : Except String (Source × Raw) :=
  match Grammar.read bytes with
  | .error no => .error s!"! {no.place} {lineOf bytes no.place} {no.clause} {no.what}"
  | .ok source =>
    let (root, _) := number source.root.raw 0
    if (root.check true 0).isNone || !root.nodes.all isWhole then .error "! the tree breaks a condition of Front.Tree" else .ok (source, root)

def paths (list : Option String) : IO (List String) := do
  let text ← match list with
    | none | some "-" => (← IO.getStdin).readToEnd
    | some path => IO.FS.readFile path
  return (text.splitOn "\n").map (fun line => (line.dropEndWhile (· == '\r')).toString) |>.filter (· != "")

/-- Writes the tree of each file on one line. -/
def each (list : Option String) (how : Source → Show) : IO UInt32 := do
  for path in ← paths list do
    match readFile (← IO.FS.readBinFile path) with
    | .error no => IO.println s!"{path}\t{no}"
    | .ok (source, root) => IO.println s!"{path}\t{(how source).tree root}"
  return 0

/-- Writes a line about each line of the standard input. -/
def eachLine (what : ByteArray → String) : IO UInt32 := do
  for line in (← (← IO.getStdin).readToEnd).splitOn "\n" do
    if line != "" then IO.println (what (line.map fun c => if c == '\x01' then '\n' else c).toUTF8)
  return 0

def main (args : List String) : IO UInt32 := do
  match args with
  | ["show", path] =>
    match readFile (← IO.FS.readBinFile path) with
    | .error no => IO.println no; return 1
    | .ok (source, root) => IO.println (Show.tree ⟨source.names, some source.words⟩ root); return 0
  | "trees" :: list => each list.head? fun source => ⟨source.names, none⟩
  | "places" :: list => each list.head? fun source => ⟨source.names, some source.words⟩
  | ["lines"] => eachLine fun source => match readFile source with
    | .error no => no
    | .ok (source, root) => Show.tree ⟨source.names, none⟩ root
  | ["words"] => eachLine wordsText
  | "wire" :: folder :: list =>
    IO.FS.createDirAll folder
    let mut n := 0
    for path in ← paths list.head? do
      match readFile (← IO.FS.readBinFile path) with
      | .error no => IO.println s!"{path}\t{no}"
      | .ok (source, root) =>
        let out := System.FilePath.mk folder
        IO.FS.writeBinFile (out / s!"{n}.tree") ⟨root.bytes.toArray⟩
        IO.FS.writeFile (out / s!"{n}.words") (String.join (source.words.toList.map fun word => s!"{word.place} {word.stop}\n"))
        IO.FS.writeFile (out / s!"{n}.names") (String.join (source.names.toList.map (· ++ "\n")))
        IO.println s!"{path}\t{n}.tree"
      n := n + 1
    return 0
  | _ =>
    IO.eprintln "grammar show FILE | trees [LIST] | places [LIST] | lines | words | wire FOLDER [LIST]"
    return 2
