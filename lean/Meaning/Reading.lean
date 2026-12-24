/-
A reading as text and as data (tests/readings/README.md): what it says of which piece of a source.

`Reading.read` takes the text apart and `Reading.write` puts it together again. `Reading.attach` finds
the words of the source that each piece is made of. Nothing here says what a claim means or whether it is
right, and none of the names is looked up.
-/
import Grammar.File

namespace Meaning.Reading

/-! ## What a reading says -/

/-- Where a way to a declaration begins. -/
inductive Root where
  /-- A name of this file's own class, or else one that every file sees. -/
  | name (s : String)
  | global (s : String)
  /-- `preload("res://a.pet")`. -/
  | file (path : String)
  /-- `?`, `func`, `signal` and `await`: what has its members without being a type with a name. -/
  | nullable | func | signal | await
  deriving DecidableEq, Repr

mutual

inductive Typ where
  | way (w : Way)
  | nullable (t : Typ)
  | func (async : Bool) (params : List Param) (ret : Option Typ)
  | signal (fields : List Field)
  | await (fields : List Field)
  /-- The enum without a name whose first case is this. -/
  | enum (case : Way)

/-- `a.b[T].c`. Each name has the type arguments behind it. -/
inductive Way where
  | mk (root : Root) (args : List Typ) (names : List Step)

inductive Step where
  | mk (name : String) (args : List Typ)

inductive Param where
  | mk (rest : Bool) (type : Typ) (elided : Bool)

inductive Field where
  | mk (name : String) (type : Typ)

end

deriving instance BEq, Repr for Typ, Way, Step, Param, Field

/-- What a name stands for. -/
inductive Decl where
  /-- `x at 7#2` -/
  | at_ (name : String) (line : Nat) (nth : Option Nat)
  /-- `types`: the parameters of one of several by this name. -/
  | way (w : Way) (types : Option (List Typ))
  | key (name : String)
  deriving BEq, Repr

inductive Fact where
  | type (t : Typ) | set | bound | open_
  deriving BEq, Repr

inductive Says where
  | value (decl : Option Decl) (type : Option (Typ × Option Typ))
  | isType (t : Typ)
  | gives (t : Typ)
  | holds (path : List String) (fact : Fact)
  | takes (w : Way)
  deriving BEq, Repr

/-- The text of a part, and which one of its kind in the line. -/
structure Piece where
  text : String
  nth : Option Nat := none
  deriving BEq, Repr

structure Claim where
  /-- The line of the reading. -/
  line : Nat := 0
  piece : Piece
  /-- The line and the piece in which the part ends, if that is another line. -/
  stop : Option (Nat × Piece) := none
  says : Says
  deriving Repr

/-- The claims about a line of the source. -/
structure Line where
  /-- The line of the reading. -/
  at_ : Nat := 0
  number : Nat
  text : String
  claims : List Claim := []
  deriving Repr

abbrev Text := List Line

/-! ## Writing -/

def between (sep : String) (ss : List String) : String := sep.intercalate ss

mutual

def Typ.write : Typ → String
  | .way w => w.write
  | .nullable t => (match t with | .func .. => s!"({t.write})" | _ => t.write) ++ "?"
  | .func async ps r => (if async then "async " else "") ++ "func(" ++ between ", " (Param.writes ps) ++ ")" ++ (match r with
      | some r => " -> " ++ r.write
      | none => "")
  | .signal fs => "signal(" ++ between ", " (Field.writes fs) ++ ")"
  | .await fs => "await(" ++ between ", " (Field.writes fs) ++ ")"
  | .enum c => s!"enum({c.write})"

def Typ.writes : List Typ → List String
  | [] => []
  | t :: ts => t.write :: Typ.writes ts

def Way.write : Way → String
  | .mk root args names =>
    let first := match root with
      | .name s => s
      | .global s => "global " ++ s
      | .file p => s!"preload(\"{p}\")"
      | .nullable => "?" | .func => "func" | .signal => "signal" | .await => "await"
    first ++ writeArgs args ++ Step.writes names

def writeArgs : List Typ → String
  | [] => ""
  | t :: ts => "[" ++ between ", " (t.write :: Typ.writes ts) ++ "]"

def Step.writes : List Step → String
  | [] => ""
  | .mk n args :: ss => "." ++ n ++ writeArgs args ++ Step.writes ss

def Param.writes : List Param → List String
  | [] => []
  | .mk rest t elided :: ps => ((if rest then "..." else "") ++ t.write ++ (if elided then " = ..." else "")) :: Param.writes ps

def Field.writes : List Field → List String
  | [] => []
  | .mk n t :: fs => (n ++ ": " ++ t.write) :: Field.writes fs

end

def Decl.write : Decl → String
  | .at_ x l none => s!"{x} at {l}"
  | .at_ x l (some n) => s!"{x} at {l}#{n}"
  | .way w none => w.write
  | .way w (some ts) => s!"{w.write}({between ", " (Typ.writes ts)})"
  | .key k => "key " ++ k

def Says.write : Says → String
  | .value d t => between " " ((d.map fun d => "is " ++ d.write).toList ++ (t.map fun (s, t) => ": " ++ s.write ++ (match t with
      | some t => " => " ++ t.write
      | none => "")).toList)
  | .isType t => "is type " ++ t.write
  | .gives t => "-> " ++ t.write
  | .holds p f => "holds " ++ between "." p ++ (match f with | .type t => ": " ++ t.write | .set => " set" | .bound => " bound" | .open_ => " open")
  | .takes w => "takes " ++ w.write

/-- As many backquotes around a text as it needs. -/
def quoted (s : String) : String :=
  let runs := s.toList.foldl (fun (most, now) c => if c == '`' then (max most (now + 1), now + 1) else (most, 0)) (0, 0)
  if runs.1 == 0 then s!"`{s}`" else
    let ticks := String.ofList (List.replicate (runs.1 + 1) '`')
    s!"{ticks} {s} {ticks}"

def Piece.write (p : Piece) : String := quoted p.text ++ (p.nth.map fun n => s!"#{n}").getD ""

def Claim.write (c : Claim) : String :=
  c.piece.write ++ (c.stop.map fun (l, p) => s!" .. {l} {p.write}").getD "" ++ " " ++ c.says.write

def Line.write (l : Line) : String := between "\n" (s!"{l.number}: {l.text}" :: l.claims.map ("  " ++ ·.write))

/-- The whole text of a reading. -/
def write (r : Text) : String := String.join (r.map (·.write ++ "\n"))

/-! ## Reading -/

inductive Token where
  | name (s : String) | number (n : Nat) | text (s : String) | sign (s : String)
  deriving DecidableEq, Repr

def signs : List String := ["...", "=>", "->", ".", ",", ":", "(", ")", "[", "]", "?", "=", "#"]

/-- The words behind a piece. -/
def tokens : Nat → List Char → Except String (List Token)
  | _, [] => .ok []
  | 0, _ => .error "too long"
  | n + 1, c :: cs =>
    if c == ' ' || c == '\t' then tokens n cs
    else if Grammar.beginsName c then do
      let word := (c :: cs).takeWhile Grammar.continuesName
      return .name (String.ofList word) :: (← tokens n ((c :: cs).drop word.length))
    else if c.isDigit then do
      let word := (c :: cs).takeWhile Char.isDigit
      let some k := (String.ofList word).toNat? | throw s!"`{String.ofList word}` is no number"
      return .number k :: (← tokens n ((c :: cs).drop word.length))
    else if c == '"' then do
      let word := cs.takeWhile (· != '"')
      if word.length == cs.length then throw "a text without its end"
      return .text (String.ofList word) :: (← tokens n (cs.drop (word.length + 1)))
    else match signs.find? (·.toList.isPrefixOf (c :: cs)) with
      | some s => do return .sign s :: (← tokens n ((c :: cs).drop s.length))
      | none => throw s!"`{c}` means nothing here"

abbrev Take (α : Type) := StateT (List Token) (Except String) α

def next : Take (Option Token) := return (← get).head?
def take : Take Unit := modify (·.drop 1)
def takes (t : Token) : Take Bool := do
  if (← next) == some t then take; return true else return false
def need (s : String) : Take Unit := do
  unless ← takes (.sign s) do throw s!"`{s}` is missing"
/-- What `item` takes, if the sign stands before it. -/
def behind {α : Type} (s : String) (item : Take α) : Take (Option α) := do
  if ← takes (.sign s) then return some (← item) else return none
def aName : Take String := do
  match ← next with
  | some (.name s) => take; return s
  | _ => throw "a name is missing"

/-- `item { "," item }` up to the sign `stop`, which is taken too. -/
def list {α : Type} (stop : String) (item : Take α) : Nat → Take (List α)
  | 0 => throw "too long"
  | n + 1 => do
    if ← takes (.sign stop) then return []
    let x ← item
    if ← takes (.sign stop) then return [x]
    need ","
    return x :: (← list stop item n)

mutual

/-- `n` bounds how many words there are. -/
def type : Nat → Take Typ
  | 0 => throw "too long"
  | n + 1 => do
    let t ← part n
    nullables n t

def nullables : Nat → Typ → Take Typ
  | 0, t => return t
  | n + 1, t => do
    -- A function gives what stands in front of the `?`.
    if !(t matches .func ..) && (← takes (.sign "?")) then nullables n (.nullable t) else return t

def part : Nat → Take Typ
  | 0 => throw "too long"
  | n + 1 => do
    let signature (async : Bool) : Take Typ := do
      need "("
      let ps ← list ")" (param n) n
      return .func async ps (← behind "->" (type n))
    match ← get with
    | .sign "(" :: rest =>
      set rest
      let t ← type n
      need ")"
      -- The brackets around a function are gone, so what stands behind them is taken here.
      if (t matches .func ..) && (← takes (.sign "?")) then return .nullable t else return t
    | .name "async" :: .name "func" :: .sign "(" :: _ => take; take; signature true
    | .name "func" :: .sign "(" :: _ => take; signature false
    | .name "signal" :: .sign "(" :: rest => set rest; return .signal (← list ")" (field n) n)
    | .name "await" :: .sign "(" :: rest => set rest; return .await (← list ")" (field n) n)
    | .name "enum" :: .sign "(" :: rest =>
      set rest
      let w ← way n
      need ")"
      return .enum w
    | _ => return .way (← way n)

def param : Nat → Take Param
  | 0 => throw "too long"
  | n + 1 => do
    let rest ← takes (.sign "...")
    let t ← type n
    let elided ← takes (.sign "=")
    if elided then need "..."
    return .mk rest t elided

def field : Nat → Take Field
  | 0 => throw "too long"
  | n + 1 => do
    let x ← aName
    need ":"
    return .mk x (← type n)

def way : Nat → Take Way
  | 0 => throw "too long"
  | n + 1 => do
    let root ← match ← get with
      | .sign "?" :: rest => set rest; pure Root.nullable
      | .name "preload" :: .sign "(" :: .text p :: .sign ")" :: rest => set rest; pure (.file p)
      | .name "func" :: rest => set rest; pure .func
      | .name "signal" :: rest => set rest; pure .signal
      | .name "await" :: rest => set rest; pure .await
      | .name "global" :: .name s :: rest => set rest; pure (.global s)
      | _ => return ← (do pure (.mk (.name (← aName)) (← args n) (← steps n)))
    return .mk root (← args n) (← steps n)

def args : Nat → Take (List Typ)
  | 0 => return []
  | n + 1 => do if ← takes (.sign "[") then list "]" (type n) n else return []

def steps : Nat → Take (List Step)
  | 0 => return []
  | n + 1 => do
    unless ← takes (.sign ".") do return []
    let x ← aName
    let first := Step.mk x (← args n)
    return first :: (← steps n)

end

def decl (n : Nat) : Take Decl := do
  match ← get with
  | .name x :: .name "at" :: .number l :: rest =>
    match rest with
    | .sign "#" :: .number k :: rest => set rest; return .at_ x l (some k)
    | _ => set rest; return .at_ x l none
  | .name "key" :: .name k :: rest => set rest; return .key k
  | _ =>
    let w ← way n
    return .way w (← behind "(" (list ")" (type n) n))

def says (n : Nat) : Take Says := do
  let types : Take (Typ × Option Typ) := do
    let s ← type n
    return (s, ← behind "=>" (type n))
  match ← get with
  | .sign ":" :: rest => set rest; return .value none (some (← types))
  | .sign "->" :: rest => set rest; return .gives (← type n)
  | .name "takes" :: rest => set rest; return .takes (← way n)
  | .name "holds" :: .name x :: rest =>
    set rest
    let path := x :: (← steps n).map fun | .mk s _ => s
    match ← get with
    | .sign ":" :: rest => set rest; return .holds path (.type (← type n))
    | .name "set" :: rest => set rest; return .holds path .set
    | .name "bound" :: rest => set rest; return .holds path .bound
    | .name "open" :: rest => set rest; return .holds path .open_
    | _ => throw "what holds is missing"
  | .name "is" :: rest =>
    set rest
    match rest with
    | [.name "type"] | .name "type" :: .sign ":" :: _ | .name "type" :: .sign "." :: _ | .name "type" :: .name "at" :: _ =>
      let d ← decl n
      return .value (some d) (← behind ":" types)
    | .name "type" :: rest => set rest; return .isType (← type n)
    | _ =>
      let d ← decl n
      return .value (some d) (← behind ":" types)
  | _ => throw "none of the claims is written so"

/-- A piece in its backquotes, and what stands behind it. -/
def piece (cs : List Char) : Except String (Piece × List Char) := do
  let ticks := (cs.takeWhile (· == '`')).length
  if ticks == 0 then throw "a piece in backquotes is missing"
  let (text, rest) ← find ticks (cs.length + 1) [] (cs.drop ticks)
  let text := match ticks, text with
    | 1, text => text
    | _, ' ' :: more => if more.getLast? == some ' ' then more.dropLast else text
    | _, text => text
  match rest with
  | '#' :: more =>
    let digits := more.takeWhile Char.isDigit
    match (String.ofList digits).toNat? with
    | some n => return ({ text := String.ofList text, nth := some n }, more.drop digits.length)
    | none => throw "a number is missing behind `#`"
  | _ => return ({ text := String.ofList text }, rest)
where
  /-- Up to the first `ticks` backquotes that stand alone. -/
  find (ticks : Nat) : Nat → List Char → List Char → Except String (List Char × List Char)
    | 0, _, _ | _ + 1, _, [] => .error "a piece without its end"
    | n + 1, got, c :: cs =>
      if c != '`' then find ticks n (c :: got) cs else
        let run := ((c :: cs).takeWhile (· == '`')).length
        if run == ticks then .ok (got.reverse, (c :: cs).drop run)
        else find ticks n (List.replicate run '`' ++ got) ((c :: cs).drop run)

def claim (line : Nat) (cs : List Char) : Except String Claim := do
  let (first, rest) ← piece cs
  let (stop, rest) ← match rest.dropWhile (· == ' ') with
    | '.' :: '.' :: ' ' :: more =>
      let digits := (more.dropWhile (· == ' ')).takeWhile Char.isDigit
      let behind := ((more.dropWhile (· == ' ')).drop digits.length).dropWhile (· == ' ')
      match (String.ofList digits).toNat? with
      | some l => do let (p, rest) ← piece behind; pure (some (l, p), rest)
      | none => throw "the number of a line is missing behind `..`"
    | _ => pure (none, rest)
  let words ← tokens (rest.length + 1) rest
  -- A word takes at most six of the functions above, each of which counts down.
  let (said, more) ← (says (6 * (words.length + 1))).run words
  unless more.isEmpty do throw "something stands behind the claim"
  return { line, piece := first, stop, says := said }

/-- The text of a reading, or the line of it that is none and why. -/
def read (text : String) : Except (Nat × String) Text := do
  let mut found : List Line := []
  for (l, i) in ((text.replace "\r" "").splitOn "\n").zipIdx 1 do
    let bare := l.trimAscii.toString
    if bare.isEmpty || bare.startsWith "#" then continue
    if l.startsWith " " || l.startsWith "\t" then
      match found with
      | [] => throw (i, "no line of the source is named above it")
      | last :: before => match claim i bare.toList with
        | .ok c => found := { last with claims := c :: last.claims } :: before
        | .error why => throw (i, why)
    else
      let digits := (l.takeWhile Char.isDigit).toString
      match digits.toNat?, (l.drop digits.length).toString with
      | some n, rest =>
        unless rest.startsWith ": " || rest == ":" do throw (i, "`: ` is missing behind the number of the line")
        if found.head?.any fun last => n ≤ last.number then throw (i, "this line stands before the one above it")
        found := { at_ := i, number := n, text := (rest.drop 1).trimAscii.toString } :: found
      | none, _ => throw (i, "neither a line of the source nor a claim")
  return (found.map fun l => { l with claims := l.claims.reverse }).reverse

/-! ## In the source -/

/-- A claim of the words from `first` up to and without `stop`, counted as the tree counts them. -/
structure Attached where
  first : UInt32
  stop : UInt32
  line : Nat
  says : Says

/-- A source with the bytes of its lines. -/
structure Lines where
  bytes : ByteArray
  words : Array Grammar.Word
  /-- The byte at which each line begins, and one behind the end. -/
  starts : Array Nat

def Lines.of (bytes : ByteArray) (source : Grammar.Source) : Lines where
  bytes
  words := source.words
  starts := (bytes.toList.zipIdx.foldl (fun starts (b, i) => if b == 10 then starts.push (i + 1) else starts) #[0]).push (bytes.size + 1)

/-- The line in which a byte stands. -/
def Lines.lineOf (l : Lines) (byte : Nat) : Nat := (l.starts.toList.takeWhile (· ≤ byte)).length

def Lines.text (l : Lines) (n : Nat) : Option String := do
  let first ← l.starts[n - 1]?
  let next ← l.starts[n]?
  if n == 0 then none else String.fromUTF8? (l.bytes.extract first (next - 1))

/-- The words that a piece is made of, where line `n` has it. -/
def Lines.find (l : Lines) (n : Nat) (p : Piece) : Except String (Nat × Nat) := do
  let (some first, some next) := (l.starts[n - 1]?, l.starts[n]?) | throw s!"the source has no line {n}"
  let bytes := p.text.toUTF8
  let here := l.words.toList.zipIdx.filter fun (w, _) => first ≤ w.place && w.place < next
  let places := here.filterMap fun (w, i) =>
    if bytes.size == 0 || l.bytes.extract w.place (w.place + bytes.size) != bytes then none else
      ((l.words.toList.drop i).findIdx? (·.stop == w.place + bytes.size)).map fun j => (i, i + j + 1)
  match places, p.nth with
  | [], _ => throw s!"line {n} has no such piece"
  | [one], none => return one
  | _, none => throw s!"line {n} has this piece {places.length} times"
  | _, some k => match places[k - 1]? with
    | some place => if k == 0 then throw "pieces are counted from 1" else return place
    | none => throw s!"line {n} has this piece {places.length} times"

/-- Each claim with the words that it is about, or the line of the reading that does not fit the source and why. -/
def attach (l : Lines) (r : Text) : Except (Nat × String) (List Attached) := do
  let mut found := []
  for line in r do
    match l.text line.number with
    | some text => unless text.trimAscii.toString == line.text do throw (line.at_, s!"line {line.number} of the source is another one")
    | none => throw (line.at_, s!"the source has no line {line.number}")
    for c in line.claims do
      let place := do
        let (first, stop) ← l.find line.number c.piece
        match c.stop with
        | none => return (first, stop)
        | some (n, p) => return (first, (← l.find n p).2)
      match place with
      | .error why => throw (c.line, why)
      | .ok (first, stop) =>
        if stop ≤ first then throw (c.line, "the part ends before it begins")
        found := { first := .ofNat first, stop := .ofNat stop, line := c.line, says := c.says } :: found
  return found.reverse

/-! ## Tried out -/

/-- The claims of tests/readings/README.md, and one of each kind that it leaves out. -/
def examples : List String := [
  "`n` is n at 3 : Timer", "`xs[0] / n.wait_time` : float => float?", "`x`#2 is x at 7#1", "`Foo` is type Foo", "`f` -> func(int, ...Array[T] = ...) -> int?",
  "`while` holds x.hit.target: Node2D", "`while` holds x set", "`while` holds x bound", "`for`#2 holds x open", "`I` takes J.m",
  "`d.k` is key k : Variant", "`a` is ?.unwrap", "`super` is Base.f", "`f` is first[Node, T?]", "`m` is Order[int].Give", "`v` is Vector2(float, float)",
  "`s` : signal(x: int, _1: Array[Box.T])", "`s` : await(x: int, y: String) => Variant", "`s` : enum(Player.IDLE)", "`s` is preload(\"res://a.pet\").Inner.hp",
  "`p` is global print", "`f` : (async func(int) -> int?)? => Callable", "`add(` .. 9 `)`#2 : void", "`` \"a`b\" `` : String", "`n` : func() -> (func())?",
  "`f.bind` is func.bind", "`x` is type", "`x` is type.of", "`[]` : Array[T]", "`d` : Dictionary[K, V]?", "`x` is Pool.of[Array[Array[T]]]",
  "`I` takes Source[Node2D].next", "`Foo.new` is Foo.new", "`Color` is Color(Variant)", "`next` : Pool[T].Slot?", "`[n]` : Array[int] => Array[int]??", "`x` is signal.emit : func()"]

#guard examples.all fun s => match claim 0 s.toList with
  | .ok c => c.write == s
  | .error _ => false
#guard ["x : int", "`x : int", "`x`", "`x` is", "`x` : ", "`x` : int int", "`x` holds : int", "`x` : signal(int)", "`x`# : int", "`x` : a!", "`x` .. `y` : int"].all fun s =>
  (claim 0 s.toList) matches .error _
#guard (read "1: var x\n  `x` : int\n\n# a\n  # b\n3: x\n  `x` is x\n").toOption.map write == some "1: var x\n  `x` : int\n3: x\n  `x` is x\n"
#guard ["  `x` : int", "2: a\n1: b", "x", "1 a", "1: a\n  b"].all fun s => (read s) matches .error _

end Meaning.Reading
