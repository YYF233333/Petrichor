/-
Text form of Core-K programs: Σ declarations followed by entries.

The entry part follows the grammar of spec §8.2.2. The spec gives no concrete
syntax for types, literals, static arguments or Σ; the forms used here are this
implementation's. `print` emits one canonical layout and `parse` accepts any
whitespace, so a file in canonical layout reads back byte for byte.
-/
module

public import Std.Data.HashMap
public import CoreK.Value

public section

namespace CoreK
open Std

/-! ## Lexer -/

inductive Tok where
  | ident (s : String)
  | int (v : Int)
  | float (bits : UInt64)
  | str (s : String)
  | sym (s : String)
  | eof
  deriving Repr, BEq, Inhabited

/-- `s` in quotes, with control characters, `"` and `\` escaped. -/
def quote (s : String) : String :=
  let esc (c : Char) : String :=
    match c with
    | '"' => "\\\""
    | '\\' => "\\\\"
    | '\n' => "\\n"
    | '\t' => "\\t"
    | '\r' => "\\r"
    | c => if c.val < 0x20 || c.val == 0x7F then "\\u{" ++ String.ofList (Nat.toDigits 16 c.toNat) ++ "}" else String.singleton c
  "\"" ++ String.join (s.toList.map esc) ++ "\""

/-- A float literal: `0x` and the 16 digits of its bits. -/
def hexBits (b : UInt64) : String :=
  let ds := Nat.toDigits 16 b.toNat
  "0x" ++ String.ofList (List.replicate (16 - ds.length) '0' ++ ds)

def hexDigit? (d : Char) : Option Nat :=
  if d.isDigit then some (d.toNat - 48) else if 'a' ≤ d && d ≤ 'f' then some (d.toNat - 87) else none

def Tok.show : Tok → String
  | .ident s => s!"'{s}'"
  | .int v => s!"'{v}'"
  | .float b => s!"'{hexBits b}'"
  | .str s => quote s
  | .sym s => s!"'{s}'"
  | .eof => "end of input"

/-- Identifier characters as the front end lexes them, so a name it prints
reads back: ASCII letters, `_` and every non-ASCII character. Symbols are
therefore ASCII. The unknown source position `ℓ` is an identifier. -/
private def isIdStart (c : Char) : Bool := c.isAlpha || c == '_' || c.val ≥ 0x80
private def isIdChar (c : Char) : Bool := isIdStart c || c.isDigit

/-- The text of a string token whose opening quote is before position `i`, and
the position after its closing quote. -/
def lexString (cs : Array Char) (i : Nat) : Except String (String × Nat) := go (cs.size - i) i ""
where
  go : Nat → Nat → String → Except String (String × Nat)
    | 0, _, _ => .error "a string is not closed"
    | fuel + 1, i, out =>
      match cs[i]?, cs[i+1]? with
      | some '"', _ => .ok (out, i + 1)
      | some '\n', _ | none, _ => .error "a string is not closed"
      | some '\\', some 'n' => go fuel (i + 2) (out.push '\n')
      | some '\\', some 't' => go fuel (i + 2) (out.push '\t')
      | some '\\', some 'r' => go fuel (i + 2) (out.push '\r')
      | some '\\', some 'u' =>
        let digits := (cs.extract (i + 3) (i + 9)).toList.takeWhile (· != '}')
        let value := digits.foldlM (init := 0) fun n d => (16 * n + ·) <$> hexDigit? d
        match cs[i+2]?, cs[i + 3 + digits.length]?, value with
        | some '{', some '}', some v => go fuel (i + 4 + digits.length) (out.push (Char.ofNat v))
        | _, _, _ => .error "a bad \\u{...}"
      | some '\\', some c =>
        if c == '"' || c == '\\' then go fuel (i + 2) (out.push c) else .error s!"a bad escape '{c}'"
      | some c, _ => go fuel (i + 1) (out.push c)

/-- Splits text into tokens with their line numbers. A `.` joins two
identifier segments only when an identifier character follows it. -/
def lex (s : String) : Except String (Array (Tok × Nat)) := Id.run do
  let cs := s.toList.toArray
  let n := cs.size
  let scan (start : Nat) (keep : Char → Nat → Bool) : Nat := Id.run do
    for h : j in [start:n] do
      unless keep cs[j] j do return j
    return n
  let digits (start : Nat) := scan start fun c _ => c.isDigit
  let mut i := 0
  let mut line := 1
  let mut out : Array (Tok × Nat) := #[]
  for _ in [:n] do
    let some c := cs[i]? | break
    if c == '\n' then
      line := line + 1
      i := i + 1
    else if c == ' ' || c == '\t' || c == '\r' then
      i := i + 1
    else if isIdStart c then
      let j := scan (i + 1) fun d k =>
        isIdChar d || (d == '.' && cs[k+1]?.any isIdStart)
      out := out.push (.ident (String.ofList (cs.extract i j).toList), line)
      i := j
    else if c == '0' && cs[i+1]? == some 'x' then
      let j := scan (i + 2) fun d _ => (hexDigit? d).isSome
      let bits := (cs.extract (i + 2) j).foldl (fun n d => 16 * n + (hexDigit? d).getD 0) 0
      unless j == i + 18 do return .error s!"line {line}: a float is written 0x and 16 digits"
      out := out.push (.float (UInt64.ofNat bits), line)
      i := j
    else if c.isDigit || (c == '-' && cs[i+1]?.any Char.isDigit) then
      let j := digits (i + 1)
      if cs[j]? == some '.' && cs[j+1]?.any Char.isDigit then
        return .error s!"line {line}: a float is written by its bits, 0x and 16 digits"
      else
        let text := String.ofList (cs.extract i j).toList
        match text.toInt? with
        | some v => out := out.push (.int v, line)
        | none => return .error s!"line {line}: bad number {text}"
        i := j
    else if c == '-' && cs[i+1]? == some '>' then
      out := out.push (.sym "->", line)
      i := i + 2
    else if c == '"' then
      match lexString cs (i + 1) with
      | .ok (text, j) =>
        out := out.push (.str text, line)
        i := j
      | .error e => return .error s!"line {line}: {e}"
    else if "()[]{},:=@&?#+.%^".contains c then
      out := out.push (.sym (String.singleton c), line)
      i := i + 1
    else
      return .error s!"line {line}: unexpected character '{c}'"
  out := out.push (.eof, line)
  return .ok out

/-! ## Parser state -/

/-- A fact argument before names are resolved. -/
inductive RawArg where
  | name (n : String)
  | lit (l : Lit)
  | read (s : String) (targs : Array TyId) (locs : Array (Sum String Lit))

/-- What a block contract line names before the entries are read. -/
structure RawBlockContract where
  entry : String
  block : String
  uses : Array String
  facts : Array (String × Array RawArg)
  /-- Each with the name of what lends it, or its kind. -/
  borrows : Array (String × Sum String Lender)
  line : Nat

structure PState where
  toks : Array (Tok × Nat)
  pos : Nat := 0
  types : Array TyNode := #[]
  tyMap : HashMap TyNode TyId := {}
  vars : Array String := #[]
  varMap : HashMap String VarId := {}
  defined : HashMap String Unit := {}
  blkMap : HashMap String BlockId := {}
  blkNames : Array String := #[]

abbrev P := StateT PState (Except String)

def P.fail {α : Type} (msg : String) : P α := do
  let s ← get
  let line := (s.toks[s.pos]?.map (·.2)).getD 0
  throw s!"line {line}: {msg}"

def peek : P Tok := do
  let s ← get
  return (s.toks[s.pos]?.map (·.1)).getD .eof

def peekAt (k : Nat) : P Tok := do
  let s ← get
  return (s.toks[s.pos + k]?.map (·.1)).getD .eof

def advance : P Unit := modify fun s => { s with pos := s.pos + 1 }

/-- Each iteration or descent consumes at least one token. Allow a final look at EOF. -/
def tokenBudget : P Nat := do
  let s ← get
  return s.toks.size - s.pos + 1

def isSym (c : String) : P Bool := do return (← peek) == .sym c

def isKw (k : String) : P Bool := do return (← peek) == .ident k

def expectSym (c : String) : P Unit := do
  let t ← peek
  if t == .sym c then advance else P.fail s!"expected '{c}', found {t.show}"

def expectKw (k : String) : P Unit := do
  let t ← peek
  if t == .ident k then advance else P.fail s!"expected '{k}', found {t.show}"

def ident : P String := do
  match ← peek with
  | .ident s => advance; return s
  | t => P.fail s!"expected a name, found {t.show}"

def natLit : P UInt32 := do
  match ← peek with
  | .int v =>
    if 0 ≤ v && v < 4294967296 then advance; return UInt32.ofNat v.toNat
    else P.fail s!"index {v} out of range"
  | t => P.fail s!"expected an index, found {t.show}"

/-- `open x { sep x } close`, or just `open close`. -/
def listOf {α : Type} (opn cls : String) (item : P α) : P (Array α) := do
  expectSym opn
  if ← isSym cls then advance; return #[]
  let mut out := #[← item]
  for _ in [:(← tokenBudget)] do
    unless ← isSym "," do break
    advance
    out := out.push (← item)
  expectSym cls
  return out

/-- Braces with no separators between items. -/
def braced {α : Type} (item : P α) : P (Array α) := do
  expectSym "{"
  let mut out := #[]
  for _ in [:(← tokenBudget)] do
    if ← isSym "}" then advance; return out
    out := out.push (← item)
  P.fail "expected '}'"

def intern (n : TyNode) : P TyId := do
  let s ← get
  match s.tyMap[n]? with
  | some id => return id
  | none =>
    let id := UInt32.ofNat s.types.size
    set { s with types := s.types.push n, tyMap := s.tyMap.insert n id }
    return id

/-! ## Types -/

/-- `x: A`, or `A` alone, whose name is `""`. -/
private def parseField (child : P TyId) : P (String × TyId) := do
  match ← peek, ← peekAt 1 with
  | .ident x, .sym ":" => advance; advance; return (x, ← child)
  | _, _ => return ("", ← child)

/-- What follows `func`: `(A, B =, ...C) -> R`. -/
private def parseFunc (child : P TyId) : P TyId := do
  -- Each parameter with whether it may be left out; none after a variadic tail.
  let ps ← listOf "(" ")" do
    if ← isSym "." then
      for _ in [0:3] do expectSym "."
      return (← child, none)
    let t ← child
    let opt ← isSym "="
    if opt then advance
    return (t, some opt)
  expectSym "->"
  let res ← child
  let fixed := ps.filter (·.2.isSome)
  let needed := (fixed.takeWhile (·.2 == some false)).size
  if ps.size > fixed.size + 1 || (ps.extract 0 fixed.size).any (·.2.isNone) then
    P.fail "a function type has one variadic tail, and it is last"
  if (fixed.extract needed fixed.size).any (·.2 == some false) then
    P.fail "only the last parameters may be left out"
  intern (.func (fixed.map (·.1)) (UInt32.ofNat (fixed.size - needed)) (ps[fixed.size]?.map (·.1)) res)

private def parseTyAtomWith (child : P TyId) : P TyId := do
  match ← peek, ← peekAt 1 with
  | .ident "func", .sym "(" => advance; parseFunc child
  | .ident n, _ =>
    advance
    let args ← if ← isSym "[" then listOf "[" "]" child else pure #[]
    if n == "Ctx" && args.isEmpty then internContext intern else intern (.named n args)
  | .sym "(", _ =>
    let fields ← listOf "(" ")" (parseField child)
    -- Brackets around one type only group it. No product has a single part without a name.
    if let #[("", t)] := fields then return t
    if fields.all (·.1.isEmpty) then intern (.tuple (fields.map (·.2)))
    else if fields.any (·.1.isEmpty) then P.fail "a record names each of its fields"
    else intern (.record fields)
  | .sym "{", _ =>
    let arms ← listOf "{" "}" do
      let tag ← ident
      return (tag, ← listOf "(" ")" (parseField child))
    intern (.sum arms .value)
  | t, _ => P.fail s!"expected a type, found {t.show}"

private def parsePostWith (child : P TyId) : P TyId := do
  let mut t ← parseTyAtomWith child
  for _ in [:(← tokenBudget)] do
    unless ← isSym "?" do break
    advance
    t ← intern (.named "Option" #[t])
  return t

def parseTy : P TyId := do go (← tokenBudget)
where
  go (fuel : Nat) : P TyId := do
    let fuel + 1 := fuel | P.fail "expected a type"
    match ← peek, ← peekAt 1 with
    | .ident "Empty", .sym "+" =>
      advance; advance
      intern (.stored (← go fuel))
    | .sym "&", _ => advance; intern (.borrow (← go fuel))
    | .sym "%", _ =>
      advance
      let x ← ident
      expectSym "."
      intern (.exist x (← go fuel))
    | _, _ => parsePostWith (go fuel)

def parsePost : P TyId := parsePostWith parseTy

def parseTyAtom : P TyId := parseTyAtomWith parseTy

/-! ## Names -/

def varRef (name : String) : P VarId := do
  let s ← get
  match s.varMap[name]? with
  | some x => return x
  | none =>
    let x := UInt32.ofNat s.vars.size
    set { s with vars := s.vars.push name, varMap := s.varMap.insert name x }
    return x

def varDef (name : String) : P VarId := do
  modify fun s => { s with defined := s.defined.insert name () }
  varRef name

def blockRef (name : String) : P BlockId := do
  let s ← get
  match s.blkMap[name]? with
  | some b => return b
  | none =>
    let b := UInt32.ofNat s.blkNames.size
    set { s with blkNames := s.blkNames.push name, blkMap := s.blkMap.insert name b }
    return b

/-- `<piece>_<node>`, `<piece>_<node>_name` or `<piece>_<node>_<operator>`. -/
def spotOf? (s : String) : Option (Option Role × Spot) := do
  let piece :: rest := s.splitOn "_" | none
  let kind := (piece.takeWhile fun c : Char => !c.isDigit).copy
  let role ← match kind, (piece.drop kind.length).copy with
    | "decl", "" => some none
    | "func", "" => some (some Role.func)
    | "init", "" => some (some .init)
    | "getter", "" => some (some .getter)
    | "setter", "" => some (some .setter)
    | "default", i => i.toNat?.map (some <| .default ·)
    | "annotation", i => i.toNat?.map (some <| .annotation ·)
    | _, _ => none
  let u32 (s : String) : Option UInt32 := do
    let n ← s.toNat?
    guard (n < UInt32.size)
    return UInt32.ofNat n
  match rest with
  | [id] => return (role, .node (← u32 id))
  | [id, "name"] => return (role, .name (← u32 id))
  | [id, i] => return (role, .operator (← u32 id) (← u32 i))
  | _ => none

/-- The place that comes next, if one does. -/
def parseLoc? : P (Option Loc) := do
  match ← peek, ← peekAt 1 with
  | .ident "ℓ", _ => advance; return some .none
  | .ident decl, .sym "#" =>
    advance; advance
    let s ← ident
    let some (role, spot) := spotOf? s | P.fail s!"expected a node of {decl}, found '{s}'"
    return some (.code decl role spot)
  | _, _ => return none

def parseLoc : P Loc := do
  if let some l ← parseLoc? then return l
  P.fail s!"expected a place, found {(← peek).show}"

def int64Lit (v : Int) : P Lit :=
  if -9223372036854775808 ≤ v && v < 9223372036854775808 then
    return .int (Int64.ofInt v)
  else P.fail s!"integer {v} does not fit in 64 bits"

/-- The literal that comes next, if one does. -/
def parseLit : P (Option Lit) := do
  if let some l ← parseLoc? then return some (.loc l)
  match ← peek, ← peekAt 1 with
  | .ident "true", _ => advance; return some (.bool true)
  | .ident "false", _ => advance; return some (.bool false)
  | .ident "None", _ => advance; return some .none
  | .int v, _ => advance; return some (← int64Lit v)
  | .float b, _ => advance; return some (.float b)
  | .str s, _ => advance; return some (.str s)
  | .sym "&", .str s => advance; advance; return some (.name s)
  | .sym "^", .str s => advance; advance; return some (.path s)
  | _, _ => return none

/-- A literal or a name. -/
def parseRawAtom : P (Sum String Lit) := do
  if let some l ← parseLit then return .inr l
  match ← peek with
  | .ident s => advance; return .inl s
  | t => P.fail s!"expected an atom, found {t.show}"

def parseAtom : P Atom := do
  match ← parseRawAtom with
  | .inl s => return .var (← varRef s)
  | .inr l => return .lit l

def parseOpRef : P OpRef := do
  let name ← ident
  let args ← if ← isSym "[" then listOf "[" "]" parseTy else pure #[]
  return { name, args, ref := noRef }

def parseTarget : P Target := do
  let b ← blockRef (← ident)
  return { block := b, args := ← listOf "(" ")" parseAtom }

def parseArm : P Arm := do
  let tag ← ident
  let binds ← listOf "(" ")" do varDef (← ident)
  expectSym "->"
  return { tag, binds, target := ← parseTarget }

def parseArms : P (Array Arm) := braced parseArm

/-! ## Statements, edges, blocks, entries -/

/-- The argument list of `swap`: atoms, then `Empty` or `Full(atom)`. -/
def parseSwapArgs : P (Array Atom × Option Atom) := do
  let items ← listOf "(" ")" do
    match ← peek, ← peekAt 1 with
    | .ident "Full", .sym "(" =>
      advance; advance
      let a ← parseAtom
      expectSym ")"
      return Sum.inr (some a)
    | .ident "Empty", .sym ")" => advance; return Sum.inr none
    | .ident "Empty", .sym "," => advance; return Sum.inr none
    | _, _ => return Sum.inl (← parseAtom)
  let some last := items.back? | P.fail "swap needs Empty or Full(atom)"
  let .inr new := last | P.fail "swap needs Empty or Full(atom) last"
  let mut args := #[]
  for it in items.pop do
    match it with
    | .inl a => args := args.push a
    | .inr _ => P.fail "Empty or Full(atom) may only come last in swap"
  return (args, new)

/-- `[A, ...]`, or nothing. -/
def parseTyArgs : P (Array TyId) := do if ← isSym "[" then listOf "[" "]" parseTy else pure #[]

/-- An argument of a `check`: an atom, or a slot read `@s(atoms)`. -/
def parseCheckArg : P CArg := do
  if ← isSym "@" then
    advance
    let s ← ident
    return .read s (← parseTyArgs) (← listOf "(" ")" parseAtom)
  match ← parseAtom with
  | .var x => return .var x
  | .lit l => return .lit l

/-- `q(args)`, or one argument alone. -/
def parseCheck : P Fact := do
  match ← peek, ← peekAt 1 with
  | .ident q, .sym "(" => advance; return { pred := q, args := ← listOf "(" ")" parseCheckArg }
  | _, _ => return { pred := "", args := #[← parseCheckArg] }

def parsePArg : P PArg := do
  if ← isSym "#" then
    advance
    return .arg (← natLit).toNat
  match ← parseAtom with
  | .lit l => return .lit l
  | .var _ => P.fail "a precondition names operands by position (#i)"

def parseLeaf : P PLeaf := do
  if ← isSym "@" then
    advance
    let s ← ident
    return .read s (← parseTyArgs) (← listOf "(" ")" parsePArg).toList
  return .val (← parsePArg)

/-- `pre TERM else K`, repeated. -/
def parsePres : P (List Pre) := do
  let mut pres := []
  for _ in [:(← tokenBudget)] do
    unless ← isKw "pre" do break
    advance
    let (check, args) ← match ← peek, ← peekAt 1 with
      | .ident q, .sym "(" => do advance; pure (q, (← listOf "(" ")" parseLeaf).toList)
      | _, _ => do pure ("", [← parseLeaf])
    expectKw "else"
    pres := { check, args, fault := ← ident } :: pres
  return pres.reverse

def parseStmt : P Stmt := do
  let dst ← varDef (← ident)
  expectSym ":"
  let ty ← parseTy
  expectSym "="
  match ← ident with
  | "pure" =>
    let op ← parseOpRef
    return .pure dst ty op (← listOf "(" ")" parseAtom)
  | "load" =>
    let op ← parseOpRef
    return .load dst ty op (← listOf "(" ")" parseAtom)
  | "swap" =>
    let s ← get
    unless (s.types[ty.toNat]?.bind TyNode.stored?).isSome do
      P.fail "the result of swap is declared Empty+A"
    let op ← parseOpRef
    let (args, new) ← parseSwapArgs
    return .swap dst ty op args new
  | "check" => return .check dst ty (← parseCheck)
  | k => P.fail s!"expected pure, load, swap or check, found '{k}'"

/-- `hand(x, ...)` after an `end`; `hand` is a keyword there. -/
def parseHand : P (Array VarId) := do
  if ← isKw "hand" then
    advance
    (← listOf "(" ")" ident).mapM varRef
  else pure #[]

def parseEdge : P Edge := do
  match ← ident with
  | "jump" => return .jump (← parseTarget)
  | "case" =>
    let a ← parseAtom
    return .case a (← parseArms)
  | "call" =>
    let slot := (← isKw "dispatch") && (← peekAt 1) matches .ident _
    if slot then advance
    let op ← parseOpRef
    let args ← listOf "(" ")" parseAtom
    expectSym "@"
    let loc ← parseLoc
    return .call (if slot then .slot op else .op op) args loc (← parseArms)
  | "ask" =>
    let op ← parseOpRef
    let args ← listOf "(" ")" parseAtom
    expectSym "@"
    let loc ← parseLoc
    return .ask op args loc (← parseArms)
  | "park" =>
    let a ← parseAtom
    expectSym "{"
    expectKw "resume"
    expectSym "("
    let z ← varDef (← ident)
    expectSym ")"
    expectSym "->"
    let t1 ← parseTarget
    expectSym ","
    expectKw "stop"
    expectSym "("
    let r ← varDef (← ident)
    expectSym ")"
    expectSym "->"
    let t2 ← parseTarget
    let t3 ← if ← isSym "," then
        advance
        expectKw "deep"
        expectSym "->"
        pure (some (← parseTarget))
      else pure none
    expectSym "}"
    return .park a z t1 r t2 t3
  | "end" =>
    match ← ident with
    | "ok" =>
      let vals ← listOf "(" ")" parseAtom
      return .endOk vals (← parseHand)
    | "fault" =>
      expectSym "("
      let a ← parseAtom
      expectSym ")"
      return .endFault a (← parseHand)
    | "stop" =>
      expectSym "("
      let a ← parseAtom
      expectSym ")"
      return .endStop a (← parseHand)
    | k => P.fail s!"expected ok, fault or stop, found '{k}'"
  | k => P.fail s!"expected a statement or an edge, found '{k}'"

def parseBlock : P (BlockId × Block) := do
  let name ← ident
  let b ← blockRef name
  let params ← listOf "(" ")" do
    let x ← varDef (← ident)
    expectSym ":"
    return (x, ← parseTy)
  expectSym ":"
  let mut stmts := #[]
  for _ in [:(← tokenBudget)] do
    unless (← peekAt 1) == .sym ":" do break
    stmts := stmts.push (← parseStmt)
  let edge ← parseEdge
  return (b, { name, params, stmts, edge })

def Edge.mapTargets (f : BlockId → BlockId) : Edge → Edge
  | .jump t => .jump { t with block := f t.block }
  | .case a arms => .case a (arms.map fun r => { r with target.block := f r.target.block })
  | .call c xs l arms => .call c xs l (arms.map fun r => { r with target.block := f r.target.block })
  | .ask o xs l arms => .ask o xs l (arms.map fun r => { r with target.block := f r.target.block })
  | .park a z t1 r t2 t3 =>
    .park a z { t1 with block := f t1.block } r { t2 with block := f t2.block } (t3.map fun t => { t with block := f t.block })
  | e => e

def parseTypeParams : P (Array TypeParam) := do
  if ← isSym "[" then
    listOf "[" "]" do
      let name ← ident
      unless ← isSym ":" do return { name, bounds := #[] }
      advance
      let mut bounds := #[← parseTy]
      for _ in [:(← tokenBudget)] do
        unless ← isSym "&" do break
        advance
        bounds := bounds.push (← parseTy)
      return { name, bounds }
  else return #[]

/-- Calls whose callee names a variable of the entry become `Callee.var`. -/
def fixCallees (defined : HashMap String Unit) (vars : HashMap String VarId) (e : Edge) : Edge :=
  match e with
  | .call (.op r) xs l arms =>
    match r.args.isEmpty, defined[r.name]?, vars[r.name]? with
    | true, some _, some x => .call (.var x) xs l arms
    | _, _, _ => e
  | e => e

def parseEntry : P (Entry × HashMap String VarId) := do
  modify fun s => { s with vars := #[], varMap := {}, defined := {}, blkMap := {}, blkNames := #[] }
  let name ← ident
  let typeParams ← parseTypeParams
  let inputs ← listOf "(" ")" parseTy
  expectSym "->"
  let outputs ← listOf "(" ")" parseTy
  let blocks ← braced parseBlock
  if blocks.isEmpty then P.fail s!"entry {name} has no block"
  let s ← get
  -- Renumber blocks by position.
  let mut pos : Array BlockId := Array.replicate s.blkNames.size noRef
  for h : k in [0:blocks.size] do
    let b := blocks[k].1
    if pos[b.toNat]? != some noRef then P.fail s!"block {blocks[k].2.name} is defined twice in {name}"
    pos := pos.setIfInBounds b.toNat (UInt32.ofNat k)
  for b in pos, n in s.blkNames do
    if b == noRef then P.fail s!"block {n} is not defined in {name}"
  let fix := fun (b : BlockId) => pos[b.toNat]?.getD noRef
  let fixed := blocks.map fun (_, blk) =>
    { blk with edge := fixCallees s.defined s.varMap (blk.edge.mapTargets fix) }
  return ({ name, typeParams, inputs, outputs, blocks := fixed, vars := s.vars }, s.varMap)

/-! ## Σ declarations -/

def parseIdxList : P (Array UInt32) := listOf "[" "]" natLit

def parseFactArg : P RawArg := do
  if ← isSym "@" then
    advance
    let s ← ident
    return .read s (← parseTyArgs) (← listOf "(" ")" parseRawAtom)
  match ← parseRawAtom with
  | .inl n => return .name n
  | .inr l => return .lit l

/-- `q(args)`, or one slot read `@s(...)` alone (`pred` empty). -/
def parseRawFact : P (String × Array RawArg) := do
  if ← isSym "@" then return ("", #[← parseFactArg])
  let pred ← ident
  return (pred, ← listOf "(" ")" parseFactArg)

/-- `k` and then `item`, or `none`. -/
def after {α : Type} (k : String) (none : α) (item : P α) : P α := do
  if ← isKw k then advance; item else return none

def parseStr : P String := do
  match ← peek with
  | .str s => advance; return s
  | t => P.fail s!"expected a string, found {t.show}"

def parseTypeDecl : P TypeDecl := do
  let name ← ident
  let params ← if ← isSym "[" then listOf "[" "]" ident else pure #[]
  expectSym "="
  match ← peek with
  | .ident "class" =>
    advance
    let (base, baseArgs) ← after "extends" (none, #[]) do return (some (← ident), ← parseTyArgs)
    let bound ← after "bound" false (pure true)
    return .cls name base params bound baseArgs (← after "implements" #[] parseTyArgs)
  | .ident "interface" =>
    advance
    return .iface name params (← after "extends" #[] parseTyArgs)
  | .ident "enum" =>
    unless params.isEmpty do P.fail "an enum without payloads takes no type parameters"
    advance
    let isOpen ← after "open" false (pure true)
    let cases ← listOf "{" "}" do
      let tag ← ident
      expectSym "="
      let some (.int v) ← parseLit | P.fail "expected a number"
      return (tag, v)
    return .enum name isOpen cases
  | _ => return .data name params (← parseTy)

def parseStorage : P Storage := do
  let name ← ident
  let targs ← parseTyArgs
  let locators ← listOf "(" ")" parseTy
  expectSym ":"
  let content ← parseTy
  let mut access := Access.readWrite
  let mut shared := false
  if ← isKw "ro" then advance; access := .read
  if ← isKw "shared" then advance; shared := true
  let pres ← parsePres
  let wpres ← after "write" [] parsePres
  let empty ← if ← isKw "empty" then advance; pure (some (← ident)) else pure none
  return { name, targs, locators, content, access, shared, pres, wpres, empty }

def parsePrim : P PrimDecl := do
  let name ← ident
  let targs ← parseTyArgs
  let params ← listOf "(" ")" parseTy
  expectSym "->"
  let result ← parseTy
  return { name, targs, params, result, pres := ← parsePres }

def parseInst : P Inst := do
  let name ← ident
  let targs ← parseTyArgs
  let inputs ← listOf "(" ")" parseTy
  expectSym "->"
  return { name, targs, inputs, outputs := ← listOf "(" ")" parseTy }

def parseImpl : P Impl := do
  let owner ← ident
  expectSym ":"
  let key ← ident
  expectSym "="
  return { owner, key, entry := ← ident }

def parseUnit : P UnitRef := do
  let name ← parseStr
  expectKw "at"
  let print ← parseStr
  return { name, print, names := ← listOf "[" "]" ident }

def parseDecl : P DeclInfo := do
  let name ← ident
  let form ← match ← ident with
    | "concrete" => pure DeclForm.concrete
    | "abstract" => pure .abstract
    | "interface" => pure .interface
    | k => P.fail s!"expected concrete, abstract or interface, found '{k}'"
  let outer ← after "in" none (some <$> ident)
  let required ← after "required" #[] <| listOf "[" "]" do
    let name ← ident
    return { name, loc := ← if ← isSym "@" then advance; parseLoc else pure .none }
  expectKw "at"
  return { name, form, outer, required, print := ← parseStr }

def parseProperty : P HostProperty := do
  let owner ← ident
  expectSym ":"
  let name ← parseStr
  let #[usage, hint] ← parseIdxList | P.fail "expected [usage, hint]"
  let text ← if ← isKw "auto" then advance; pure none else some <$> parseStr
  let kind ← after "kind" none (some <$> natLit)
  let className ← after "named" "" parseStr
  let parts ← after "parts" #[] <| listOf "[" "]" do
    let start ← parseStr
    let cases ← listOf "{" "}" do
      let key ← parseStr
      expectSym "="
      let some (.int n) ← parseLit | P.fail "expected a number"
      return (key, n)
    return (start, cases)
  let numbers ← after "numbers" #[] <| listOf "[" "]" do
    let some (.float bits) ← parseLit | P.fail "expected a float"
    return bits
  return { owner, name, usage, hint, text, kind, className, parts, numbers }

def parseSignal : P HostSignal := do
  let owner ← ident
  expectSym ":"
  let name ← ident
  let names ← listOf "(" ")" ident
  expectSym ":"
  let type ← parseTy
  expectSym "@"
  return { owner, name, names, type, loc := ← parseLoc }

def parseRpc : P HostRpc := do
  let owner ← ident
  expectSym ":"
  let name ← ident
  let mode ← natLit
  let callLocal ← after "local" none do
    let some (.bool b) ← parseLit | P.fail "expected a boolean"
    return some b
  let transferMode ← after "transfer" none (some <$> natLit)
  let channel ← after "channel" none do
    let some (.int i) ← parseLit | P.fail "expected a channel number"
    return some i
  return { owner, name, mode, callLocal, transferMode, channel }

def parseRequest : P Request := do
  let name ← ident
  let targs ← parseTyArgs
  let params ← listOf "(" ")" parseTy
  let take ← if ← isKw "take" then advance; parseIdxList else pure #[]
  let borrows ← if ← isKw "borrow" then advance; parseIdxList else pure #[]
  let yields ← if ← isKw "yields" then advance; pure true else pure false
  let releases ← if ← isKw "releases" then advance; pure true else pure false
  let fails ← if ← isKw "fails" then advance; pure (some (← ident)) else pure none
  let enters ← after "enters" none (some <$> ident)
  let pres ← parsePres
  let replies ← braced do
    let tag ← ident
    let payload ← listOf "(" ")" parseTy
    -- A marker, not the tag of the next reply.
    let kind ← match ← peek, ← peekAt 1 with
      | .ident "fault", t => if t == .sym "(" then pure .normal else do advance; pure ReplyKind.fault
      | .ident "stop", t => if t == .sym "(" then pure .normal else do advance; pure ReplyKind.stop
      | _, _ => pure .normal
    return { tag, payload, kind }
  return { name, targs, params, take, borrows, yields, releases, fails, enters, pres, replies }

def parseContract : P Contract := do
  let name ← ident
  let typeParams ← parseTypeParams
  let inputs ← listOf "(" ")" parseTy
  expectSym "->"
  let outputs ← listOf "(" ")" parseTy
  let mut ctxs := [ExecCtx.sync, .run]
  if ← isKw "ctx" then
    advance
    ctxs := []
    for _ in [:(← tokenBudget)] do
      match ← peek with
      | .ident "sync" => advance; ctxs := ctxs ++ [.sync]
      | .ident "run" => advance; ctxs := ctxs ++ [.run]
      | _ => break
    if ctxs.isEmpty then P.fail "expected sync or run after ctx"
    if ctxs == [.run, .sync] then ctxs := [.sync, .run]
  let final ← if ← isKw "final" then advance; pure true else pure false
  let slot ← after "slot" false (pure true)
  let delta ← if ← isKw "delta" then
      advance
      match ← peek with
      | .int 0 => advance; pure (some false)
      | .int 1 => advance; pure (some true)
      | t => P.fail s!"expected 0 or 1, found {t.show}"
    else pure none
  let version ← if ← isKw "version" then advance; pure (some (← ident)) else pure none
  let pres ← parsePres
  let exits ← braced do
    let kind ← match ← ident with
      | "ok" => pure ExitKind.ok
      | "fault" => pure ExitKind.fault
      | "stop" => pure ExitKind.stop
      | k => P.fail s!"expected ok, fault or stop, found '{k}'"
    return { kind }
  return { name, typeParams, inputs, outputs, ctxs, final, slot, delta, version, pres, exits }

def parseRawBlockContract : P RawBlockContract := do
  let line := ((← get).toks[(← get).pos]?.map (·.2)).getD 0
  let entry ← ident
  let block ← ident
  let uses ← if ← isKw "uses" then advance; listOf "[" "]" ident else pure #[]
  let facts ← if ← isKw "facts" then advance; listOf "[" "]" parseRawFact else pure #[]
  let borrows ← after "borrows" #[] <| listOf "[" "]" do
    let x ← ident
    match ← ident with
    | "of" => return (x, .inl (← ident))
    | "slot" => return (x, .inr .slot)
    | "caller" => return (x, .inr .caller)
    | k => P.fail s!"expected of, slot or caller, found '{k}'"
  return { entry, block, uses, facts, borrows, line }

/-- Resolves names a block contract line uses inside its entry. -/
def resolveBlockContract (r : RawBlockContract) (e : Entry) (vm : HashMap String VarId) :
    Except String Entry := do
  let some k := e.blocks.findFinIdx? (·.name == r.block)
    | throw s!"line {r.line}: no block {r.block} in {r.entry}"
  let mut vars := e.vars
  let mut vm := vm
  -- A name the entry never mentions gets a fresh variable, which no block defines.
  let res (vars : Array String) (vm : HashMap String VarId) (n : String) :
      VarId × Array String × HashMap String VarId :=
    match vm[n]? with
    | some x => (x, vars, vm)
    | none => (UInt32.ofNat vars.size, vars.push n, vm.insert n (UInt32.ofNat vars.size))
  let mut facts := #[]
  for (pred, args) in r.facts do
    let mut out := #[]
    for a in args do
      match a with
      | .lit l => out := out.push (CArg.lit l)
      | .name n =>
        let (x, v', m') := res vars vm n
        vars := v'; vm := m'
        out := out.push (CArg.var x)
      | .read s targs locs =>
        let mut ls := #[]
        for l in locs do
          match l with
          | .inr l => ls := ls.push (Atom.lit l)
          | .inl n =>
            let (x, v', m') := res vars vm n
            vars := v'; vm := m'
            ls := ls.push (Atom.var x)
        out := out.push (CArg.read s targs ls)
    facts := facts.push { pred, args := out : Fact }
  let mut uses := #[]
  for n in r.uses do
    let (x, v', m') := res vars vm n
    vars := v'; vm := m'
    uses := uses.push x
  let mut borrows := #[]
  for (n, lender) in r.borrows do
    let (x, v', m') := res vars vm n
    vars := v'; vm := m'
    match lender with
    | .inr lender => borrows := borrows.push { var := x, lender }
    | .inl h =>
      let (y, v', m') := res vars vm h
      vars := v'; vm := m'
      borrows := borrows.push { var := x, lender := .held y }
  let blk := e.blocks[k]
  unless blk.contract.isEmpty do throw s!"line {r.line}: block {r.block} of {r.entry} has two contracts"
  let blocks := e.blocks.setIfInBounds k { blk with contract := { uses, facts, borrows } }
  return { e with blocks, vars }

/-! ## Linking op references -/

/-- A row's name and type arguments. -/
abbrev RowKey := String × Array TyId

/-- The position of each row by its key, the first one where a key repeats. -/
def keyIndex (keys : Array RowKey) : HashMap RowKey UInt32 := Id.run do
  let mut m : HashMap RowKey UInt32 := {}
  for h : i in [0:keys.size] do
    if !(m.contains keys[i]) then m := m.insert keys[i] (UInt32.ofNat i)
  return m

def Program.link (p : Program) : Program :=
  let named (xs : Array String) : Array RowKey := xs.map (·, #[])
  let prims := keyIndex (named (Prim.all.map Prim.name) ++ p.prims.map fun q => (q.name, q.targs))
  let stores := keyIndex (p.storages.map fun s => (s.name, s.targs))
  let reqs := keyIndex (p.requests.map fun r => (r.name, r.targs))
  let ents := keyIndex (named (p.entries.map (·.name)))
  let slots := keyIndex (named (p.contracts.map (·.name)))
  let byName (m : HashMap RowKey UInt32) (o : OpRef) : OpRef := { o with ref := m[(o.name, (#[] : Array TyId))]?.getD noRef }
  -- Type arguments that no row has link the row without any, which admission then refuses. An
  -- entry's and a slot's pick a row of `insts`, not the entry.
  let r (m : HashMap RowKey UInt32) (o : OpRef) : OpRef := match m[(o.name, o.args)]? with
    | some ref => { o with ref }
    | none => byName m o
  let stmt : Stmt → Stmt
    | .pure x t o as => .pure x t (r prims o) as
    | .load x t o as => .load x t (r stores o) as
    | .swap x t o as n => .swap x t (r stores o) as n
    | .check x t f => .check x t f
  let edge : Edge → Edge
    | .call (.op o) xs l arms => .call (.op (byName ents o)) xs l arms
    | .call (.slot o) xs l arms => .call (.slot (byName slots o)) xs l arms
    | .ask o xs l arms => .ask (r reqs o) xs l arms
    | e => e
  { p with entries := p.entries.map fun e =>
      { e with blocks := e.blocks.map fun b =>
          { b with stmts := b.stmts.map stmt, edge := edge b.edge } } }

/-- `sig` with the row that comes next, of the type declarations or of Σ;
`none` where something else comes. -/
def parseSigmaRow (sig : Program) : P (Option Program) := do
  match ← peek, ← peekAt 1 with
  | .ident "call", .ident "direct" => advance; advance; return some { sig with callPres := ← parsePres }
  | .ident "home", .str _ =>
    if sig.home.isSome then P.fail "a program has one home"
    advance
    return some { sig with home := some { path := ← parseStr, root := ← ident } }
  | .ident "unit", .str _ => advance; return some { sig with units := sig.units.push (← parseUnit) }
  | .ident "decl", .ident _ => advance; return some { sig with decls := sig.decls.push (← parseDecl) }
  | .ident "property", .ident _ => advance; return some { sig with properties := sig.properties.push (← parseProperty) }
  | .ident "signal", .ident _ => advance; return some { sig with signals := sig.signals.push (← parseSignal) }
  | .ident "rpc", .ident _ => advance; return some { sig with rpcs := sig.rpcs.push (← parseRpc) }
  | .ident "type", .ident _ => advance; return some { sig with typeDecls := sig.typeDecls.push (← parseTypeDecl) }
  | .ident "prim", .ident _ => advance; return some { sig with prims := sig.prims.push (← parsePrim) }
  | .ident "storage", .ident _ => advance; return some { sig with storages := sig.storages.push (← parseStorage) }
  | .ident "request", .ident _ => advance; return some { sig with requests := sig.requests.push (← parseRequest) }
  | .ident "contract", .ident _ => advance; return some { sig with contracts := sig.contracts.push (← parseContract) }
  | .ident "inst", .ident _ => advance; return some { sig with insts := sig.insts.push (← parseInst) }
  | .ident "impl", .ident _ => advance; return some { sig with impls := sig.impls.push (← parseImpl) }
  | _, _ => return none

def emptyProgram : Program :=
  { types := #[], typeDecls := #[], storages := #[], requests := #[], contracts := #[], entries := #[] }

def parseProgram : P Program := do
  let mut sig := emptyProgram
  let mut raws := #[]
  let mut entries := #[]
  for _ in [:(← tokenBudget)] do
    if let some next ← parseSigmaRow sig then sig := next
    else match ← peek, ← peekAt 1 with
    | .eof, _ => break
    | .ident "block", .ident _ => advance; raws := raws.push (← parseRawBlockContract)
    | _, _ => entries := entries.push (← parseEntry)
  for r in raws do
    let some k := entries.findFinIdx? (·.1.name == r.entry)
      | P.fail s!"line {r.line}: no entry {r.entry}"
    let (e, m) := entries[k]
    match resolveBlockContract r e m with
    | .ok e => entries := entries.setIfInBounds k (e, m)
    | .error msg => throw msg
  -- A hand-written unit can declare storage without reading it. Its class
  -- still needs the layout of the cell, just as after Core-E completion.
  -- A storage result is not storable. Leave such a declaration to
  -- checkStorages instead of inventing an ill-formed nested sum.
  for st in sig.storages do
    unless ((← get).types[st.content.toNat]?.bind TyNode.stored?).isSome do
      discard <| intern (.stored st.content)
  let s ← get
  return Program.link { sig with types := s.types, entries := entries.map Prod.fst }

def parse (text : String) : Except String Program := do
  let toks ← lex text
  let (p, _) ← parseProgram.run { toks }
  return p

/-! ## Printer -/

def Role.show : Role → String
  | .func => "func"
  | .init => "init"
  | .default i => s!"default{i}"
  | .getter => "getter"
  | .setter => "setter"
  | .annotation i => s!"annotation{i}"

def Loc.show : Loc → String
  | .none => "ℓ"
  | .code decl role spot => s!"{decl}#{(role.map Role.show).getD "decl"}_" ++ match spot with
    | .node id => toString id
    | .name id => s!"{id}_name"
    | .operator id i => s!"{id}_{i}"

def showLit : Lit → String
  | .int v => toString v.toInt
  | .float b => hexBits b
  | .bool b => if b then "true" else "false"
  | .none => "None"
  | .str s => quote s
  | .name s => "&" ++ quote s
  | .path s => "^" ++ quote s
  | .loc l => l.show

def commas (xs : List String) : String := ", ".intercalate xs

/-- An object's id as the runs of the tests write it: `ref9` is the `RefCounted`
object whose id has 9 below the bit that says so. -/
def showObject (id : UInt64) : String :=
  if isCounted id then s!"ref{id - 0x8000000000000000}" else s!"obj{id}"

/-- A value as the runs of the tests write it: `obj9@2` is object 9 with
binding 2, `obj9@2:script.C` the same where the run says the binding's class, `#4` a task or another entity by its identity, and a `float` its
bits. -/
def Value.show : Value → String := go false
where
  /-- `items`: a product's items without its parentheses. -/
  go (items : Bool) : Value → String
    | .int v => toString v.toInt
    | .bool b => toString b
    | .obj o => showObject o
    | .bound o b n => s!"{showObject o}@{b}{if n.isEmpty then "" else ":" ++ n}"
    | .fault n => s!"fault{n}"
    | .reason n => s!"reason{n}"
    | .site => "site"
    | .ticket n => s!"ticket{n}"
    | .ctx .sync i => s!"sync({i})"
    | .ctx .run t => s!"run(#{t})"
    | .unit => "()"
    | .empty => "Empty"
    | .full v => s!"Full({go false v})"
    | .float b => hexBits b
    | .text .string s => quote s
    | .text .name s => "&" ++ quote s
    | .text .path s => "^" ++ quote s
    | .handle n => s!"#{n}"
    | .engine t ws => t ++ "{" ++ commas (ws.map toString) ++ "}"
    | .pair a b =>
      let all := go false a ++ if b == .unit then "" else ", " ++ go true b
      if items then all else "(" ++ all ++ ")"
    | .node none w => go false w
    | .node (some t) payload | .arm t payload => if payload == .unit then t else t ++ "(" ++ go true payload ++ ")"
    | .variant v => s!"Variant({go false v})"
    | .seg v => "Seg[" ++ (if v == .unit then "" else go true v) ++ "]"
    | .type t => s!"type {t}"

def showPArg : PArg → String
  | .arg i => s!"#{i}"
  | .lit l => showLit l

/-- `[a, b]`, or nothing where `xs` is empty. -/
def showArgs {α : Type} (f : α → String) (xs : Array α) : String :=
  if xs.isEmpty then "" else "[" ++ commas (xs.toList.map f) ++ "]"

def showLeaf (ty : TyId → String) : PLeaf → String
  | .val a => showPArg a
  | .read s ts ls => "@" ++ s ++ showArgs ty ts ++ "(" ++ commas (ls.map showPArg) ++ ")"

def showPres (ty : TyId → String) (prs : List Pre) : String :=
  String.join <| prs.map fun pr =>
    let t := commas (pr.args.map (showLeaf ty))
    s!" pre {if pr.check.isEmpty then t else pr.check ++ "(" ++ t ++ ")"} else {pr.fault}"

/-- A fact, with variables named by `v`. -/
def showFact (ty : TyId → String) (v : VarId → String) (f : Fact) : String :=
  let atom : Atom → String
    | .var x => v x
    | .lit l => showLit l
  let carg : CArg → String
    | .var x => v x
    | .lit l => showLit l
    | .read s ts ls => "@" ++ s ++ showArgs ty ts ++ "(" ++ commas (ls.toList.map atom) ++ ")"
  if f.pred.isEmpty then commas (f.args.toList.map carg)
  else f.pred ++ "(" ++ commas (f.args.toList.map carg) ++ ")"

def showIdx (xs : Array UInt32) : String := "[" ++ commas (xs.toList.map toString) ++ "]"

def showTypeDecl (ty : TyId → String) (d : TypeDecl) : String :=
  let types (k : String) (ts : Array TyId) := if ts.isEmpty then "" else k ++ showArgs ty ts
  match d with
  | .cls n base ps bd baseArgs ifaces =>
    s!"type {n}{showArgs id ps} = class" ++ (match base with
      | some b => " extends " ++ b ++ showArgs ty baseArgs
      | none => "") ++ (if bd then " bound" else "") ++ types " implements " ifaces
  | .iface n ps parents => s!"type {n}{showArgs id ps} = interface" ++ types " extends " parents
  | .data n ps body => s!"type {n}{showArgs id ps} = {ty body}"
  | .enum n isOpen cases =>
    let body := commas (cases.toList.map fun (t, v) => s!"{t} = {v.toInt}")
    s!"type {n} = enum" ++ (if isOpen then " open" else "") ++ (if cases.isEmpty then " { }" else " { " ++ body ++ " }")

def showDecl (d : DeclInfo) : String :=
  let form := match d.form with
    | .concrete => "concrete"
    | .abstract => "abstract"
    | .interface => "interface"
  s!"decl {d.name} {form}{(d.outer.map (" in " ++ ·)).getD ""}" ++
    (if d.required.isEmpty then "" else s!" required [{commas (d.required.toList.map member)}]") ++ s!" at {quote d.print}"
where
  member (r : Required) : String := r.name ++ if r.loc = .none then "" else " @" ++ r.loc.show

def showStorage (ty : TyId → String) (s : Storage) : String :=
  s!"storage {s.name}{showArgs ty s.targs}({commas (s.locators.toList.map ty)}): {ty s.content}" ++
    (if s.access == .read then " ro" else "") ++ (if s.shared then " shared" else "") ++ showPres ty s.pres ++
    (if s.wpres.isEmpty then "" else " write" ++ showPres ty s.wpres) ++ ((s.empty.map (" empty " ++ ·)).getD "")

def showTypeParams (ty : TyId → String) : Array TypeParam → String := showArgs fun x =>
  if x.bounds.isEmpty then x.name else x.name ++ ": " ++ " & ".intercalate (x.bounds.toList.map ty)

def showContract (ty : TyId → String) (c : Contract) : String :=
  let tys (xs : Array TyId) := commas (xs.toList.map ty)
  s!"contract {c.name}{showTypeParams ty c.typeParams}({tys c.inputs}) -> ({tys c.outputs})" ++
    (match c.ctxs with
      | [.sync] => " ctx sync"
      | [.run] => " ctx run"
      | _ => "") ++ (if c.final then " final" else "") ++ (if c.slot then " slot" else "") ++
    (match c.delta with
      | some d => if d then " delta 1" else " delta 0"
      | none => "") ++ ((c.version.map (" version " ++ ·)).getD "") ++ showPres ty c.pres ++
    " {" ++ String.join (c.exits.toList.map (" " ++ ·.kind.tag)) ++ " }"

/-- The rows of `name` that a program takes from another unit or gives to one, as text:
its type, its contract and its storage families. -/
def Program.rowsNamed (p : Program) (name : String) : List String :=
  let ty := showTy p.types
  (p.typeDecls.toList.filter (·.name == name)).map (showTypeDecl ty) ++ (p.decls.toList.filter (·.name == name)).map showDecl ++
    (p.contracts.toList.filter (·.name == name)).map (showContract ty) ++
    (p.storages.toList.filter (·.name == name)).map (showStorage ty)

def Program.print (p : Program) : String := Id.run do
  let ty := showTy p.types
  let tys (xs : Array TyId) := commas (xs.toList.map ty)
  let targs := showArgs ty
  let mut out := ""
  if let some h := p.home then out := out ++ s!"home {quote h.path} {h.root}\n"
  for u in p.units do
    out := out ++ s!"unit {quote u.name} at {quote u.print} [{commas u.names.toList}]\n"
  for d in p.typeDecls do
    out := out ++ showTypeDecl ty d ++ "\n"
  for d in p.decls do
    out := out ++ showDecl d ++ "\n"
  for q in p.prims do
    out := out ++ s!"prim {q.name}{targs q.targs}({tys q.params}) -> {ty q.result}{showPres ty q.pres}\n"
  for s in p.storages do
    out := out ++ showStorage ty s ++ "\n"
  for r in p.requests do
    out := out ++ s!"request {r.name}{targs r.targs}({tys r.params})"
    if !r.take.isEmpty then out := out ++ " take " ++ showIdx r.take
    if !r.borrows.isEmpty then out := out ++ " borrow " ++ showIdx r.borrows
    if r.yields then out := out ++ " yields"
    if r.releases then out := out ++ " releases"
    if let some k := r.fails then out := out ++ s!" fails {k}"
    if let some k := r.enters then out := out ++ s!" enters {k}"
    out := out ++ showPres ty r.pres
    out := out ++ " {"
    for y in r.replies do
      out := out ++ s!" {y.tag}({tys y.payload})"
      match y.kind with
      | .normal => pure ()
      | .fault => out := out ++ " fault"
      | .stop => out := out ++ " stop"
    out := out ++ " }\n"
  if !p.callPres.isEmpty then out := out ++ "call direct" ++ showPres ty p.callPres ++ "\n"
  let fact (vars : Array String) (f : Fact) : String := showFact ty (fun x => vars[x.toNat]?.getD s!"?{x}") f
  for c in p.contracts do
    out := out ++ showContract ty c ++ "\n"
  for i in p.insts do
    out := out ++ s!"inst {i.name}{targs i.targs}({tys i.inputs}) -> ({tys i.outputs})\n"
  for i in p.impls do
    out := out ++ s!"impl {i.owner}: {i.key} = {i.entry}\n"
  for x in p.properties do
    let text := (x.text.map quote).getD "auto"
    out := out ++ s!"property {x.owner}: {quote x.name} [{x.usage}, {x.hint}] {text}"
    if let some k := x.kind then out := out ++ s!" kind {k}"
    if !x.className.isEmpty then out := out ++ " named " ++ quote x.className
    if !x.parts.isEmpty then
      let parts := x.parts.toList.map fun (start, cases) =>
        quote start ++ " {" ++ commas (cases.toList.map fun (key, n) => s!"{quote key} = {n}") ++ "}"
      out := out ++ " parts [" ++ commas parts ++ "]"
    if !x.numbers.isEmpty then out := out ++ " numbers [" ++ commas (x.numbers.toList.map hexBits) ++ "]"
    out := out ++ "\n"
  for x in p.signals do
    out := out ++ s!"signal {x.owner}: {x.name}({commas x.names.toList}): {ty x.type} @{x.loc.show}\n"
  for x in p.rpcs do
    out := out ++ s!"rpc {x.owner}: {x.name} {x.mode}"
    if let some b := x.callLocal then out := out ++ s!" local {b}"
    if let some m := x.transferMode then out := out ++ s!" transfer {m}"
    if let some i := x.channel then out := out ++ s!" channel {i}"
    out := out ++ "\n"
  for e in p.entries do
    let v := fun (x : VarId) => e.vars[x.toNat]?.getD s!"?{x}"
    for b in e.blocks do
      let c := b.contract
      if !c.isEmpty then
        out := out ++ s!"block {e.name} {b.name}"
        if !c.uses.isEmpty then out := out ++ " uses [" ++ commas (c.uses.toList.map v) ++ "]"
        if !c.facts.isEmpty then out := out ++ " facts [" ++ commas (c.facts.toList.map (fact e.vars)) ++ "]"
        if !c.borrows.isEmpty then
          out := out ++ " borrows [" ++ commas (c.borrows.toList.map fun l => v l.var ++ match l.lender with
            | .slot => " slot"
            | .held x => " of " ++ v x
            | .caller => " caller") ++ "]"
        out := out ++ "\n"
  let mut first := out.isEmpty
  for e in p.entries do
    if !first then out := out ++ "\n"
    first := false
    let v := fun (x : VarId) => e.vars[x.toNat]?.getD s!"?{x}"
    let atom : Atom → String
      | .var x => v x
      | .lit l => showLit l
    let atoms (xs : Array Atom) := commas (xs.toList.map atom)
    let hand (h : Array VarId) := if h.isEmpty then "" else s!" hand({commas (h.toList.map v)})"
    let blockName := fun (b : BlockId) => (e.blocks[b.toNat]?.map (·.name)).getD s!"?{b}"
    let target (t : Target) := s!"{blockName t.block}({atoms t.args})"
    let opref (o : OpRef) := o.name ++ targs o.args
    let arms (xs : Array Arm) : String :=
      if xs.isEmpty then " { }\n" else
      " {\n" ++ String.join (xs.toList.map fun r =>
        s!"        {r.tag}({commas (r.binds.toList.map v)}) -> {target r.target}\n") ++ "    }\n"
    out := out ++ s!"{e.name}{showTypeParams ty e.typeParams}({commas (e.inputs.toList.map ty)}) -> ({commas (e.outputs.toList.map ty)}) \{\n"
    for b in e.blocks do
      out := out ++ s!"{b.name}({commas (b.params.toList.map fun (x, t) => v x ++ ": " ++ ty t)}):\n"
      for s in b.stmts do
        match s with
        | .pure x t o as => out := out ++ s!"    {v x}: {ty t} = pure {opref o}({atoms as})\n"
        | .load x t o as => out := out ++ s!"    {v x}: {ty t} = load {opref o}({atoms as})\n"
        | .swap x t o as n =>
          let last := match n with
            | none => "Empty"
            | some a => s!"Full({atom a})"
          let all := if as.isEmpty then last else atoms as ++ ", " ++ last
          out := out ++ s!"    {v x}: {ty t} = swap {opref o}({all})\n"
        | .check x t f => out := out ++ s!"    {v x}: {ty t} = check {showFact ty v f}\n"
      match b.edge with
      | .jump t => out := out ++ s!"    jump {target t}\n"
      | .case a xs => out := out ++ s!"    case {atom a}" ++ arms xs
      | .call c xs l ys =>
        let callee := match c with
          | .op o => opref o
          | .slot o => "dispatch " ++ opref o
          | .var x => v x
        out := out ++ s!"    call {callee}({atoms xs}) @{l.show}" ++ arms ys
      | .ask o xs l ys => out := out ++ s!"    ask {opref o}({atoms xs}) @{l.show}" ++ arms ys
      | .park a z t1 r t2 t3 =>
        let deep := match t3 with
          | some t => s!",\n        deep -> {target t}"
          | none => ""
        out := out ++ s!"    park {atom a} \{\n        resume({v z}) -> {target t1},\n        stop({v r}) -> {target t2}{deep}\n    }\n"
      | .endOk xs h => out := out ++ s!"    end ok({atoms xs})" ++ hand h ++ "\n"
      | .endFault a h => out := out ++ s!"    end fault({atom a})" ++ hand h ++ "\n"
      | .endStop a h => out := out ++ s!"    end stop({atom a})" ++ hand h ++ "\n"
    out := out ++ "}\n"
  return out

export Program (print)

end CoreK
