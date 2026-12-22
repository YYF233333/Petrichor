/-
Text form of Core-K programs: Σ declarations followed by entries.

The entry part follows the grammar of spec §8.2.2. The spec gives no concrete
syntax for types, literals, static arguments or Σ; the forms used here are this
implementation's. `print` emits one canonical layout and `parse` accepts any
whitespace, so a file in canonical layout reads back byte for byte.
-/
import Std.Data.HashMap
import CoreK.Syntax

namespace CoreK
open Std

/-! ## Lexer -/

inductive Tok where
  | ident (s : String)
  | int (v : Int)
  | float (s : String)
  | sym (s : String)
  | eof
  deriving Repr, BEq, Inhabited

def Tok.show : Tok → String
  | .ident s => s!"'{s}'"
  | .int v => s!"'{v}'"
  | .float s => s!"'{s}'"
  | .sym s => s!"'{s}'"
  | .eof => "end of input"

/-- Identifier characters as the front end lexes them, so a name it prints
reads back: ASCII letters, `_` and every non-ASCII character. Symbols are
therefore ASCII. The unknown source position `ℓ` is an identifier. -/
private def isIdStart (c : Char) : Bool := c.isAlpha || c == '_' || c.val ≥ 0x80
private def isIdChar (c : Char) : Bool := isIdStart c || c.isDigit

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
    else if c.isDigit || (c == '-' && cs[i+1]?.any Char.isDigit) then
      let j := digits (i + 1)
      if cs[j]? == some '.' && cs[j+1]?.any Char.isDigit then
        let k := digits (j + 1)
        out := out.push (.float (String.ofList (cs.extract i k).toList), line)
        i := k
      else
        let text := String.ofList (cs.extract i j).toList
        match text.toInt? with
        | some v => out := out.push (.int v, line)
        | none => return .error s!"line {line}: bad number {text}"
        i := j
    else if c == '-' && cs[i+1]? == some '>' then
      out := out.push (.sym "->", line)
      i := i + 2
    else if "()[]{},:=@&?#+.%".contains c then
      out := out.push (.sym (String.singleton c), line)
      i := i + 1
    else
      return .error s!"line {line}: unexpected character '{c}'"
  out := out.push (.eof, line)
  return .ok out

/-! ## Parser state -/

/-- A fact argument before names are resolved. -/
inductive RawArg where
  | pos (i : UInt32)
  | name (n : String)
  | lit (l : Lit)
  | read (s : String) (locs : Array (Sum String Lit))

/-- What a block contract line names before the entries are read. -/
structure RawBlockContract where
  entry : String
  block : String
  uses : Array String
  facts : Array (String × Array RawArg)
  borrows : Array String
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

private def parseTyAtomWith (child : P TyId) : P TyId := do
  match ← peek with
  | .ident n =>
    advance
    let args ← if ← isSym "[" then listOf "[" "]" child else pure #[]
    intern (.named n args)
  | .sym "(" => intern (.tuple (← listOf "(" ")" child))
  | .sym "{" =>
    let arms ← listOf "{" "}" do
      let tag ← ident
      let tys ← listOf "(" ")" child
      return (tag, tys)
    intern (.sum arms)
  | t => P.fail s!"expected a type, found {t.show}"

private def parsePostWith (child : P TyId) : P TyId := do
  let mut t ← parseTyAtomWith child
  for _ in [:(← tokenBudget)] do
    unless ← isSym "?" do break
    advance
    t ← intern (.option t)
  return t

def parseTy : P TyId := do go (← tokenBudget)
where
  go (fuel : Nat) : P TyId := do
    let fuel + 1 := fuel | P.fail "expected a type"
    match ← peek, ← peekAt 1 with
    | .ident "Empty", .sym "+" =>
      advance; advance
      intern (.emptyPlus (← go fuel))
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

private def isLocName (s : String) : Bool :=
  s == "ℓ" || match s.toList with
  | 'L' :: rest =>
    match (String.ofList rest).splitOn "_" with
    | [a, b, c] => [a, b, c].all fun p => !p.isEmpty && p.all Char.isDigit
    | _ => false
  | _ => false

def int64Lit (v : Int) : P Lit :=
  if -9223372036854775808 ≤ v && v < 9223372036854775808 then
    return .int (Int64.ofInt v)
  else P.fail s!"integer {v} does not fit in 64 bits"

def parseAtom : P Atom := do
  match ← peek with
  | .ident "true" => advance; return .lit (.bool true)
  | .ident "false" => advance; return .lit (.bool false)
  | .ident "None" => advance; return .lit .none
  | .ident s =>
    advance
    if isLocName s then return .lit (.loc s) else return .var (← varRef s)
  | .int v => advance; return .lit (← int64Lit v)
  | .float s => advance; return .lit (.float s)
  | t => P.fail s!"expected an atom, found {t.show}"

def parseLoc : P String := do
  match ← peek with
  | .ident s => if isLocName s then advance; return s else P.fail s!"expected a source position, found '{s}'"
  | t => P.fail s!"expected a source position, found {t.show}"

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

/-- An argument of a `check`: an atom, or a slot read `@s(atoms)`. -/
def parseCheckArg : P CArg := do
  if ← isSym "@" then
    advance
    let s ← ident
    return .read s (← listOf "(" ")" parseAtom)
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
    return .read s (← listOf "(" ")" parsePArg).toList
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
    unless s.types[ty.toNat]? matches some (.emptyPlus _) do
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
    let op ← parseOpRef
    let args ← listOf "(" ")" parseAtom
    expectSym "@"
    let loc ← parseLoc
    return .call (.op op) args loc (← parseArms)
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
      if ← isSym ":" then advance; return { name, bound := some (← parseTy) }
      return { name, bound := none }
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
  if ← isSym "#" then
    advance
    return .pos (← natLit)
  if ← isSym "@" then
    advance
    let s ← ident
    return .read s (← listOf "(" ")" parseAtomRaw)
  match ← parseAtomRaw with
  | .inl n => return .name n
  | .inr l => return .lit l
where
  parseAtomRaw : P (Sum String Lit) := do
    match ← peek with
    | .ident "true" => advance; return .inr (.bool true)
    | .ident "false" => advance; return .inr (.bool false)
    | .ident "None" => advance; return .inr .none
    | .ident s => advance; return if isLocName s then .inr (.loc s) else .inl s
    | .int v => advance; return .inr (← int64Lit v)
    | .float s => advance; return .inr (.float s)
    | t => P.fail s!"expected a fact argument, found {t.show}"

/-- `q(args)`, or one slot read `@s(...)` alone (`pred` empty). -/
def parseRawFact : P (String × Array RawArg) := do
  if ← isSym "@" then return ("", #[← parseFactArg])
  let pred ← ident
  return (pred, ← listOf "(" ")" parseFactArg)

def posFact (f : String × Array RawArg) : P Fact := do
  let args ← f.2.mapM fun
    | .pos i => pure (CArg.pos i)
    | .lit l => pure (CArg.lit l)
    | .name n => P.fail s!"contract facts name inputs by position (#i), not '{n}'"
    | .read s _ => P.fail s!"a contract precondition reads no slot, not {s}"
  return { pred := f.1, args }

def parseTypeDecl : P TypeDecl := do
  let name ← ident
  let params ← if ← isSym "[" then listOf "[" "]" ident else pure #[]
  expectSym "="
  if ← isKw "class" then
    advance
    let base ← if ← isKw "extends" then advance; pure (some (← ident)) else pure none
    let bound ← if ← isKw "bound" then advance; pure true else pure false
    return .cls name base params bound
  return .sum name params (← parseTy)

def parseStorage : P Storage := do
  let name ← ident
  let locators ← listOf "(" ")" parseTy
  expectSym ":"
  let content ← parseTy
  let mut access := Access.readWrite
  let mut shared := false
  if ← isKw "ro" then advance; access := .read
  if ← isKw "shared" then advance; shared := true
  let pres ← parsePres
  let empty ← if ← isKw "empty" then advance; pure (some (← ident)) else pure none
  return { name, locators, content, access, shared, pres, empty }

def parseRequest : P Request := do
  let name ← ident
  let params ← listOf "(" ")" parseTy
  let take ← if ← isKw "take" then advance; parseIdxList else pure #[]
  let borrows ← if ← isKw "borrow" then advance; parseIdxList else pure #[]
  let yields ← if ← isKw "yields" then advance; pure true else pure false
  let releases ← if ← isKw "releases" then advance; pure true else pure false
  let fails ← if ← isKw "fails" then advance; pure (some (← ident)) else pure none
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
  return { name, params, take, borrows, yields, releases, fails, pres, replies }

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
  let delta ← if ← isKw "delta" then
      advance
      match ← peek with
      | .int 0 => advance; pure (some false)
      | .int 1 => advance; pure (some true)
      | t => P.fail s!"expected 0 or 1, found {t.show}"
    else pure none
  let thread ← if ← isKw "thread" then advance; pure (some (← ident)) else pure none
  let version ← if ← isKw "version" then advance; pure (some (← ident)) else pure none
  let pre ← if ← isKw "pre" then advance; (← listOf "[" "]" parseRawFact).mapM posFact else pure #[]
  let effects ← if ← isKw "effects" then advance; listOf "[" "]" ident else pure #[]
  let exits ← braced do
    let kind ← match ← ident with
      | "ok" => pure ExitKind.ok
      | "fault" => pure ExitKind.fault
      | "stop" => pure ExitKind.stop
      | k => P.fail s!"expected ok, fault or stop, found '{k}'"
    return { kind }
  return { name, typeParams, inputs, outputs, ctxs, final, delta, thread, version, pre, exits, effects }

def parseRawBlockContract : P RawBlockContract := do
  let line := ((← get).toks[(← get).pos]?.map (·.2)).getD 0
  let entry ← ident
  let block ← ident
  let uses ← if ← isKw "uses" then advance; listOf "[" "]" ident else pure #[]
  let facts ← if ← isKw "facts" then advance; listOf "[" "]" parseRawFact else pure #[]
  let borrows ← if ← isKw "borrows" then advance; listOf "[" "]" ident else pure #[]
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
      | .pos i => out := out.push (CArg.pos i)
      | .lit l => out := out.push (CArg.lit l)
      | .name n =>
        let (x, v', m') := res vars vm n
        vars := v'; vm := m'
        out := out.push (CArg.var x)
      | .read s locs =>
        let mut ls := #[]
        for l in locs do
          match l with
          | .inr l => ls := ls.push (Atom.lit l)
          | .inl n =>
            let (x, v', m') := res vars vm n
            vars := v'; vm := m'
            ls := ls.push (Atom.var x)
        out := out.push (CArg.read s ls)
    facts := facts.push { pred, args := out : Fact }
  let mut uses := #[]
  for n in r.uses do
    let (x, v', m') := res vars vm n
    vars := v'; vm := m'
    uses := uses.push x
  let mut borrows := #[]
  for n in r.borrows do
    let (x, v', m') := res vars vm n
    vars := v'; vm := m'
    borrows := borrows.push x
  let blk := e.blocks[k]
  unless blk.contract.isEmpty do throw s!"line {r.line}: block {r.block} of {r.entry} has two contracts"
  let blocks := e.blocks.setIfInBounds k { blk with contract := { uses, facts, borrows } }
  return { e with blocks, vars }

/-! ## Linking op references -/

def nameIndex (names : Array String) : HashMap String UInt32 := Id.run do
  let mut m : HashMap String UInt32 := {}
  for h : i in [0:names.size] do
    if !(m.contains names[i]) then m := m.insert names[i] (UInt32.ofNat i)
  return m

def Program.link (p : Program) : Program :=
  let prims := nameIndex (Prim.all.map Prim.name)
  let stores := nameIndex (p.storages.map (·.name))
  let reqs := nameIndex (p.requests.map (·.name))
  let ents := nameIndex (p.entries.map (·.name))
  let r (m : HashMap String UInt32) (o : OpRef) : OpRef := { o with ref := m[o.name]?.getD noRef }
  let stmt : Stmt → Stmt
    | .pure x t o as => .pure x t (r prims o) as
    | .load x t o as => .load x t (r stores o) as
    | .swap x t o as n => .swap x t (r stores o) as n
    | .check x t f => .check x t f
  let edge : Edge → Edge
    | .call (.op o) xs l arms => .call (.op (r ents o)) xs l arms
    | .ask o xs l arms => .ask (r reqs o) xs l arms
    | e => e
  { p with entries := p.entries.map fun e =>
      { e with blocks := e.blocks.map fun b =>
          { b with stmts := b.stmts.map stmt, edge := edge b.edge } } }

def parseProgram : P Program := do
  let mut typeDecls := #[]
  let mut storages := #[]
  let mut requests := #[]
  let mut contracts := #[]
  let mut raws := #[]
  let mut entries := #[]
  let mut callPres := []
  for _ in [:(← tokenBudget)] do
    match ← peek, ← peekAt 1 with
    | .eof, _ => break
    | .ident "call", .ident "direct" => advance; advance; callPres ← parsePres
    | .ident "type", .ident _ => advance; typeDecls := typeDecls.push (← parseTypeDecl)
    | .ident "storage", .ident _ => advance; storages := storages.push (← parseStorage)
    | .ident "request", .ident _ => advance; requests := requests.push (← parseRequest)
    | .ident "contract", .ident _ => advance; contracts := contracts.push (← parseContract)
    | .ident "block", .ident _ => advance; raws := raws.push (← parseRawBlockContract)
    | _, _ => entries := entries.push (← parseEntry)
  for r in raws do
    let some k := entries.findFinIdx? (·.1.name == r.entry)
      | P.fail s!"line {r.line}: no entry {r.entry}"
    let (e, m) := entries[k]
    match resolveBlockContract r e m with
    | .ok e => entries := entries.setIfInBounds k (e, m)
    | .error msg => throw msg
  let s ← get
  return Program.link { types := s.types, typeDecls, storages, requests, contracts, callPres, entries := entries.map Prod.fst }

def parse (text : String) : Except String Program := do
  let toks ← lex text
  let (p, _) ← parseProgram.run { toks }
  return p

/-! ## Printer -/

section Print
variable (types : Array TyNode)

def showTy (t : TyId) : String := go (types.size + 1) t
where
  go (fuel : Nat) (id : TyId) : String :=
    match fuel, types[id.toNat]? with
    | fuel + 1, some node =>
      let showTy := go fuel
      match node with
      | .named n args => if args.isEmpty then n else n ++ "[" ++ ", ".intercalate (args.toList.map showTy) ++ "]"
      | .option a => showTy a ++ "?"
      | .tuple es => "(" ++ ", ".intercalate (es.toList.map showTy) ++ ")"
      | .sum arms =>
        if arms.isEmpty then "{ }" else
        "{ " ++ ", ".intercalate (arms.toList.map fun (g, ts) => g ++ "(" ++ ", ".intercalate (ts.toList.map showTy) ++ ")") ++ " }"
      | .emptyPlus a => "Empty+" ++ showTy a
      | .borrow a => "&" ++ showTy a
      | .exist x b => "%" ++ x ++ ". " ++ showTy b
    | _, _ => s!"?{id}"
end Print

def showLit : Lit → String
  | .int v => toString v.toInt
  | .float s => s
  | .bool b => if b then "true" else "false"
  | .none => "None"
  | .loc s => s

def commas (xs : List String) : String := ", ".intercalate xs

def showPArg : PArg → String
  | .arg i => s!"#{i}"
  | .lit l => showLit l

def showLeaf : PLeaf → String
  | .val a => showPArg a
  | .read s ls => "@" ++ s ++ "(" ++ commas (ls.map showPArg) ++ ")"

def showPres (prs : List Pre) : String :=
  String.join <| prs.map fun pr =>
    let t := commas (pr.args.map showLeaf)
    s!" pre {if pr.check.isEmpty then t else pr.check ++ "(" ++ t ++ ")"} else {pr.fault}"

/-- A fact, with variables named by `v`. -/
def showFact (v : VarId → String) (f : Fact) : String :=
  let atom : Atom → String
    | .var x => v x
    | .lit l => showLit l
  let carg : CArg → String
    | .pos i => s!"#{i}"
    | .var x => v x
    | .lit l => showLit l
    | .read s ls => "@" ++ s ++ "(" ++ commas (ls.toList.map atom) ++ ")"
  if f.pred.isEmpty then commas (f.args.toList.map carg)
  else f.pred ++ "(" ++ commas (f.args.toList.map carg) ++ ")"

def showIdx (xs : Array UInt32) : String := "[" ++ commas (xs.toList.map toString) ++ "]"

def Program.print (p : Program) : String := Id.run do
  let ty := showTy p.types
  let mut out := ""
  for d in p.typeDecls do
    match d with
    | .cls n b ps bd =>
      let tp := if ps.isEmpty then "" else "[" ++ commas ps.toList ++ "]"
      out := out ++ s!"type {n}{tp} = class{(b.map (" extends " ++ ·)).getD ""}{if bd then " bound" else ""}\n"
    | .sum n ps body =>
      let ps := if ps.isEmpty then "" else "[" ++ commas ps.toList ++ "]"
      out := out ++ s!"type {n}{ps} = {ty body}\n"
  for s in p.storages do
    out := out ++ s!"storage {s.name}({commas (s.locators.toList.map ty)}): {ty s.content}"
    if s.access == .read then out := out ++ " ro"
    if s.shared then out := out ++ " shared"
    out := out ++ showPres s.pres
    if let some k := s.empty then out := out ++ s!" empty {k}"
    out := out ++ "\n"
  for r in p.requests do
    out := out ++ s!"request {r.name}({commas (r.params.toList.map ty)})"
    if !r.take.isEmpty then out := out ++ " take " ++ showIdx r.take
    if !r.borrows.isEmpty then out := out ++ " borrow " ++ showIdx r.borrows
    if r.yields then out := out ++ " yields"
    if r.releases then out := out ++ " releases"
    if let some k := r.fails then out := out ++ s!" fails {k}"
    out := out ++ showPres r.pres
    out := out ++ " {"
    for y in r.replies do
      out := out ++ s!" {y.tag}({commas (y.payload.toList.map ty)})"
      match y.kind with
      | .normal => pure ()
      | .fault => out := out ++ " fault"
      | .stop => out := out ++ " stop"
    out := out ++ " }\n"
  if !p.callPres.isEmpty then out := out ++ "call direct" ++ showPres p.callPres ++ "\n"
  let tps (xs : Array TypeParam) : String :=
    if xs.isEmpty then "" else
    "[" ++ commas (xs.toList.map fun x => match x.bound with
      | none => x.name
      | some b => x.name ++ ": " ++ ty b) ++ "]"
  let fact (vars : Array String) (f : Fact) : String := showFact (fun x => vars[x.toNat]?.getD s!"?{x}") f
  for c in p.contracts do
    out := out ++ s!"contract {c.name}{tps c.typeParams}({commas (c.inputs.toList.map ty)}) -> ({commas (c.outputs.toList.map ty)})"
    match c.ctxs with
    | [.sync] => out := out ++ " ctx sync"
    | [.run] => out := out ++ " ctx run"
    | _ => pure ()
    if c.final then out := out ++ " final"
    match c.delta with
    | some d => out := out ++ (if d then " delta 1" else " delta 0")
    | none => pure ()
    if let some t := c.thread then out := out ++ " thread " ++ t
    if let some v := c.version then out := out ++ " version " ++ v
    if !c.pre.isEmpty then out := out ++ " pre [" ++ commas (c.pre.toList.map (fact #[])) ++ "]"
    if !c.effects.isEmpty then out := out ++ " effects [" ++ commas c.effects.toList ++ "]"
    out := out ++ " {"
    for x in c.exits do
      out := out ++ " " ++ x.kind.tag
    out := out ++ " }\n"
  for e in p.entries do
    let v := fun (x : VarId) => e.vars[x.toNat]?.getD s!"?{x}"
    for b in e.blocks do
      let c := b.contract
      if !c.isEmpty then
        out := out ++ s!"block {e.name} {b.name}"
        if !c.uses.isEmpty then out := out ++ " uses [" ++ commas (c.uses.toList.map v) ++ "]"
        if !c.facts.isEmpty then out := out ++ " facts [" ++ commas (c.facts.toList.map (fact e.vars)) ++ "]"
        if !c.borrows.isEmpty then out := out ++ " borrows [" ++ commas (c.borrows.toList.map v) ++ "]"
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
    let opref (o : OpRef) := if o.args.isEmpty then o.name else o.name ++ "[" ++ commas (o.args.toList.map ty) ++ "]"
    let arms (xs : Array Arm) : String :=
      if xs.isEmpty then " { }\n" else
      " {\n" ++ String.join (xs.toList.map fun r =>
        s!"        {r.tag}({commas (r.binds.toList.map v)}) -> {target r.target}\n") ++ "    }\n"
    out := out ++ s!"{e.name}{tps e.typeParams}({commas (e.inputs.toList.map ty)}) -> ({commas (e.outputs.toList.map ty)}) \{\n"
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
        | .check x t f => out := out ++ s!"    {v x}: {ty t} = check {showFact v f}\n"
      match b.edge with
      | .jump t => out := out ++ s!"    jump {target t}\n"
      | .case a xs => out := out ++ s!"    case {atom a}" ++ arms xs
      | .call c xs l ys =>
        let callee := match c with
          | .op o => opref o
          | .var x => v x
        out := out ++ s!"    call {callee}({atoms xs}) @{l}" ++ arms ys
      | .ask o xs l ys => out := out ++ s!"    ask {opref o}({atoms xs}) @{l}" ++ arms ys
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
