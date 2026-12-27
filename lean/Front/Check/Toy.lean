module

public import Front.Check.Decl

public section

/-
A reader of declarations for the tests of the checks on them (DeclTest.lean): enough of
the language to write an example as a script has it, and no more. The parser of the
language is C++ and reads into the same trees.

A project is one text. `=== a.pet` begins a file. Bodies are left out, but for `pass`.
An initial value is a literal or `C.new()`. A line `???` is something that the parser has skipped.
-/

namespace Check.Toy
open Types Syntax
open Front (Decl DeclKind Typing Head)

/-! ## Words -/

inductive Tok where
  | word (s : String)
  | num (s : String)
  | str (s : String)
  | sign (s : String)
  deriving BEq, Repr, Inhabited

def signs : List String := ["...", "->", ":=", "(", ")", "[", "]", "{", "}", ",", ":", ".", "=", "?", "&", "@", "-"]

partial def words (cs : List Char) : List Tok :=
  match cs with
  | [] => []
  | '#' :: _ => []
  | c :: rest =>
    if c.isWhitespace then words rest
    else if c.isAlpha || c == '_' then
      -- The engine has properties such as `params/bias`; the examples do not divide.
      let (w, r) := cs.span fun c => c.isAlphanum || c == '_' || c == '/'
      .word (String.ofList w) :: words r
    else if c.isDigit then
      let (w, r) := cs.span fun c => c.isDigit || c == '.'
      .num (String.ofList w) :: words r
    else if c == '"' then
      let (w, r) := rest.span (· != '"')
      .str (String.ofList w) :: words (r.drop 1)
    else
      match signs.find? fun s => s.toList.isPrefixOf cs with
      | some s => .sign s :: words (cs.drop s.length)
      | none => .sign c.toString :: words rest

/-- A line with its number, how deep it is, its words, and the codes that it expects,
written `#! duplicate, taken`. -/
structure Line where
  number : Nat
  deep   : Nat
  toks   : List Tok
  wants  : List String
  /-- After `===`, which begins a file. -/
  path   : Option String := none
  deriving Inhabited

def lines (text : String) : List Line :=
  (text.splitOn "\n").zipIdx.map fun (l, i) =>
    let wants := match l.splitOn "#!" with
      | _ :: w :: _ => (w.splitOn ",").map (·.trimAscii.toString)
      | _ => []
    let path := if l.startsWith "=== " then some (l.drop 4).trimAscii.toString else none
    { number := i + 1, deep := (l.toList.takeWhile (· == '\t')).length, toks := words l.toList, wants, path }

/-! ## Reading a line -/

structure Reader where
  toks : List Tok
  next : UInt32 := 1
  /-- The names so far, each the number of its place. -/
  names : Array String
  deriving Inhabited

abbrev R := StateT Reader (Except String)

def peek : R (Option Tok) := return (← get).toks.head?
def skip : R Unit := modify fun r => { r with toks := r.toks.drop 1 }

def takes (t : Tok) : R Bool := do
  if (← peek) == some t then skip; return true
  return false

def expect (s : String) : R Unit := do
  unless ← takes (.sign s) do throw s!"expected {s}, found {repr (← peek)}"

def nameId (s : String) : R NameId := do
  let names := (← get).names
  match names.idxOf? s with
  | some i => return .ofNat i
  | none => modify fun r => { r with names := names.push s }; return .ofNat names.size

def loc : R Loc := modifyGet fun r => (⟨r.next, 0, 0, false⟩, { r with next := r.next + 1 })

def word : R String := do
  match ← peek with
  | some (.word s) => skip; return s
  | t => throw s!"expected a name, found {repr t}"

def ident : R Ident := do return ⟨← nameId (← word), 0⟩

partial def sepBy {α : Type} (stop : String) (one : R α) : R (List α) := do
  if ← takes (.sign stop) then return []
  let x ← one
  if ← takes (.sign ",") then return x :: (← sepBy stop one)
  expect stop
  return [x]

partial def marks (n : UInt8 := 0) : R UInt8 := do
  if ← takes (.sign "?") then marks (n + 1) else return n

mutual

partial def type : R TypeExpr := do
  if ← takes (.sign "(") then
    let l ← loc
    let t ← type
    expect ")"
    return .paren l t (← marks)
  let l ← loc
  let async ← takes (.word "async")
  if ← takes (.word "func") then
    expect "("
    let ps ← sepBy ")" funcParam
    let ret ← if ← takes (.sign "->") then some <$> type else pure none
    return .func l async (.present l ps) ret
  let p ← path
  return .path p (← marks)

partial def funcParam : R FuncTypeParam := do
  let l ← loc
  let rest ← takes (.sign "...")
  let t ← type
  let elided ← takes (.sign "=")
  if elided then expect "..."
  return .param l rest elided t

partial def segment : R TypeSegment := do
  let l ← loc
  let n ← nameId (← word)
  if ← takes (.sign "[") then return .mk l n (← sepBy "]" type)
  return .mk l n []

partial def path : R TypePath := do
  let l ← loc
  let root ← segment
  let rec more : R (List TypeSegment) := do
    if ← takes (.sign ".") then
      let s ← segment
      return s :: (← more)
    return []
  return .mk l root (← more) none

end

/-- A literal, `-1`, `[]`, a path, or `C.new()`. A path is also what an alias names. -/
partial def expr : R Expr := do
  let l ← loc
  match ← peek with
  | some (.num s) =>
    skip
    if s.contains '.' then return .literal l (.float 0)
    return .literal l (.int (.ofNat s.toNat!))
  | some (.str s) => skip; return .literal l (.string s)
  | some (.sign "-") => skip; return .unary l .negate (← expr)
  | some (.sign "[") => return .array l (← do skip; sepBy "]" expr)
  | some (.word "true") => skip; return .literal l (.bool true)
  | some (.word "false") => skip; return .literal l (.bool false)
  | some (.word "null") => skip; return .literal l .null
  | some (.word "None") => skip; return .literal l .none
  | some (.word "func") | some (.word "async") => return .type l (← type)
  | some (.word _) =>
    let first ← ident
    let links ← more
    return if links.isEmpty then .name l first.name else .postfix l (.name l first.name) links
  | t => throw s!"no value: {repr t}"
where
  more : R (List Link) := do
    let l ← loc
    if ← takes (.sign ".") then
      let n ← ident
      return .member l (some n) :: (← more)
    if ← takes (.sign "[") then return .typeArgs l (← sepBy "]" type) :: (← more)
    if ← takes (.sign "(") then return .call l ((← sepBy ")" expr).map .value) :: (← more)
    if ← takes (.sign "?") then return .try_ l :: (← more)
    return []

def typeParam : R Syntax.TypeParam := do
  let l ← loc
  let n ← ident
  let mut cs := []
  if ← takes (.sign ":") then
    cs := [.path (← path)]
    while ← takes (.sign "&") do cs := cs ++ [.path (← path)]
  return ⟨l, n, cs⟩

def typeParams : R (List Syntax.TypeParam) := do
  if ← takes (.sign "[") then sepBy "]" typeParam else return []

/-- `x: T = 1`, `x := 1`, `x: T = ...`: the type, how it is written, and the value. -/
def typed : R (Option TypeExpr × Bool × Option Expr) := do
  if ← takes (.sign ":=") then return (none, false, some (← expr))
  let t ← if ← takes (.sign ":") then some <$> type else pure none
  if ← takes (.sign "=") then
    if ← takes (.sign "...") then return (t, true, none)
    return (t, false, some (← expr))
  return (t, false, none)

def param : R Param := do
  let l ← loc
  let rest ← takes (.sign "...")
  let n ← ident
  let (t, elided, init) ← typed
  return .mk l rest (some n) t false elided init

def annotation : R Annotation := do
  let l ← loc
  let name ← word
  let n : Ident := ⟨← nameId name, 0⟩
  if ← takes (.sign "(") then
    -- `T` in `@parent(T)` is a type for the parser too.
    let arg : R Expr := if name == "parent" || name == "owner" then return .type (← loc) (← type) else expr
    return .mk l (some n) true (← sepBy ")" arg)
  return .mk l (some n) false []

/-! ## Declarations -/

structure Made where
  id     : DeclId
  decl   : Decl
  source : Head := {}
  annotations : List Annotation := []
  /-- The value of a variable or constant, the number of a case. -/
  init   : Option Expr := none
  /-- Of a function: the default of each parameter. -/
  defaults : List (Option Expr) := []
  line   : Nat
  /-- Of the class of a file: the line of each annotation. -/
  noteLines : List Nat := []
  /-- The first node that a later line of the file's header has. -/
  heads  : List (UInt32 × Nat) := []
  deriving Inhabited

structure Project where
  made  : List Made := []
  names : Array String
  lines : List (UInt32 × Line) := []
  paths : List (UInt32 × String) := []
  /-- Those that are no scripts, for `Check.ToyScene`. -/
  others : List (UInt32 × String × List Line) := []
  deriving Inhabited

def Param.decl : Param → Front.ParamDecl
  | .mk _ rest n t _ elided d => ⟨n.map (·.name), t.isSome, d.isSome, elided, rest⟩

/-- What a signal gives. -/
def Param.field : Param → Syntax.Field
  | .mk loc _ name type .. => ⟨loc, name.getD ⟨0, 0⟩, type.getD (.hole loc .missing)⟩

/-- What an open block belongs to: how deep its members stand. -/
structure Open where
  id   : DeclId
  kind : DeclKind
  deep : Nat

partial def types : R (List TypeExpr) := do
  let t ← type
  if ← takes (.sign ",") then return t :: (← types)
  return [t]

/-- One line of declarations. It gives what the line declares, and the block that it opens. -/
def declaration (file : UInt32) (owner : Open) (count : UInt32) (line : Nat) :
    R (List Made × Option Open) := do
  let id : DeclId := ⟨file, count⟩
  let mut notes := []
  while ← takes (.sign "@") do notes := notes ++ [← annotation]
  let names := notes.filterMap fun | .mk _ n _ _ => n.map (·.name)
  let isPub ← takes (.word "pub")
  let isStatic ← takes (.word "static")
  let isAsync ← takes (.word "async")
  let base (kind : DeclKind) (n : Option Ident) : Decl :=
    { kind, parent := some owner.id, name := n.map (·.name), pub := isPub, static := isStatic, async := isAsync
      annotations := names }
  let opens (kind : DeclKind) : Option Open := some ⟨id, kind, owner.deep + 1⟩
  let one (d : Decl) (source : Head) (init : Option Expr := none) (o : Option Open := none)
      (defaults : List (Option Expr) := []) :=
    ([{ id, decl := d, source, annotations := notes, init, defaults, line : Made }], o)
  match ← word with
  | "var" =>
    let n ← ident
    let (t, _, e) ← typed
    let mut accessors := []
    let mut get := none
    let mut set := none
    if ← takes (.sign ":") then
      repeat
        let l ← loc
        let w ← word
        expect "="
        let f ← ident
        accessors := accessors ++ [.named l (w == "set") f]
        if w == "set" then set := some (.named f.name) else get := some (.named f.name)
        unless ← takes (.sign ",") do break
    let kind := if owner.kind == .struct_ then .field else .var
    return one { base kind n with typed := t.isSome, init := e.isSome, getter := get, setter := set }
      { type := t, accessors } e
  | "const" =>
    let n ← ident
    let (t, _, e) ← typed
    return one { base .const n with typed := t.isSome, init := true } { type := t, init := if t.isNone then e else none } e
  | "func" =>
    let n ← ident
    let tps ← typeParams
    expect "("
    let ps ← sepBy ")" param
    let ret ← if ← takes (.sign "->") then some <$> type else pure none
    let body ← takes (.sign ":")
    return one
      { base .func n with typed := ret.isSome, body, typeParams := tps.map (·.name.name), params := ps.map Param.decl }
      { typeParams := tps, type := ret, params := ps.map .of } (defaults := ps.map fun | .mk _ _ _ _ _ _ d => d)
  | "signal" =>
    let n ← ident
    let ps ← if ← takes (.sign "(") then sepBy ")" param else pure []
    return one { base .signal n with params := ps.map Param.decl }
      { fields := ps.map Param.field }
  | "class" =>
    let n ← ident
    let tps ← typeParams
    let ext ← extends_
    let is ← if ← takes (.word "implements") then types else pure []
    expect ":"
    return one { base .cls n with typeParams := tps.map (·.name.name) }
      { typeParams := tps, extends_ := ext, interfaces := is } none (opens .cls)
  | "struct" =>
    let n ← ident
    let tps ← typeParams
    expect ":"
    return one { base .struct_ n with typeParams := tps.map (·.name.name) } { typeParams := tps } none
      (opens .struct_)
  | "interface" =>
    let n ← ident
    let tps ← typeParams
    let is ← if ← takes (.word "extends") then types else pure []
    expect ":"
    return one { base .iface n with typeParams := tps.map (·.name.name) }
      { typeParams := tps, interfaces := is } none (opens .iface)
  | "enum" =>
    let n ← if (← peek) == some (.sign "{") then pure none else some <$> ident
    let tps ← typeParams
    expect "{"
    let cases ← sepBy "}" (do
      let l ← loc
      let n ← ident
      if ← takes (.sign "=") then return (l, n, some (← expr), [])
      if ← takes (.sign "(") then return (l, n, none, ← sepBy ")" param)
      return (l, n, none, []))
    let mut made := []
    let mut at_ := count + 1
    for (_, n, e, fields) in cases do
      let c : DeclId := ⟨file, at_⟩
      made := made ++ [{ id := c, line, init := e
                         decl := { kind := .case, parent := some id, name := some n.name, init := e.isSome } }]
      at_ := at_ + 1
      for f in fields do
        let .mk _ _ fn t _ _ _ := f
        made := made ++ [{ id := ⟨file, at_⟩, line, source := { type := t }
                           decl := { kind := .field, parent := some c, name := fn.map (·.name), typed := t.isSome } }]
        at_ := at_ + 1
    let payload := cases.any fun (_, _, _, fs) => !fs.isEmpty
    return ({ id, line, annotations := notes, source := { typeParams := tps }
              decl := { base .enum_ n with payload, typeParams := tps.map (·.name.name) } } :: made, none)
  | w => throw s!"no declaration: {w}"
where
  extends_ : R (Option Extends) := do
    if ← takes (.word "extends") then
      let l ← loc
      return some ⟨l, .path (← path)⟩
    return none

/-- The header of a file: `class_name`, `extends`, `implements`, and the annotations of its
class, which stand on lines of their own. -/
def header (m : Made) (line : Nat) : R (Option Made) := do
  let r ← get
  match r.toks with
  | .word "class_name" :: _ =>
    skip
    let n ← ident
    let tps ← typeParams
    return some { m with line
                         decl := { m.decl with name := some n.name, typeParams := tps.map (·.name.name) }
                         source := { m.source with typeParams := tps } }
  | .word "extends" :: _ =>
    skip
    let l ← loc
    let b ← path
    return some { m with source := { m.source with extends_ := some ⟨l, .path b⟩ } }
  | .word "implements" :: _ =>
    skip
    let is ← types
    return some { m with source := { m.source with interfaces := is } }
  | .sign "@" :: _ =>
    let isAlone := !r.toks.any fun t => [.word "var", .word "func", .word "class", .word "signal"].contains t
    if isAlone then
      skip
      let a ← annotation
      let .mk _ n _ _ := a
      return some { m with annotations := m.annotations ++ [a], noteLines := m.noteLines ++ [line]
                           decl := { m.decl with annotations := m.decl.annotations ++ (n.map (·.name)).toList } }
    return none
  | _ => return none

def readFile (file : UInt32) (ls : List Line) (names : Array String) : Except String (List Made × Array String) := do
  let mut top : Made := { id := ⟨file, 0⟩, line := 1, decl := { kind := .cls, parent := none, name := none } }
  let mut made : List Made := []
  let mut names := names
  let mut open_ : List Open := [⟨⟨file, 0⟩, .cls, 0⟩]
  let mut count : UInt32 := 1
  let mut inHead := true
  let mut next : UInt32 := 1
  for l in ls do
    if l.toks.isEmpty || l.toks == [.word "pass"] then continue
    let run {α : Type} (r : R α) (from_ : UInt32) : Except String (α × Reader) :=
      (r.run { toks := l.toks, next := from_, names }).mapError fun e => s!"line {l.number}: {e}"
    if inHead then
      let (m, r) ← run (header top l.number) next
      if let some m := m then
        top := { m with heads := (next, l.number) :: m.heads }
        names := r.names
        next := r.next
        continue
      inHead := false
    open_ := open_.dropWhile fun o => o.deep > l.deep
    let owner := open_.head?.getD ⟨⟨file, 0⟩, .cls, 0⟩
    if owner.deep != l.deep then throw s!"line {l.number}: too deep"
    if l.toks == [.sign "?", .sign "?", .sign "?"] then
      let skipped (m : Made) : Made := if m.id == owner.id then { m with decl := { m.decl with skipped := true } } else m
      top := skipped top
      made := made.map skipped
      continue
    let ((ds, o), r) ← run (declaration file owner count l.number) 1
    unless r.toks.isEmpty || r.toks == [.word "pass"] || r.toks == [.sign ":", .word "pass"] do
      throw s!"line {l.number}: more than a declaration: {repr r.toks}"
    names := r.names
    made := made ++ ds
    count := count + .ofNat ds.length
    if let some o := o then open_ := o :: open_
  return (top :: made, names)

/-- The files of a text, the first with the number `first`. -/
def read (text : String) (names : Array String) (first : UInt32 := 1) : Except String Project := do
  let mut p : Project := { names }
  let mut file := first
  let mut part : List Line := []
  let mut name := "main.pet"
  let mut files : List (UInt32 × String × List Line) := []
  for l in lines text do
    match l.path with
    | some path =>
      if part.any (!·.toks.isEmpty) then
        files := files ++ [(file, name, part)]
        file := file + 1
      part := []
      name := path
    | none => part := part ++ [l]
  files := files ++ [(file, name, part)]
  for (f, path, ls) in files do
    if !path.endsWith ".pet" then
      p := { p with lines := p.lines ++ ls.map (f, ·), paths := p.paths ++ [(f, path)], others := p.others ++ [(f, path, ls)] }
      continue
    let (ds, names) ← (readFile f ls p.names).mapError fun e => s!"{path}: {e}"
    p := { p with made := p.made ++ ds, names, lines := p.lines ++ ls.map (f, ·), paths := p.paths ++ [(f, path)] }
  return p

end Check.Toy
