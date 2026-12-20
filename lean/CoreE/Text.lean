/-
Text form of Core-E programs: Σ declarations as in Core-K, then entries whose
body is one expression of the §8.2.1 grammar.

The grammar leaves the spelling of `selected_op`, literals and types to the
implementation. The forms used here: `op[addInt]` names a builtin primitive, `op[Full[B]]` and
`op[Empty[B]]` build an `Empty+B`, and `op[load s]`, `op[swapIn s]`,
`op[swapOut s]`, `op[ask r]` name a storage family or a host request of Σ. Σ
declarations come before the entries that use them. `print` emits one
canonical layout; `parse` accepts any whitespace.
-/
import CoreK.Text
import CoreE.Syntax

namespace CoreE
open CoreK Std

def keywords : List String :=
  ["values", "let", "in", "seq", "scope", "op", "await", "case", "join", "jump", "return", "fail"]

/-- Σ names read so far, to resolve names in `op[...]`. -/
structure SigNames where
  storages : Array String := #[]
  requests : Array String := #[]

def lookupName (names : Array String) (n : String) (what : String) : P UInt32 :=
  match names.findIdx? (· == n) with
  | some i => return UInt32.ofNat i
  | none => P.fail s!"no {what} {n}"

def parseOp (sg : SigNames) : P Op := do
  let n ← ident
  match n with
  | "Full" => return .full (← intern (.emptyPlus (← inBrackets)))
  | "Empty" => return .empty (← intern (.emptyPlus (← inBrackets)))
  | "load" => return .load (← lookupName sg.storages (← ident) "storage")
  | "swapIn" => return .swapIn (← lookupName sg.storages (← ident) "storage")
  | "swapOut" => return .swapOut (← lookupName sg.storages (← ident) "storage")
  | "ask" => return .ask (← lookupName sg.requests (← ident) "request")
  | _ =>
    match Prim.all.find? (·.name == n) with
    | some p => return .prim p
    | none => P.fail s!"no operation {n}"
where
  inBrackets : P TyId := do
    expectSym "["
    let t ← parseTy
    expectSym "]"
    return t

mutual
partial def parseExprs (sg : SigNames) : P (List Expr) := do
  return (← listOf "(" ")" (parseExpr sg)).toList

partial def parseExpr (sg : SigNames) : P Expr := do
  match ← peek, ← peekAt 1 with
  | .ident "values", .sym "(" => advance; return .values (← parseExprs sg)
  | .ident "let", .sym "(" =>
    advance
    let xs ← listOf "(" ")" do varDef (← ident)
    expectSym "="
    let e ← parseExpr sg
    expectKw "in"
    return .let_ xs.toList e (← parseExpr sg)
  | .ident "seq", .sym "(" =>
    advance
    expectSym "("
    let a ← parseExpr sg
    expectSym ","
    let b ← parseExpr sg
    expectSym ")"
    return .seq a b
  | .ident "scope", .ident _ =>
    advance
    let name ← ident
    expectSym "{"
    let e ← parseExpr sg
    expectSym "}"
    return .scope name e
  | .ident "op", .sym "[" =>
    advance
    expectSym "["
    let o ← parseOp sg
    expectSym "]"
    let es ← parseExprs sg
    expectSym "@"
    return .op o es (← parseLoc)
  | .ident "await", .sym "(" =>
    advance
    expectSym "("
    let e ← parseExpr sg
    expectSym ")"
    expectSym "@"
    return .await e (← parseLoc)
  | .ident "case", _ =>
    advance
    let e ← parseExpr sg
    expectSym "{"
    let mut arms := #[]
    while !(← isSym "}") do
      let tag ← ident
      let xs ← listOf "(" ")" do varDef (← ident)
      expectSym "->"
      arms := arms.push (tag, xs.toList, ← parseExpr sg)
    advance
    return .case e arms.toList
  | .ident "join", .sym "{" =>
    advance
    expectSym "{"
    let mut defs := #[]
    while !(← isSym "}") do
      let h ← blockRef (← ident)
      let ps ← listOf "(" ")" do
        let x ← varDef (← ident)
        expectSym ":"
        let t ← parseTy
        let hold ← if ← isKw "held" then
            advance
            if ← isKw "at" then advance; pure (Hold.at (← varRef (← ident))) else pure Hold.append
          else pure Hold.none
        return (x, t, hold)
      expectSym "="
      defs := defs.push (h, ps.toList, ← parseExpr sg)
    advance
    expectKw "in"
    return .join defs.toList (← parseExpr sg)
  | .ident "jump", .ident _ =>
    advance
    let h ← blockRef (← ident)
    return .jump h (← parseExprs sg)
  | .ident "return", .sym "(" => advance; return .ret (← parseExprs sg)
  | .ident "reserve", .sym "(" =>
    advance
    expectSym "("
    let t ← parseTy
    -- The placeholder's value has type `Empty+t`.
    discard <| intern (.emptyPlus t)
    expectSym ")"
    return .reserve t
  | .ident "replace", .sym "(" =>
    advance
    expectSym "("
    let x ← varRef (← ident)
    expectSym ","
    let e ← parseExpr sg
    expectSym ")"
    return .replace x e
  | .ident "fail", .sym "@" =>
    advance
    expectSym "@"
    let loc ← parseLoc
    expectSym "("
    let e ← parseExpr sg
    expectSym ")"
    return .fail loc e
  | .ident k, _ =>
    if keywords.contains k then P.fail s!"unexpected '{k}'"
    return .atom (← parseAtom)
  | _, _ => return .atom (← parseAtom)
end

partial def parseEntryE (sg : SigNames) : P EEntry := do
  modify fun s => { s with vars := #[], varMap := {}, defined := {}, blkMap := {}, blkNames := #[] }
  let name ← ident
  let params ← listOf "(" ")" do
    let x ← varDef (← ident)
    expectSym ":"
    return (x, ← parseTy)
  expectSym "->"
  let outputs ← listOf "(" ")" parseTy
  expectSym "{"
  let body ← parseExpr sg
  expectSym "}"
  let s ← get
  return { name, params := params.toList, outputs := outputs.toList, body, vars := s.vars, labels := s.blkNames }

partial def parseProgramE : P EProgram := do
  let mut typeDecls := #[]
  let mut storages := #[]
  let mut requests := #[]
  let mut contracts := #[]
  let mut entries := #[]
  repeat
    match ← peek, ← peekAt 1 with
    | .eof, _ => break
    | .ident "type", .ident _ => advance; typeDecls := typeDecls.push (← parseTypeDecl)
    | .ident "storage", .ident _ => advance; storages := storages.push (← parseStorage)
    | .ident "request", .ident _ => advance; requests := requests.push (← parseRequest)
    | .ident "contract", .ident _ => advance; contracts := contracts.push (← parseContract)
    | _, _ =>
      let sg : SigNames := { storages := storages.map (·.name), requests := requests.map (·.name) }
      entries := entries.push (← parseEntryE sg)
  -- The lowering names values of these types; text need not mention them.
  for n in ["int", "bool", "Fault", "Reason", "Site"] do
    discard <| intern (.named n #[])
  for st in storages do
    discard <| intern (.emptyPlus st.content)
  let s ← get
  let sigma : CoreK.Program := { types := s.types, typeDecls, storages, requests, contracts, entries := #[] }
  return { sigma, entries }

def parse (text : String) : Except String EProgram := do
  let toks ← lex text
  let (p, _) ← parseProgramE.run { toks }
  return p

/-! ## Printer -/

def ind (n : Nat) : String := String.join (List.replicate n "    ")

section Print
variable (p : EProgram) (e : EEntry)

def showOp : Op → String
  | .prim q => q.name
  | .full t => "Full[" ++ showInner t ++ "]"
  | .empty t => "Empty[" ++ showInner t ++ "]"
  | .load s => "load " ++ ((p.sigma.storages[s.toNat]?.map (·.name)).getD s!"?{s}")
  | .swapIn s => "swapIn " ++ ((p.sigma.storages[s.toNat]?.map (·.name)).getD s!"?{s}")
  | .swapOut s => "swapOut " ++ ((p.sigma.storages[s.toNat]?.map (·.name)).getD s!"?{s}")
  | .ask r => "ask " ++ ((p.sigma.requests[r.toNat]?.map (·.name)).getD s!"?{r}")
where
  showInner (t : TyId) : String :=
    match p.sigma.types[t.toNat]? with
    | some (.emptyPlus a) => showTy p.sigma.types a
    | _ => s!"?{t}"

def varName (x : EVar) : String := e.vars[x.toNat]?.getD s!"?{x}"

def labelName (h : Label) : String := e.labels[h.toNat]?.getD s!"?{h}"

def showAtom : Atom → String
  | .var x => varName e x
  | .lit l => showLit l

/-- Prints `x` at indentation `n`; continuation lines are indented from `n`. -/
partial def showExpr (n : Nat) : Expr → String
  | .atom a => showAtom e a
  | .values es => "values(" ++ commas (es.map (showExpr n)) ++ ")"
  | .let_ xs x body =>
    "let (" ++ commas (xs.map (varName e)) ++ ") = " ++ showExpr n x ++ " in\n" ++ ind n ++ showExpr n body
  | .seq a b => "seq(\n" ++ ind (n + 1) ++ showExpr (n + 1) a ++ ",\n" ++ ind (n + 1) ++ showExpr (n + 1) b ++ "\n" ++ ind n ++ ")"
  | .scope name x => "scope " ++ name ++ " {\n" ++ ind (n + 1) ++ showExpr (n + 1) x ++ "\n" ++ ind n ++ "}"
  | .op o es l => "op[" ++ showOp p o ++ "](" ++ commas (es.map (showExpr n)) ++ ") @" ++ l
  | .await x l => "await(" ++ showExpr n x ++ ") @" ++ l
  | .case x arms =>
    "case " ++ showExpr n x ++ " {\n" ++
      String.join (arms.map fun (tag, xs, b) =>
        ind (n + 1) ++ tag ++ "(" ++ commas (xs.map (varName e)) ++ ") -> " ++ showExpr (n + 1) b ++ "\n") ++
      ind n ++ "}"
  | .join defs x =>
    "join {\n" ++
      String.join (defs.map fun (h, ps, b) =>
        ind (n + 1) ++ labelName e h ++ "(" ++
          commas (ps.map fun (y, t, hold) => varName e y ++ ": " ++ showTy p.sigma.types t ++
            (match hold with
              | .none => ""
              | .append => " held"
              | .at x => " held at " ++ varName e x)) ++ ") = " ++
          showExpr (n + 1) b ++ "\n") ++
      ind n ++ "} in\n" ++ ind n ++ showExpr n x
  | .jump h es => "jump " ++ labelName e h ++ "(" ++ commas (es.map (showExpr n)) ++ ")"
  | .ret es => "return(" ++ commas (es.map (showExpr n)) ++ ")"
  | .reserve t => "reserve(" ++ showTy p.sigma.types t ++ ")"
  | .replace x y => "replace(" ++ varName e x ++ ", " ++ showExpr n y ++ ")"
  | .fail l x => "fail @" ++ l ++ " (" ++ showExpr n x ++ ")"

end Print

def EProgram.print (p : EProgram) : String := Id.run do
  let sig := { p.sigma with entries := #[] }.print
  let mut out := sig
  for e in p.entries do
    out := out ++ "\n"
    let ty := showTy p.sigma.types
    out := out ++ s!"{e.name}({commas (e.params.map fun (x, t) => varName e x ++ ": " ++ ty t)}) -> ({commas (e.outputs.map ty)}) \{\n"
    out := out ++ ind 1 ++ showExpr p e 1 e.body ++ "\n}\n"
  return out

end CoreE
