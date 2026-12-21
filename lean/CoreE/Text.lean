/-
Text form of Core-E programs: Σ declarations as in Core-K, then entries whose
body is one expression of the §8.2.1 grammar.

The grammar leaves the spelling of `selected_op`, literals and types to the
implementation. The forms used here: `op[addInt]` names a builtin primitive, `op[Full[B]]` and
`op[Empty[B]]` build an `Empty+B`, `op[load s]`, `op[swapIn s]`,
`op[swapOut s]`, `op[ask r]` name a storage family or a host request of Σ,
`op[view T]` views an object as its base class `T`, and `op[direct f]` enters
entry `f`. Σ declarations come before the entries that use them; an entry may
be entered before its text, as its contract names it. `print` emits one
canonical layout; `parse` accepts any whitespace.
-/
import CoreK.Text
import CoreK.Check
import CoreE.Syntax

namespace CoreE
open CoreK Std

def keywords : List String :=
  ["values", "let", "in", "seq", "scope", "op", "await", "case", "join", "jump", "return", "fail"]

/-- Σ names read so far, to resolve names in `op[...]`. -/
structure SigNames where
  storages : Array String := #[]
  requests : Array String := #[]
  contracts : Array String := #[]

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
  | "view" => return .view (← parseTy)
  -- The contract's index for now; `linkDirect` turns it into the entry's.
  | "direct" => return .direct (← lookupName sg.contracts (← ident) "contract")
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

private def exprList (item : P Expr) : P (List Expr) := do
  return (← listOf "(" ")" item).toList

private def parseExprWith (sg : SigNames) (fuel : Nat) : P Expr := do
  let fuel + 1 := fuel | P.fail "expected an expression"
  let t ← peek
  let child := parseExprWith sg fuel
  match t, ← peekAt 1 with
  | .ident "values", .sym "(" => advance; return .values (← exprList child)
  | .ident "let", .sym "(" =>
    advance
    let xs ← listOf "(" ")" do varDef (← ident)
    expectSym "="
    let e ← child
    expectKw "in"
    return .let_ xs.toList e (← child)
  | .ident "seq", .sym "(" =>
    advance
    expectSym "("
    let a ← child
    expectSym ","
    let b ← child
    expectSym ")"
    return .seq a b
  | .ident "scope", .ident _ =>
    advance
    let name ← ident
    expectSym "{"
    let e ← child
    expectSym "}"
    return .scope name e
  | .ident "op", .sym "[" =>
    advance
    expectSym "["
    let o ← parseOp sg
    expectSym "]"
    let es ← exprList child
    expectSym "@"
    return .op o es (← parseLoc)
  | .ident "await", .sym "(" =>
    advance
    expectSym "("
    let e ← child
    expectSym ")"
    expectSym "@"
    return .await e (← parseLoc)
  | .ident "case", _ =>
    advance
    let e ← child
    let arms ← braced do
      let tag ← ident
      let xs ← listOf "(" ")" do varDef (← ident)
      expectSym "->"
      return (tag, xs.toList, ← child)
    return .case e arms.toList
  | .ident "join", .sym "{" =>
    advance
    let defs ← braced do
      let h ← blockRef (← ident)
      let ps ← listOf "(" ")" do
        let x ← varDef (← ident)
        expectSym ":"
        let t ← parseTy
        -- Whether the parameter takes a holding follows from its type (`holdsFromTypes`).
        let hold ← if ← isKw "at" then advance; pure (Hold.at (← varRef (← ident))) else pure Hold.none
        return (x, t, hold)
      expectSym "="
      return (h, ps.toList, ← child)
    expectKw "in"
    return .join defs.toList (← child)
  | .ident "jump", .ident _ =>
    advance
    let h ← blockRef (← ident)
    return .jump h (← exprList child)
  | .ident "return", .sym "(" => advance; return .ret (← exprList child)
  | .ident "replace", .sym "(" =>
    advance
    expectSym "("
    let x ← varRef (← ident)
    expectSym ","
    let e ← child
    expectSym ")"
    return .replace x e
  | .ident "fail", .sym "@" =>
    advance
    expectSym "@"
    let loc ← parseLoc
    expectSym "("
    let e ← child
    expectSym ")"
    return .fail loc e
  | .ident k, _ =>
    if keywords.contains k then P.fail s!"unexpected '{k}'"
    return .atom (← parseAtom)
  | _, _ => return .atom (← parseAtom)

def parseExpr (sg : SigNames) : P Expr := do parseExprWith sg (← tokenBudget)

def parseExprs (sg : SigNames) : P (List Expr) := exprList (parseExpr sg)

def parseEntryE (sg : SigNames) : P EEntry := do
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

def parseProgramE : P EProgram := do
  let mut typeDecls := #[]
  let mut storages := #[]
  let mut requests := #[]
  let mut contracts := #[]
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
    | _, _ =>
      let sg : SigNames := { storages := storages.map (·.name), requests := requests.map (·.name),
                             contracts := contracts.map (·.name) }
      entries := entries.push (← parseEntryE sg)
  -- The lowering names values of these types; text need not mention them.
  for n in ["int", "bool", "Fault", "Reason", "Site"] do
    discard <| intern (.named n #[])
  for st in storages do
    discard <| intern (.emptyPlus st.content)
  -- The stop self-check reads plan(t) with t: &Task (`planned`).
  if storages.any (·.name == "rt.task_plan") then
    discard <| intern (.borrow (← intern (.named "Task" #[])))
  let s ← get
  let sigma : CoreK.Program := { types := s.types, typeDecls, storages, requests, contracts, callPres, entries := #[] }
  return { sigma, entries }

private theorem body_lt {α β : Type} [SizeOf α] [SizeOf β] {a : α} {b : β}
    {x : Expr} {xs : List (α × β × Expr)} (h : (a, b, x) ∈ xs) : sizeOf x < sizeOf xs := by
  have := List.sizeOf_lt_of_mem h
  simp at this
  omega

/-- A `join` parameter whose type carries a holding takes its argument's (§8.2.1). -/
def holdsFromTypes (sig : CoreK.Program) : Expr → Expr
  | .atom a => .atom a
  | .values es => .values (es.map (holdsFromTypes sig))
  | .let_ xs e b => .let_ xs (holdsFromTypes sig e) (holdsFromTypes sig b)
  | .seq a b => .seq (holdsFromTypes sig a) (holdsFromTypes sig b)
  | .scope n e => .scope n (holdsFromTypes sig e)
  | .op o es l => .op o (es.map (holdsFromTypes sig)) l
  | .await e l => .await (holdsFromTypes sig e) l
  | .case e arms =>
    .case (holdsFromTypes sig e) (arms.attach.map fun ⟨(t, xs, b), hmem⟩ =>
      have := body_lt hmem
      (t, xs, holdsFromTypes sig b))
  | .join defs e =>
    .join (defs.attach.map fun ⟨(h, ps, b), hmem⟩ =>
        have := body_lt hmem
        (h, ps.map (fun (x, t, m) => (x, t, if m == .none && sig.owns t then .append else m)), holdsFromTypes sig b))
      (holdsFromTypes sig e)
  | .jump h es => .jump h (es.map (holdsFromTypes sig))
  | .ret es => .ret (es.map (holdsFromTypes sig))
  | .fail l e => .fail l (holdsFromTypes sig e)
  | .replace x e => .replace x (holdsFromTypes sig e)

/-- `op[direct f]` with `f` a contract's index becomes the index of its entry. -/
def linkDirect (ix : UInt32 → Except String UInt32) : Expr → Except String Expr
  | .atom a => pure (.atom a)
  | .values es => .values <$> es.mapM (linkDirect ix)
  | .let_ xs e b => return .let_ xs (← linkDirect ix e) (← linkDirect ix b)
  | .seq a b => return .seq (← linkDirect ix a) (← linkDirect ix b)
  | .scope n e => .scope n <$> linkDirect ix e
  | .op o es l => do
    let o ← match o with
      | .direct f => .direct <$> ix f
      | o => pure o
    return .op o (← es.mapM (linkDirect ix)) l
  | .await e l => return .await (← linkDirect ix e) l
  | .case e arms =>
    return .case (← linkDirect ix e) (← arms.attach.mapM fun ⟨(t, xs, b), hmem⟩ =>
      have := body_lt hmem
      return (t, xs, ← linkDirect ix b))
  | .join defs e =>
    return .join (← defs.attach.mapM fun ⟨(h, ps, b), hmem⟩ =>
      have := body_lt hmem
      return (h, ps, ← linkDirect ix b)) (← linkDirect ix e)
  | .jump h es => .jump h <$> es.mapM (linkDirect ix)
  | .ret es => .ret <$> es.mapM (linkDirect ix)
  | .fail l e => .fail l <$> linkDirect ix e
  | .replace x e => .replace x <$> linkDirect ix e

def parse (text : String) : Except String EProgram := do
  let toks ← lex text
  let (p, _) ← parseProgramE.run { toks }
  let ix (k : UInt32) : Except String UInt32 := do
    let n := (p.sigma.contracts[k.toNat]?.map (·.name)).getD ""
    match p.entries.findIdx? (·.name == n) with
    | some i => return UInt32.ofNat i
    | none => throw s!"direct {n}: no entry"
  let entries ← p.entries.mapM fun e => do return { e with body := ← linkDirect ix (holdsFromTypes p.sigma e.body) }
  return { p with entries }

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
  | .view t => "view " ++ showTy p.sigma.types t
  | .direct f => "direct " ++ ((p.entries[f.toNat]?.map (·.name)).getD s!"?{f}")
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
def showExpr (n : Nat) : Expr → String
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
      String.join (arms.attach.map fun ⟨(tag, xs, b), hmem⟩ =>
        have := body_lt hmem
        ind (n + 1) ++ tag ++ "(" ++ commas (xs.map (varName e)) ++ ") -> " ++ showExpr (n + 1) b ++ "\n") ++
      ind n ++ "}"
  | .join defs x =>
    "join {\n" ++
      String.join (defs.attach.map fun ⟨(h, ps, b), hmem⟩ =>
        have := body_lt hmem
        ind (n + 1) ++ labelName e h ++ "(" ++
          commas (ps.map fun (y, t, hold) => varName e y ++ ": " ++ showTy p.sigma.types t ++
            (match hold with
              | .none | .append => ""
              | .at x => " at " ++ varName e x)) ++ ") = " ++
          showExpr (n + 1) b ++ "\n") ++
      ind n ++ "} in\n" ++ ind n ++ showExpr n x
  | .jump h es => "jump " ++ labelName e h ++ "(" ++ commas (es.map (showExpr n)) ++ ")"
  | .ret es => "return(" ++ commas (es.map (showExpr n)) ++ ")"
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

export EProgram (print)

end CoreE
