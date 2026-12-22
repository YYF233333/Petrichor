/-
Text form of Core-E programs: Σ declarations as in Core-K, then entries whose
body is one expression of the §8.2.1 grammar.

The grammar leaves the spelling of `selected_op`, literals and types to the
implementation. The forms used here: `op[addInt]` names a primitive, `op[Full[B]]` and
`op[Empty[B]]` build an `Empty+B`, `op[load s]`, `op[swapIn s]`,
`op[swapOut s]`, `op[ask r]` name a storage family or a host request of Σ,
`op[view T]` views a value as `T`, `op[direct f]` enters entry `f` and
`op[dispatch k]` the receiver's implementation of slot `k`; `op[make T]`,
`op[make T Tag]`, `op[field x]`, `op[borrow]`, `op[type T]` and `op[value]`
are as `Op` tells. A row made for some types is named with them:
`op[ask array.push[int]]`. Σ declarations come before the entries that use them; an entry may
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

/-- The position of the row with that name and those type arguments. -/
def lookupRow (keys : Array RowKey) (key : RowKey) (what : String) : P UInt32 := do
  match keys.findIdx? (· == key) with
  | some i => return UInt32.ofNat i
  | none =>
    let ts := (← get).types
    P.fail s!"no {what} {key.1}{showArgs (showTy ts) key.2}"

/-- The words that start an operation of their own, which no primitive is named. -/
def opWords : List String :=
  ["Full", "Empty", "load", "swapIn", "swapOut", "ask", "view", "direct", "dispatch", "make", "field", "borrow", "type", "value"]

/-- `sig` has the rows read so far, which `op[...]` names. -/
def parseOp (sig : CoreK.Program) : P Op := do
  let n ← ident
  match n with
  | "Full" => return .full (← intern (.emptyPlus (← inBrackets)))
  | "Empty" => return .empty (← intern (.emptyPlus (← inBrackets)))
  | "load" => return .load (← storage)
  | "swapIn" => return .swapIn (← storage)
  | "swapOut" => return .swapOut (← storage)
  | "ask" => return .ask (← lookupRow (sig.requests.map fun r => (r.name, r.targs)) (← rowKey) "request")
  | "view" => return .view (← parseTy)
  | "direct" => target false (← rowKey)
  | "dispatch" => target true (← rowKey)
  | "make" =>
    let t ← parseTy
    return .make t (← match ← peek with
      | .ident tag => do advance; pure tag
      | _ => pure "")
  | "field" => return .field (← parseTy) (← ident)
  | "borrow" => return .borrow
  | "type" => return .rep (← parseTy)
  | "value" => return .value
  | _ =>
    match Prim.all.find? (·.name == n) with
    | some p => return .prim p
    | none => return .row (← lookupRow (sig.prims.map fun q => (q.name, q.targs)) (n, ← parseTyArgs) "operation")
where
  inBrackets : P TyId := do
    expectSym "["
    let t ← parseTy
    expectSym "]"
    return t
  rowKey : P RowKey := do return (← ident, ← parseTyArgs)
  storage : P UInt32 := do lookupRow (sig.storages.map fun s => (s.name, s.targs)) (← rowKey) "storage"
  target (slot : Bool) (key : RowKey) : P Op := do
    let c ← lookupRow (sig.contracts.map fun c => (c.name, #[])) (key.1, #[]) "contract"
    unless (sig.contracts[c.toNat]?.map (·.slot)) == some slot do
      P.fail s!"{key.1} is {if slot then "no" else "a"} slot"
    if key.2.isEmpty then return .via c
    return .inst (← lookupRow (sig.insts.map fun i => (i.name, i.targs)) key "inst")

private def exprList (item : P Expr) : P (List Expr) := do
  return (← listOf "(" ")" item).toList

private def parseExprWith (sig : CoreK.Program) (fuel : Nat) : P Expr := do
  let fuel + 1 := fuel | P.fail "expected an expression"
  let t ← peek
  let child := parseExprWith sig fuel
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
    let o ← parseOp sig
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

def parseExpr (sig : CoreK.Program) : P Expr := do parseExprWith sig (← tokenBudget)

def parseExprs (sig : CoreK.Program) : P (List Expr) := exprList (parseExpr sig)

def parseEntryE (sig : CoreK.Program) : P EEntry := do
  modify fun s => { s with vars := #[], varMap := {}, defined := {}, blkMap := {}, blkNames := #[] }
  let name ← ident
  let params ← listOf "(" ")" do
    let x ← varDef (← ident)
    expectSym ":"
    return (x, ← parseTy)
  expectSym "->"
  let outputs ← listOf "(" ")" parseTy
  expectSym "{"
  let body ← parseExpr sig
  expectSym "}"
  let s ← get
  return { name, params := params.toList, outputs := outputs.toList, body, vars := s.vars, labels := s.blkNames }

def parseProgramE : P EProgram := do
  let mut sig := emptyProgram
  let mut entries := #[]
  for _ in [:(← tokenBudget)] do
    if let some next ← parseSigmaRow sig then
      if let some q := next.prims.back? then
        if opWords.contains q.name then P.fail s!"{q.name} names an operation of Core-E's own"
      sig := next
    else if (← peek) == .eof then break
    else entries := entries.push (← parseEntryE sig)
  -- The lowering names values of these types; text need not mention them.
  for n in ["int", "bool", "Fault", "Reason", "Site"] do
    discard <| intern (.named n #[])
  for st in sig.storages do
    discard <| intern (.emptyPlus st.content)
  -- The stop self-check reads plan(t) with t: &Task (`planned`).
  if sig.storages.any (·.name == "rt.task_plan") then
    discard <| intern (.borrow (← intern (.named "Task" #[])))
  return { sigma := { sig with types := (← get).types }, entries }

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

/-- `op[direct f]` of a contract that is an entry's here becomes `Op.direct` of that entry. -/
def linkDirect (own : UInt32 → Option UInt32) : Expr → Expr
  | .atom a => .atom a
  | .values es => .values (es.map (linkDirect own))
  | .let_ xs e b => .let_ xs (linkDirect own e) (linkDirect own b)
  | .seq a b => .seq (linkDirect own a) (linkDirect own b)
  | .scope n e => .scope n (linkDirect own e)
  | .op o es l =>
    let o := match o with
      | .via c => ((own c).map Op.direct).getD o
      | o => o
    .op o (es.map (linkDirect own)) l
  | .await e l => .await (linkDirect own e) l
  | .case e arms =>
    .case (linkDirect own e) (arms.attach.map fun ⟨(t, xs, b), hmem⟩ =>
      have := body_lt hmem
      (t, xs, linkDirect own b))
  | .join defs e =>
    .join (defs.attach.map fun ⟨(h, ps, b), hmem⟩ =>
      have := body_lt hmem
      (h, ps, linkDirect own b)) (linkDirect own e)
  | .jump h es => .jump h (es.map (linkDirect own))
  | .ret es => .ret (es.map (linkDirect own))
  | .fail l e => .fail l (linkDirect own e)
  | .replace x e => .replace x (linkDirect own e)

def parse (text : String) : Except String EProgram := do
  let toks ← lex text
  let (p, _) ← parseProgramE.run { toks }
  let entries := keyIndex (p.entries.map fun e => (e.name, #[]))
  let own (c : UInt32) : Option UInt32 := (p.sigma.contracts[c.toNat]?).bind fun k => entries[(k.name, (#[] : Array TyId))]?
  return { p with entries := p.entries.map fun e => { e with body := linkDirect own (holdsFromTypes p.sigma e.body) } }

/-! ## Printer -/

def ind (n : Nat) : String := String.join (List.replicate n "    ")

section Print
variable (p : EProgram) (e : EEntry)

def showOp : Op → String
  | .prim q => q.name
  | .full t => "Full[" ++ showInner t ++ "]"
  | .empty t => "Empty[" ++ showInner t ++ "]"
  | .load s => "load " ++ storage s
  | .swapIn s => "swapIn " ++ storage s
  | .swapOut s => "swapOut " ++ storage s
  | .ask r => "ask " ++ row (p.sigma.requests[r.toNat]?.map fun r => (r.name, r.targs)) r
  | .view t => "view " ++ showTy p.sigma.types t
  | .direct f => "direct " ++ row (p.entries[f.toNat]?.map fun e => (e.name, #[])) f
  | .row q => row (p.sigma.prims[q.toNat]?.map fun q => (q.name, q.targs)) q
  | .make t tag => "make " ++ showTy p.sigma.types t ++ if tag.isEmpty then "" else " " ++ tag
  | .field t x => "field " ++ showTy p.sigma.types t ++ " " ++ x
  | .borrow => "borrow"
  | .rep t => "type " ++ showTy p.sigma.types t
  | .via c => call (p.sigma.contracts[c.toNat]?.map fun k => (k.name, #[])) c
  | .inst i => call (p.sigma.insts[i.toNat]?.map fun k => (k.name, k.targs)) i
  | .value => "value"
where
  showInner (t : TyId) : String :=
    match p.sigma.types[t.toNat]? with
    | some (.emptyPlus a) => showTy p.sigma.types a
    | _ => s!"?{t}"
  row (key : Option RowKey) (i : UInt32) : String :=
    (key.map fun (n, ts) => n ++ showArgs (showTy p.sigma.types) ts).getD s!"?{i}"
  storage (s : UInt32) : String := row (p.sigma.storages[s.toNat]?.map fun s => (s.name, s.targs)) s
  call (key : Option RowKey) (i : UInt32) : String :=
    let slot := key.any fun (n, _) => p.sigma.contracts.any fun c => c.name == n && c.slot
    (if slot then "dispatch " else "direct ") ++ row key i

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
  | .op o es l => "op[" ++ showOp p o ++ "](" ++ commas (es.map (showExpr n)) ++ ") @" ++ l.show
  | .await x l => "await(" ++ showExpr n x ++ ") @" ++ l.show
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
  | .fail l x => "fail @" ++ l.show ++ " (" ++ showExpr n x ++ ")"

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
