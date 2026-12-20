/-
Admission checker for Core-K (spec §8.2.3).

`check` implements invariants 1 and 2 on the subset described below, plus the two pieces of invariant 5 that the soundness
theorem needs (a `call` names an entry of the program that has a contract, and
each `end` is an exit that contract allows). Invariants 3, 4 and 5 as a whole
are behind `checkInv3`, `checkInv4` and `checkInv5`, which report that they are
not implemented; `admit` runs all five.

Subset: no type parameters, existentials, borrows, facts, static arguments or
function values. Value types are `int`, `bool`, `Fault`, `Reason`, `Site`,
declared classes, `Empty+B` and `Ticket[B]` for one of the former six `B`.
`case` takes `bool` or `Empty+B`. Primitives are the builtin table `Prim`.

Each table the checker computes (definition sites, dominators) is validated by
a separate local check before use, so a wrong computation can only reject a
program, never admit one.
-/
import CoreK.Syntax

namespace CoreK

/-! ## Results -/

inductive Rule where
  | inv1 | inv2 | inv3 | inv4 | inv5
  /-- A construct outside the implemented subset. -/
  | subset
  /-- Σ itself is malformed. -/
  | sigma
  deriving Repr, DecidableEq, Inhabited

def Rule.name : Rule → String
  | .inv1 => "inv1" | .inv2 => "inv2" | .inv3 => "inv3" | .inv4 => "inv4" | .inv5 => "inv5"
  | .subset => "subset" | .sigma => "sigma"

structure Violation where
  rule : Rule
  /-- Stable short name of the failed check. -/
  code : String
  entry : String
  block : String
  detail : String
  deriving Repr, Inhabited

def Violation.show (v : Violation) : String :=
  s!"{v.rule.name}/{v.code} in {v.entry}{if v.block.isEmpty then "" else "." ++ v.block}: {v.detail}"

/-- Where a check runs: entry and block names for the report. -/
structure Where where
  entry : String := ""
  block : String := ""

abbrev CheckM := Except Violation

def fail {α : Type} (w : Where) (r : Rule) (code : String) (detail : Unit → String) : CheckM α :=
  .error { rule := r, code, entry := w.entry, block := w.block, detail := detail () }

def req (c : Bool) (w : Where) (r : Rule) (code : String) (detail : Unit → String) : CheckM Unit :=
  if c then .ok () else fail w r code detail

/-- Runs `f 0`, ..., `f (n-1)` and stops at the first violation. -/
def forIdx {ε : Type} (n : Nat) (f : Nat → Except ε Unit) : Except ε Unit := go 0
where
  go (i : Nat) : Except ε Unit :=
    if i < n then
      match f i with
      | .ok () => go (i + 1)
      | .error e => .error e
    else .ok ()
  termination_by n - i

/-! ## Subset types -/

inductive Kind where
  | int | bool | fault | reason | site | cls
  | opt (a : TyId)
  | ticket (a : TyId)
  | other
  deriving Repr, DecidableEq, Inhabited

def Kind.isBase : Kind → Bool
  | .int | .bool | .fault | .reason | .site | .cls => true
  | _ => false

def Program.isClass (p : Program) (n : String) : Bool :=
  p.typeDecls.any fun
    | .cls m => m == n
    | _ => false

def Program.kindOf (p : Program) (t : TyId) : Kind :=
  match p.types[t.toNat]? with
  | some (.named n args) =>
    if args.isEmpty then
      match n with
      | "int" => .int
      | "bool" => .bool
      | "Fault" => .fault
      | "Reason" => .reason
      | "Site" => .site
      | _ => if p.isClass n then .cls else .other
    else if n == "Ticket" && args.size == 1 then .ticket args[0]! else .other
  | some (.emptyPlus a) => .opt a
  | _ => .other

def Program.subsetTy (p : Program) (t : TyId) : Bool :=
  match p.kindOf t with
  | .opt a | .ticket a => (p.kindOf a).isBase
  | k => k.isBase

/-- The first type id of kind `k`, or `noRef`. -/
def Program.findTy (p : Program) (k : Kind) : TyId :=
  match (List.range p.types.size).find? (fun i => p.kindOf (UInt32.ofNat i) == k) with
  | some i => UInt32.ofNat i
  | none => noRef

def Program.contractOf (p : Program) (name : String) : Option Contract :=
  p.contracts.find? (·.name == name)

def Lit.fits : Kind → Lit → Bool
  | .int, .int _ | .bool, .bool _ | .site, .loc _ => true
  | _, _ => false

structure PrimSig where
  args : List Kind
  res : Kind

def Prim.sig : Prim → PrimSig
  | .addInt | .subInt | .mulInt => ⟨[.int, .int], .int⟩
  | .negInt => ⟨[.int], .int⟩
  | .eqInt | .ltInt | .leInt => ⟨[.int, .int], .bool⟩
  | .not => ⟨[.bool], .bool⟩
  | .and | .or => ⟨[.bool, .bool], .bool⟩

/-! ## Definition sites -/

/-- Where a variable is defined: a block parameter, a statement result, or a
payload name of arm `j` of a block's edge. -/
inductive Site where
  | none
  | param (b k : Nat)
  | stmt (b i : Nat)
  | arm (b j k : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Payload names of each arm of an edge; `park` has two arms. -/
def Edge.armBinds : Edge → Array (Array VarId)
  | .case _ arms | .call _ _ _ arms | .ask _ _ _ arms => arms.map (·.binds)
  | .park _ z _ r _ => #[#[z], #[r]]
  | _ => #[]

def Edge.targets : Edge → Array Target
  | .jump t => #[t]
  | .case _ arms | .call _ _ _ arms | .ask _ _ _ arms => arms.map (·.target)
  | .park _ _ t1 _ t2 => #[t1, t2]
  | _ => #[]

/-- Records the last definition site of every variable. `validateSites` then
rejects any variable with a second site. -/
def defSites (e : Entry) : Array Site := Id.run do
  let mut ds := Array.replicate e.vars.size Site.none
  for hb : b in [0:e.blocks.size] do
    let blk := e.blocks[b]
    for hk : k in [0:blk.params.size] do
      ds := ds.setIfInBounds blk.params[k].1.toNat (.param b k)
    for hi : i in [0:blk.stmts.size] do
      ds := ds.setIfInBounds blk.stmts[i].dst.toNat (.stmt b i)
    let arms := blk.edge.armBinds
    for hj : j in [0:arms.size] do
      for hk : k in [0:arms[j].size] do
        ds := ds.setIfInBounds arms[j][k].toNat (.arm b j k)
  return ds

def siteOf (ds : Array Site) (x : VarId) : Site := ds[x.toNat]?.getD .none

/-- Declared type of a variable defined by a parameter or a statement. -/
def varTyAt (e : Entry) : Site → TyId
  | .param b k => ((e.blocks[b]?).bind (·.params[k]?) |>.map (·.2)).getD noRef
  | .stmt b i => ((e.blocks[b]?).bind (·.stmts[i]?) |>.map Stmt.ty).getD noRef
  | _ => noRef

/-! ## Dominators -/

structure Dom where
  reach : Array Bool
  /-- Immediate dominator; `noRef` for the first block and unreachable blocks. -/
  idom : Array UInt32
  depth : Array Nat
  deriving Inhabited

def Dom.idomOf (d : Dom) (b : Nat) : Option Nat :=
  match d.idom[b]? with
  | some m => if m == noRef then none else some m.toNat
  | none => none

def Dom.depthOf (d : Dom) (b : Nat) : Nat := d.depth[b]?.getD 0

/-- `k` steps up the dominator tree. -/
def Dom.climb (d : Dom) : Nat → Nat → Option Nat
  | 0, b => some b
  | k + 1, b => match d.idomOf b with
    | some m => d.climb k m
    | none => none

/-- `a` dominates `b` in the recorded tree (reflexive). -/
def Dom.isAnc (d : Dom) (a b : Nat) : Bool :=
  d.depthOf a ≤ d.depthOf b && d.climb (d.depthOf b - d.depthOf a) b == some a

def succs (e : Entry) (b : Nat) : Array Nat :=
  match e.blocks[b]? with
  | some blk => (blk.edge.targets.map (·.block.toNat)).filter (· < e.blocks.size)
  | none => #[]

/-- Reachability, reverse postorder, and immediate dominators by the iterative
algorithm of Cooper, Harvey and Kennedy. -/
def computeDom (e : Entry) : Dom := Id.run do
  let n := e.blocks.size
  if n == 0 then return { reach := #[], idom := #[], depth := #[] }
  -- Iterative depth-first search for postorder.
  let mut reach := Array.replicate n false
  let mut post : Array Nat := #[]
  let mut stack : Array (Nat × Nat) := #[(0, 0)]
  reach := reach.set! 0 true
  let mut fuel := n * (n + 2) + 2
  while !stack.isEmpty && fuel > 0 do
    fuel := fuel - 1
    let (b, k) := stack.back!
    let ss := succs e b
    if h : k < ss.size then
      stack := stack.set! (stack.size - 1) (b, k + 1)
      let s := ss[k]
      if !reach[s]! then
        reach := reach.set! s true
        stack := stack.push (s, 0)
    else
      stack := stack.pop
      post := post.push b
  let mut po := Array.replicate n 0
  for h : i in [0:post.size] do
    po := po.set! post[i] i
  let rpo := post.reverse
  let mut preds : Array (Array Nat) := Array.replicate n #[]
  for b in rpo do
    for s in succs e b do
      preds := preds.modify s (·.push b)
  let mut idom : Array Nat := Array.replicate n n
  idom := idom.set! 0 0
  let mut changed := true
  let mut rounds := n + 2
  while changed && rounds > 0 do
    changed := false
    rounds := rounds - 1
    for b in rpo do
      if b == 0 then continue
      let mut cur := n
      for q in preds[b]! do
        if idom[q]! == n then continue
        if cur == n then
          cur := q
        else
          -- Walk both fingers up to their common ancestor.
          let mut a := q
          let mut c := cur
          let mut steps := 2 * n + 2
          while a != c && steps > 0 do
            steps := steps - 1
            while po[a]! < po[c]! && steps > 0 do
              steps := steps - 1
              a := idom[a]!
            while po[c]! < po[a]! && steps > 0 do
              steps := steps - 1
              c := idom[c]!
          cur := a
      if cur != n && idom[b]! != cur then
        idom := idom.set! b cur
        changed := true
  let mut depth := Array.replicate n 0
  for b in rpo do
    if b != 0 && idom[b]! < n then depth := depth.set! b (depth[idom[b]!]! + 1)
  let idomOut := (List.range n).toArray.map fun b =>
    if b == 0 || !reach[b]! || idom[b]! ≥ n then noRef else UInt32.ofNat idom[b]!
  return { reach, idom := idomOut, depth }

/-! ## Per-entry context -/

structure Ctx where
  p : Program
  e : Entry
  ds : Array Site
  dom : Dom
  /-- This entry's contract λ. -/
  c : Contract
  faultTy : TyId
  reasonTy : TyId

def ctxOf (p : Program) (eid : Nat) : Ctx :=
  let e := p.entries[eid]?.getD default
  { p, e, ds := defSites e, dom := computeDom e
    c := (p.contractOf e.name).getD default
    faultTy := p.findTy .fault, reasonTy := p.findTy .reason }

def Ctx.varTy (cx : Ctx) (x : VarId) : TyId := varTyAt cx.e (siteOf cx.ds x)

def Ctx.kind (cx : Ctx) (t : TyId) : Kind := cx.p.kindOf t

def Ctx.varName (cx : Ctx) (x : VarId) : String := cx.e.vars[x.toNat]?.getD s!"?{x}"

/-- `x` is defined at position `i` of block `b`: a parameter of `b`, an earlier
statement of `b`, or a parameter or statement of a block strictly dominating
`b`. Arm payload names are never in scope. -/
def Ctx.inScope (cx : Ctx) (b i : Nat) (x : VarId) : Bool :=
  match siteOf cx.ds x with
  | .param d _ => d == b || (d != b && cx.dom.isAnc d b)
  | .stmt d j => (d == b && j < i) || (d != b && cx.dom.isAnc d b)
  | _ => false

def Ctx.where_ (cx : Ctx) (b : Nat) : Where :=
  { entry := cx.e.name, block := (cx.e.blocks[b]?.map (·.name)).getD "" }

/-- Types the payload names of the arm being checked. -/
abbrev ArmCtx := Array (VarId × TyId)

def Ctx.atomOk (cx : Ctx) (b i : Nat) (arm : ArmCtx) (a : Atom) (t : TyId) : Bool :=
  match a with
  | .var x =>
    match arm.find? (·.1 == x) with
    | some (_, u) => u == t
    | none => cx.inScope b i x && cx.varTy x == t
  | .lit l => l.fits (cx.kind t)

def Ctx.atomKindOk (cx : Ctx) (b i : Nat) (a : Atom) (k : Kind) : Bool :=
  match a with
  | .var x => cx.inScope b i x && cx.kind (cx.varTy x) == k
  | .lit l => l.fits k

/-! ## Holdings -/

/-- Removes one holding for each atom in order. A literal supplies none. -/
def takeAll : List VarId → List Atom → Option (List VarId)
  | S, [] => some S
  | S, .var x :: as => if S.contains x then takeAll (S.erase x) as else none
  | _, .lit _ :: _ => none

def picks (xs : Array Atom) (pos : Array UInt32) : List Atom :=
  pos.toList.map fun k => (xs[k.toNat]?).getD (.lit .none)

def pickVars (xs : Array VarId) (pos : Array UInt32) : List VarId :=
  pos.toList.filterMap fun k => xs[k.toNat]?

/-- Atom that a target's parameter `y` stands for on this edge. -/
def substParam (params : Array (VarId × TyId)) (args : Array Atom) (y : VarId) : Atom :=
  match params.findIdx? (·.1 == y) with
  | some k => (args[k]?).getD (.var y)
  | none => .var y

/-- Holdings on the arms of a `case`: on `Full(z)` the scrutinee's holding is
now on `z`, on `Empty` it holds nothing. -/
def refine (S : List VarId) (x : VarId) (tag : String) (binds : Array VarId) : List VarId :=
  match tag, binds[0]? with
  | "Full", some z => S.map fun y => if y == x then z else y
  | "Empty", _ => S.filter (· != x)
  | _, _ => S

/-! ## Statements -/

def checkStmt (cx : Ctx) (b i : Nat) (S : List VarId) (s : Stmt) : CheckM (List VarId) := do
  let w := cx.where_ b
  req (cx.p.subsetTy s.ty) w .subset "type" fun _ => s!"statement {i}: type outside the subset"
  match s with
  | .pure _ ty op args =>
    match cx.kind ty, op.name with
    | .opt a, "Full" =>
      req (args.size == 1 && cx.atomOk b i #[] (args[0]?.getD (.lit .none)) a) w .inv1 "operand"
        fun _ => s!"statement {i}: Full takes one {a}"
      return S
    | .opt _, "Empty" =>
      req args.isEmpty w .inv1 "operand" fun _ => s!"statement {i}: Empty takes nothing"
      return S
    | k, _ =>
      let some prim := Prim.all[op.ref.toNat]? | fail w .inv1 "unknown-op" fun _ => s!"no primitive {op.name}"
      req op.args.isEmpty w .subset "static-args" fun _ => s!"{op.name}: static arguments"
      let sig := prim.sig
      req (args.size == sig.args.length) w .inv1 "arity" fun _ => s!"statement {i}: {op.name} arity"
      forIdx args.size fun j =>
        req (cx.atomKindOk b i (args[j]?.getD (.lit .none)) (sig.args.getD j .other)) w .inv1 "operand"
          fun _ => s!"statement {i}: operand {j} of {op.name}"
      req (k == sig.res) w .inv1 "result" fun _ => s!"statement {i}: {op.name} result type"
      return S
  | .load _ ty op args =>
    let some st := cx.p.storages[op.ref.toNat]? | fail w .inv1 "unknown-op" fun _ => s!"no storage {op.name}"
    req op.args.isEmpty w .subset "static-args" fun _ => s!"{op.name}: static arguments"
    req (args.size == st.locators.size) w .inv1 "arity" fun _ => s!"statement {i}: {op.name} arity"
    forIdx args.size fun j =>
      req (cx.atomOk b i #[] (args[j]?.getD (.lit .none)) (st.locators[j]?.getD noRef)) w .inv1 "operand"
        fun _ => s!"statement {i}: locator {j} of {op.name}"
    req (cx.kind ty == .opt st.content) w .inv1 "result" fun _ => s!"statement {i}: load gives Empty+ of the content"
    return S
  | .swap x ty op args new =>
    let some st := cx.p.storages[op.ref.toNat]? | fail w .inv1 "unknown-op" fun _ => s!"no storage {op.name}"
    req op.args.isEmpty w .subset "static-args" fun _ => s!"{op.name}: static arguments"
    req (args.size == st.locators.size) w .inv1 "arity" fun _ => s!"statement {i}: {op.name} arity"
    forIdx args.size fun j =>
      req (cx.atomOk b i #[] (args[j]?.getD (.lit .none)) (st.locators[j]?.getD noRef)) w .inv1 "operand"
        fun _ => s!"statement {i}: locator {j} of {op.name}"
    req (cx.kind ty == .opt st.content) w .inv1 "result" fun _ => s!"statement {i}: swap gives Empty+ of the content"
    req (st.access == .readWrite) w .inv1 "read-only" fun _ => s!"statement {i}: {op.name} is read-only"
    match new with
    | none => return if st.own then S ++ [x] else S
    | some a =>
      req (cx.atomOk b i #[] a st.content) w .inv1 "operand" fun _ => s!"statement {i}: stored value type"
      if st.own then
        match takeAll S [a] with
        | some S' => return S' ++ [x]
        | none => fail w .inv2 "store-unheld" fun _ => s!"statement {i}: stores a value without its holding"
      else return S

/-! ## Edges -/

def checkTarget (cx : Ctx) (b n : Nat) (arm : ArmCtx) (S : List VarId) (t : Target) : CheckM Unit := do
  let w := cx.where_ b
  let some tb := cx.e.blocks[t.block.toNat]? | fail w .inv1 "no-block" fun _ => s!"target {t.block} does not exist"
  req (t.args.size == tb.params.size) w .inv1 "target-arity" fun _ => s!"{tb.name} takes {tb.params.size}"
  forIdx t.args.size fun j =>
    req (cx.atomOk b n arm (t.args[j]?.getD (.lit .none)) ((tb.params[j]?.map (·.2)).getD noRef)) w .inv1
      "target-type" fun _ => s!"argument {j} to {tb.name}"
  req (S.map Atom.var == tb.contract.holds.toList.map (substParam tb.params t.args)) w .inv2 "edge-holds"
    fun _ => s!"holdings on the edge to {tb.name} differ from its contract"

/-- One arm: payload names typed by `tys`, positions `give` acquire holdings. -/
def checkArm (cx : Ctx) (b n : Nat) (S : List VarId) (tys : Array TyId) (give : Array UInt32)
    (arm : Arm) : CheckM Unit := do
  let w := cx.where_ b
  req (arm.binds.size == tys.size) w .inv1 "payload-arity" fun _ => s!"arm {arm.tag} binds {arm.binds.size}"
  checkTarget cx b n (arm.binds.zip tys) (S ++ pickVars arm.binds give) arm.target

/-- Each tag in `tags` has exactly one arm, and every arm has one of them. -/
def checkCover (w : Where) (tags : Array String) (arms : Array Arm) : CheckM Unit := do
  forIdx tags.size fun k =>
    req ((arms.filter (·.tag == tags[k]!)).size == 1) w .inv1 "arm-cover"
      fun _ => s!"answer {tags[k]!} needs exactly one arm"
  forIdx arms.size fun j =>
    req (tags.contains arms[j]!.tag) w .inv1 "arm-extra" fun _ => s!"no answer {arms[j]!.tag}"

def exitTys (cx : Ctx) (c : Contract) : ExitKind → Array TyId
  | .ok => c.outputs
  | .fault => #[cx.faultTy]
  | .stop => #[cx.reasonTy]

def exitGive (x : ExitSpec) : Array UInt32 := if x.kind == .ok then x.give else #[]

def findArm (arms : Array Arm) (tag : String) : Option Arm := arms.find? (·.tag == tag)

def checkEdge (cx : Ctx) (b : Nat) (S : List VarId) (edge : Edge) (n : Nat) : CheckM Unit := do
  let w := cx.where_ b
  match edge with
  | .jump t => checkTarget cx b n #[] S t
  | .case a arms =>
    let .var x := a | fail w .subset "case-literal" fun _ => "case on a literal"
    req (cx.inScope b n x) w .inv1 "undefined" fun _ => s!"case on undefined {cx.varName x}"
    match cx.kind (cx.varTy x) with
    | .bool =>
      checkCover w #["false", "true"] arms
      forIdx arms.size fun j => checkArm cx b n S #[] #[] (arms[j]?.getD default)
    | .opt c =>
      checkCover w #["Empty", "Full"] arms
      forIdx arms.size fun j =>
        let arm := arms[j]?.getD default
        let tys := if arm.tag == "Full" then #[c] else #[]
        checkArm cx b n (refine S x arm.tag arm.binds) tys #[] arm
    | _ => fail w .subset "case-type" fun _ => "case on a type other than bool or Empty+B"
  | .call (.var _) _ _ _ => fail w .subset "call-value" fun _ => "call through a function value"
  | .call (.op o) args _ arms =>
    req o.args.isEmpty w .subset "static-args" fun _ => s!"{o.name}: static arguments"
    let some ce := cx.p.entries[o.ref.toNat]? | fail w .inv5 "no-entry" fun _ => s!"no entry {o.name}"
    let some c := cx.p.contractOf ce.name | fail w .inv5 "no-contract" fun _ => s!"no contract {o.name}"
    req (args.size == c.inputs.size) w .inv1 "arity" fun _ => s!"{o.name} takes {c.inputs.size}"
    forIdx args.size fun j =>
      req (cx.atomOk b n #[] (args[j]?.getD (.lit .none)) (c.inputs[j]?.getD noRef)) w .inv1 "operand"
        fun _ => s!"argument {j} to {o.name}"
    let some S' := takeAll S (picks args c.take) | fail w .inv2 "take-unheld" fun _ => s!"{o.name} takes a holding not held"
    checkCover w (c.exits.map (·.kind.tag)) arms
    forIdx c.exits.size fun k =>
      let x := c.exits[k]?.getD default
      match findArm arms x.kind.tag with
      | some arm => checkArm cx b n S' (exitTys cx c x.kind) (exitGive x) arm
      | none => fail w .inv1 "arm-cover" fun _ => s!"no arm {x.kind.tag}"
  | .ask o args _ arms =>
    req o.args.isEmpty w .subset "static-args" fun _ => s!"{o.name}: static arguments"
    let some r := cx.p.requests[o.ref.toNat]? | fail w .inv1 "unknown-op" fun _ => s!"no request {o.name}"
    req (args.size == r.params.size) w .inv1 "arity" fun _ => s!"{o.name} takes {r.params.size}"
    forIdx args.size fun j =>
      req (cx.atomOk b n #[] (args[j]?.getD (.lit .none)) (r.params[j]?.getD noRef)) w .inv1 "operand"
        fun _ => s!"argument {j} to {o.name}"
    let some S' := takeAll S (picks args r.take) | fail w .inv2 "take-unheld" fun _ => s!"{o.name} takes a holding not held"
    checkCover w (r.replies.map (·.tag)) arms
    forIdx r.replies.size fun k =>
      let y := r.replies[k]?.getD default
      match findArm arms y.tag with
      | some arm => checkArm cx b n S' y.payload y.give arm
      | none => fail w .inv1 "arm-cover" fun _ => s!"no arm {y.tag}"
  | .park a z t1 r t2 =>
    let .var q := a | fail w .subset "park-literal" fun _ => "park on a literal"
    req (cx.inScope b n q) w .inv1 "undefined" fun _ => s!"park on undefined {cx.varName q}"
    let .ticket ta := cx.kind (cx.varTy q) | fail w .inv1 "ticket" fun _ => "park needs a Ticket[B]"
    checkArm cx b n S #[ta] #[] { tag := "resume", binds := #[z], target := t1 }
    checkArm cx b n S #[cx.reasonTy] #[] { tag := "stop", binds := #[r], target := t2 }
  | .endOk vals =>
    let some x := cx.c.exits.find? (·.kind == .ok) | fail w .inv5 "exit" fun _ => "the contract has no ok exit"
    req (vals.size == cx.c.outputs.size) w .inv1 "arity" fun _ => s!"ok gives {cx.c.outputs.size}"
    forIdx vals.size fun j =>
      req (cx.atomOk b n #[] (vals[j]?.getD (.lit .none)) (cx.c.outputs[j]?.getD noRef)) w .inv1 "operand"
        fun _ => s!"result {j}"
    match takeAll S (picks vals x.give) with
    | some [] => return ()
    | some _ => fail w .inv2 "leak" fun _ => "holdings left at the ok exit"
    | none => fail w .inv2 "give-unheld" fun _ => "the ok exit gives a holding not held"
  | .endFault a =>
    req (cx.c.exits.any (·.kind == .fault)) w .inv5 "exit" fun _ => "the contract has no fault exit"
    req (cx.atomKindOk b n a .fault) w .inv1 "operand" fun _ => "fault gives a Fault"
    req S.isEmpty w .inv2 "leak" fun _ => "holdings left at the fault exit"
  | .endStop a =>
    req (cx.c.exits.any (·.kind == .stop)) w .inv5 "exit" fun _ => "the contract has no stop exit"
    req (cx.atomKindOk b n a .reason) w .inv1 "operand" fun _ => "stop gives a Reason"
    req S.isEmpty w .inv2 "leak" fun _ => "holdings left at the stop exit"

/-- Statements from position `i`, then the edge. -/
def checkFrom (cx : Ctx) (b : Nat) (blk : Block) (i : Nat) (S : List VarId) : CheckM Unit :=
  if i < blk.stmts.size then
    match checkStmt cx b i S (blk.stmts[i]?.getD default) with
    | .ok S' => checkFrom cx b blk (i + 1) S'
    | .error v => .error v
  else checkEdge cx b S blk.edge blk.stmts.size
  termination_by blk.stmts.size - i

def checkBlock (cx : Ctx) (b : Nat) : CheckM Unit := do
  let w := cx.where_ b
  let blk := cx.e.blocks[b]?.getD default
  req (blk.contract.facts.isEmpty && blk.contract.borrows.isEmpty) w .subset "contract"
    fun _ => "facts and borrows in a block contract"
  forIdx blk.contract.holds.size fun k =>
    req (cx.inScope b 0 (blk.contract.holds[k]?.getD 0)) w .inv1 "contract-scope"
      fun _ => s!"contract holding {k} is not defined on arrival"
  forIdx blk.params.size fun k =>
    req (cx.p.subsetTy ((blk.params[k]?.map (·.2)).getD noRef)) w .subset "type"
      fun _ => s!"parameter {k}: type outside the subset"
  checkFrom cx b blk 0 blk.contract.holds.toList

/-! ## Tables -/

/-- Every definition site is the one recorded: no variable is defined twice. -/
def validateSites (cx : Ctx) : CheckM Unit :=
  forIdx cx.e.blocks.size fun b => do
    let blk := cx.e.blocks[b]?.getD default
    let w := cx.where_ b
    let dup := fun (x : VarId) (_ : Unit) => s!"{cx.e.vars[x.toNat]?.getD "?"} is defined more than once"
    forIdx blk.params.size fun k =>
      let x := (blk.params[k]?.map (·.1)).getD 0
      req (siteOf cx.ds x == .param b k) w .inv1 "redefined" (dup x)
    forIdx blk.stmts.size fun i =>
      let x := (blk.stmts[i]?.map Stmt.dst).getD 0
      req (siteOf cx.ds x == .stmt b i) w .inv1 "redefined" (dup x)
    let arms := blk.edge.armBinds
    forIdx arms.size fun j =>
      let bs := arms[j]?.getD #[]
      forIdx bs.size fun k =>
        let x := bs[k]?.getD 0
        req (siteOf cx.ds x == .arm b j k) w .inv1 "redefined" (dup x)

/-- Every recorded site defines its variable. -/
def validateSitesBack (cx : Ctx) : CheckM Unit :=
  forIdx cx.ds.size fun x =>
    let v := UInt32.ofNat x
    let real := match cx.ds[x]?.getD .none with
      | .none => true
      | .param b k => ((cx.e.blocks[b]?).bind (·.params[k]?) |>.map (·.1 == v)).getD false
      | .stmt b i => ((cx.e.blocks[b]?).bind (·.stmts[i]?) |>.map (·.dst == v)).getD false
      | .arm b j k =>
        ((cx.e.blocks[b]?).bind (fun blk => (blk.edge.armBinds[j]?).bind (·[k]?)) |>.map (· == v)).getD false
    req real { entry := cx.e.name } .inv1 "vars" fun _ => s!"variable {x}"

/-- The recorded dominator tree is consistent along every edge out of a
reachable block. -/
def validateDom (cx : Ctx) : CheckM Unit := do
  let d := cx.dom
  let n := cx.e.blocks.size
  let w : Where := { entry := cx.e.name }
  req (decide (0 < n) && d.reach[0]?.getD false && d.depthOf 0 == 0) w .inv1 "dom" fun _ => "first block"
  forIdx n fun b =>
    if b != 0 && d.reach[b]?.getD false then
      match d.idomOf b with
      | some m => req (m < n && d.depthOf b == d.depthOf m + 1) (cx.where_ b) .inv1 "dom" fun _ => "dominator depth"
      | none => fail (cx.where_ b) .inv1 "dom" fun _ => "no dominator"
    else .ok ()
  forIdx n fun src =>
    if d.reach[src]?.getD false then
      let ts := ((cx.e.blocks[src]?.map (·.edge.targets)).getD #[])
      forIdx ts.size fun k =>
        let tgt := ((ts[k]?.map (·.block.toNat)).getD n)
        req (tgt < n && d.reach[tgt]?.getD false &&
            (tgt == 0 || match d.idomOf tgt with
              | some m => d.isAnc m src
              | none => false)) (cx.where_ src) .inv1 "dominance"
          fun _ => s!"edge to block {tgt} leaves its dominator"
    else .ok ()

def validatePos (w : Where) (code : String) (pos : Array UInt32) (size : Nat) : CheckM Unit :=
  forIdx pos.size fun k =>
    req ((pos[k]?.map (fun i => decide (i.toNat < size))).getD false) w .sigma code
      fun _ => s!"position {k} out of range"

def checkContract (p : Program) (c : Contract) : CheckM Unit := do
  let w : Where := { entry := c.name }
  req (c.typeParams.isEmpty && c.pre.isEmpty) w .subset "contract" fun _ => "type parameters or preconditions"
  req ((c.inputs ++ c.outputs).all p.subsetTy) w .subset "type" fun _ => "contract type outside the subset"
  validatePos w "take" c.take c.inputs.size
  forIdx c.exits.size fun k => do
    let x := c.exits[k]?.getD default
    req ((c.exits.filter (·.kind == x.kind)).size == 1) w .sigma "exit" fun _ => s!"{x.kind.tag} listed twice"
    req (x.kind == .ok || x.give.isEmpty) w .sigma "exit" fun _ => s!"{x.kind.tag} gives nothing"
    validatePos w "give" x.give c.outputs.size

/-- Σ tables the subset reads. -/
def checkSigma (p : Program) : CheckM Unit := do
  -- `noRef` must not name a type.
  req (p.types.size < noRef.toNat) {} .sigma "types" fun _ => "too many types"
  forIdx p.storages.size fun k =>
    let st := p.storages[k]?.getD default
    req (st.locators.all p.subsetTy && (p.kindOf st.content).isBase) { entry := st.name } .subset "storage"
      fun _ => "storage type outside the subset"
  forIdx p.requests.size fun k => do
    let r := p.requests[k]?.getD default
    let w : Where := { entry := r.name }
    req (r.params.all p.subsetTy && r.borrows.isEmpty) w .subset "request" fun _ => "request outside the subset"
    validatePos w "take" r.take r.params.size
    forIdx r.replies.size fun j => do
      let y := r.replies[j]?.getD default
      req ((r.replies.filter (·.tag == y.tag)).size == 1) w .sigma "reply" fun _ => s!"reply {y.tag} listed twice"
      req (y.payload.all p.subsetTy) w .subset "request" fun _ => "reply type outside the subset"
      validatePos w "give" y.give y.payload.size
  forIdx p.contracts.size fun k => checkContract p (p.contracts[k]?.getD default)

/-- The entry against its contract λ, then every block. -/
def checkEntry (p : Program) (eid : Nat) : CheckM Unit := do
  let cx := ctxOf p eid
  let e := cx.e
  let w : Where := { entry := e.name }
  req (p.contractOf e.name).isSome w .inv1 "no-contract" fun _ => "no contract λ for this entry"
  req (e.typeParams.isEmpty && e.inputs == cx.c.inputs && e.outputs == cx.c.outputs) w .inv1 "signature"
    fun _ => "entry head differs from its contract"
  req (cx.ds.size == e.vars.size) w .inv1 "vars" fun _ => "variable table"
  validateSites cx
  validateSitesBack cx
  validateDom cx
  let first := e.blocks[0]?.getD default
  req (first.params.map (·.2) == cx.c.inputs) (cx.where_ 0) .inv1 "first-block"
    fun _ => "first block parameters differ from the entry inputs"
  req (first.contract.holds.toList == pickVars (first.params.map (·.1)) cx.c.take) (cx.where_ 0) .inv2 "entry-holds"
    fun _ => "first block holdings differ from what the contract takes"
  forIdx e.blocks.size fun b => checkBlock cx b

/-- Invariants 1 and 2 on the subset. -/
def check (p : Program) : CheckM Unit := do
  checkSigma p
  forIdx p.entries.size fun eid => checkEntry p eid

def notImplemented (r : Rule) : CheckM Unit :=
  fail {} r "not-implemented" fun _ => "this invariant is not checked yet"

def checkInv3 (_ : Program) : CheckM Unit := notImplemented .inv3
def checkInv4 (_ : Program) : CheckM Unit := notImplemented .inv4
def checkInv5 (_ : Program) : CheckM Unit := notImplemented .inv5

/-- Admission by all five invariants of §8.2.3. Fails until 3, 4 and 5 exist. -/
def admit (p : Program) : CheckM Unit := do
  check p
  checkInv3 p
  checkInv4 p
  checkInv5 p

end CoreK
