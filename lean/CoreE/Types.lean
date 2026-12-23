/-
The type table of a Core-E program, completed.

The lowering gives each Core-K variable a type of the table, also where Core-E
writes none: the `Empty+A` that a slot gives, the `&A` of a part whose whole is
only lent, and the types that the parts of a declared type have at its arguments.
`complete` adds what is missing at the end of the table, so no id changes. Who
makes a program, from text or in the front end, calls it before `checkE`.
-/
import CoreE.Syntax
import CoreK.Check

namespace CoreE
open CoreK

namespace Types

abbrev Table := Array TyNode

def intern (n : TyNode) : StateM Table TyId := do
  match (← get).findIdx? (· == n) with
  | some i => return .ofNat i
  | none => modify (·.push n); return .ofNat ((← get).size - 1)

/-- Type `t` with `σ` for the type parameters. `fuel` is the depth of the type. -/
def subst (σ : List (String × TyId)) : Nat → TyId → StateM Table TyId
  | 0, t => return t
  | fuel + 1, t => do
    let go := subst σ fuel
    match (← get)[t.toNat]? with
    | none => return t
    | some (.named n as) =>
      if as.isEmpty then return (σ.lookup n).getD t else intern (.named n (← as.mapM go))
    | some (.option a) => intern (.option (← go a))
    | some (.tuple as) => intern (.tuple (← as.mapM go))
    | some (.record fs) => intern (.record (← fs.mapM fun (x, a) => return (x, ← go a)))
    | some (.sum arms) => intern (.sum (← arms.mapM fun (tag, fs) => return (tag, ← fs.mapM fun (x, a) => return (x, ← go a))))
    | some (.func as o rest r) => intern (.func (← as.mapM go) o (← rest.mapM go) (← go r))
    | some (.emptyPlus a) => intern (.emptyPlus (← go a))
    | some (.borrow a) => intern (.borrow (← go a))
    | some (.exist x a) => intern (.exist x (← go a))

/-- What the values of a declared type `n[args]` are made of: the types that
`Program.declKind` looks up. -/
def parts (p : Program) (n : String) (args : Array TyId) : StateM Table Unit := do
  for d in p.typeDecls do
    if let .data m ps body := d then
      if m == n && ps.size == args.size then
        let types : List TyId := match (← get)[body.toNat]? with
          | some (.record fs) => fs.toList.map (·.2)
          | some (.tuple as) => as.toList
          | some (.sum arms) => arms.toList.flatMap (·.2.toList.map (·.2))
          | _ => []
        for t in types do discard <| subst (ps.toList.zip args.toList) (← get).size t

/-- One round over the table: the parts of the types that are there, and the
borrow of each that carries a holding. -/
def round (p : Program) : StateM Table Unit := do
  for (n, i) in (← get).toList.zipIdx do
    if let .named m args := n then parts p m args
    let q := { p with types := ← get }
    if q.owns (.ofNat i) && !q.borrowish (.ofNat i) then discard <| intern (.borrow (.ofNat i))

/-- Rounds until nothing is new. A declared type whose parts grow without end
(`type N[X] = (next: N[Array[X]]?)`) stops at the bound, and `checkTypes` finds
the part that is missing. -/
def rounds (p : Program) : Nat → StateM Table Unit
  | 0 => return
  | k + 1 => do
    let size := (← get).size
    round p
    if (← get).size != size then rounds p k

end Types

/-- `p` with every type that its lowering needs. -/
def EProgram.complete (p : EProgram) : EProgram :=
  let slots : StateM Types.Table Unit := do
    for n in ["int", "bool", "Fault", "Reason", "Site"] do discard <| Types.intern (.named n #[])
    for st in p.sigma.storages do
      -- What a slot gives up, and what it is read as (`loadTy`).
      discard <| Types.intern (.emptyPlus st.content)
      if p.sigma.owns st.content then discard <| Types.intern (.emptyPlus (← Types.intern (.borrow st.content)))
    -- The stop self-check reads plan(t) with t: &Task (`planned`).
    if p.sigma.storages.any (·.name == "rt.task_plan") then
      discard <| Types.intern (.borrow (← Types.intern (.named "Task" #[])))
  let ((), types) := (do slots; Types.rounds p.sigma 8 : StateM Types.Table Unit).run p.sigma.types
  -- `op[borrow]` lends a value of any type.
  let lend : StateM Types.Table Unit := do
    let p := { p.sigma with types }
    for k in List.range types.size do
      let t := UInt32.ofNat k
      if p.plainTy t && p.kindOf t != .ctx then discard <| Types.intern (.borrow t)
  { p with sigma := { p.sigma with types := (lend.run types).2 } }

end CoreE
