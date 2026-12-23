import Front.Check.Typed
import CoreK.Check

/-
How a row of Σ is written the first time that it is needed, for the rows whose operands and
result are types of the language. `Library`, which src/compiler/body/gen_library.py makes
of src/ops/library.e, has a definition for each of the library's: its type says
what the row takes and gives, so nobody can use it otherwise.
-/

namespace Check
open Types CoreK Out
open CoreE (Op)

/-! ## What a row needs first -/

mutual

/-- A storage family at types. -/
inductive Family where
  | mk (name : Lean.Name) (types locators : List Ty) (content : Ty) (access : Access) (shared : Bool) (pres wpres : List Need)
      (empty : Option String)

/-- `pre check(args) else fault`. -/
inductive Need where
  | mk (check : String) (args : List Leaf) (fault : String)

inductive Leaf where
  /-- An operand, by its place in the row, or a literal. -/
  | val (a : PArg)
  | read (f : Family) (args : List PArg)

end

/-- The number of the family, which gets its row. -/
def _root_.Check.Emit.Tables.raised (T : Emit.Tables) (fault : String) : Emit.Tables := (T.raiser fault).2

mutual

/-- The families that a check reads are in Σ too, and so is the request that raises its
error. -/
def Family.id (N : Names) : Family → W UInt32
  | .mk name types locators content access shared pres wpres empty => do
    let ts ← N.ids types
    let key : Emit.RowKey := ⟨name, ts.toArray⟩
    match (← get).tables.storages.ids[key]? with
    | some i => return i
    | none =>
      let locators ← N.ids locators
      let content ← N.id content
      let pres ← Family.needs N pres
      let wpres ← Family.needs N wpres
      modifyGet fun w =>
        let tables := match empty with | some k => w.tables.raised k | none => w.tables
        let (i, storages) := tables.storages.get key fun _ =>
          { name := N.row name, targs := ts.toArray, locators := locators.toArray, content, access, shared, pres, wpres, empty }
        (i, { w with tables := { tables with storages } })

def Family.needs (N : Names) : List Need → W (List Pre)
  | [] => pure []
  | .mk check args fault :: ns => do
    let args ← Family.leaves N args
    modify fun w => { w with tables := w.tables.raised fault }
    return { check, args, fault } :: (← Family.needs N ns)

def Family.leaves (N : Names) : List Leaf → W (List PLeaf)
  | [] => pure []
  | .val a :: ls => do return .val a :: (← Family.leaves N ls)
  | .read (.mk name types locators content access shared pres wpres empty) args :: ls => do
    let _ ← Family.id N (.mk name types locators content access shared pres wpres empty)
    let ts ← N.ids types
    return .read (N.row name) ts.toArray args :: (← Family.leaves N ls)

end

/-! ## What stands before the operands -/

mutual

/-- The type parameter stands in the type. -/
def _root_.Types.TyN.mentions {N : Type} (p : TypeParamId) : TyN N → Bool
  | .param q => p == q
  | .void | .variant | .builtin _ => false
  | .cls _ ts | .iface _ ts | .struct_ _ ts | .enum_ _ ts | .signal _ ts | .record _ ts => anyMentions p ts
  | .packedScene t | .option t | .task t | .settled t | .array t => t.mentions p
  | .result a b | .dict a b => a.mentions p || b.mentions p
  | .func _ ps qs none r => anyMentions p ps || anyMentions p qs || r.mentions p
  | .func _ ps qs (some t) r => anyMentions p ps || anyMentions p qs || t.mentions p || r.mentions p

def anyMentions {N : Type} (p : TypeParamId) : List (TyN N) → Bool
  | [] => false
  | t :: ts => t.mentions p || anyMentions p ts

end

/-- `Type[T]`, from the descriptions of the type parameters in `T` that the entry at hand
has got (§8.2.2). -/
def describe (N : Names) (t : Ty) (loc : Loc) : W Code := do
  let i ← N.id t
  let w ← get
  let used := w.descriptions.filterMap fun (p, x) => if t.mentions p then some (Out.Code.atom (.var x)) else none
  return .op (.rep i) used loc

/-- `Ctx`, a `Type[T]` for each of `types`, and the site, as far as the row has them. -/
def front (N : Names) (ctx : Bool) (types : List Ty) (site : Bool) (loc : Loc) : W (List Code) := do
  let x := (← get).ctx
  let ds ← types.mapM (describe N · loc)
  return (if ctx then [.atom (.var x)] else []) ++ ds ++ (if site then [.atom (.lit (.loc loc))] else [])

/-- The types of what `front` gives. -/
def frontTypes (N : Names) (ctx : Bool) (types : List Ty) (site : Bool) : W (List TyId) := do
  let named (n : String) (as : Array TyId := #[]) : W TyId := modifyGet fun w =>
    let (i, tables) := w.tables.named n as
    (i, { w with tables })
  let c ← if ctx then (fun i => [i]) <$> named "Ctx" else pure []
  let ds ← types.mapM fun t => do named "Type" #[← N.id t]
  let s ← if site then (fun i => [i]) <$> named "Site" else pure []
  return c ++ ds ++ s

/-! ## Rows by kind -/

/-- What a request does beside answering. -/
structure Does where
  yields : Bool := false
  fails  : Bool := false
  /-- The first operands of the row, before those of the language. -/
  ctx    : Bool := false
  types  : List Ty := []
  site   : Bool := false
  tag    : String := "done"
  /-- The answer that is an error, if it `fails`. -/
  fault  : String := "failed"
  /-- The row takes a `()` after its operands, as the values of a signal without
  parameters. -/
  unit   : Bool := false
  /-- The run time borrows each object, also one whose reference carries no holding (src/ops/ops.txt,
  `borrow objects`). -/
  objects : Bool := false

/-- The request `name` at `types`. The row is found by the name, which is made of numbers
where it comes from a declaration or the engine: `text` is only asked when it is new, and so is
`enters`, which gives the entry that the request wraps, with its contract. -/
def request (N : Names) {Γ : List Ty} {r : Ty} (name : Lean.Name) (types : List Ty) (lent : List Nat) (does : Does := {})
    (needs : Unit → List Need := fun _ => []) (moves : Bool := false) (text : Unit → String := fun _ => N.row name)
    (enters : Option (W String) := none) : Row Γ r where
  name
  lent
  moves
  -- Others can run before any request answers (08 §8.2.2).
  ends := true
  runs := does.yields
  before := if does.ctx || does.site || !does.types.isEmpty then front N does.ctx does.types does.site else fun _ => pure []
  pack := if does.unit then some fun loc es => do return es ++ [.op (.make (← N.id .void) "") [] loc] else none
  op ps r := do
    let ts ← N.ids types
    let key : Emit.RowKey := ⟨name, ts.toArray⟩
    match (← get).tables.requests.ids[key]? with
    | some i => return .ask i
    | none =>
      let first ← frontTypes N does.ctx does.types does.site
      let borrowed (i : Nat) : Bool := does.objects && lent.contains i && match Γ[i]? with | some (.cls ..) | some (.iface ..) | some (.packedScene _) => true | _ => false
      let ps ← ps
      let unit ← if does.unit then (fun u => [u]) <$> N.id .void else pure []
      let pres ← Family.needs N (needs ())
      let enters ← match enters with | some m => some <$> m | none => pure none
      let n := first.length
      modifyGet fun w =>
        let (fault, tables) := w.tables.named "Fault"
        let at_ (keep : Nat → Bool) : Array UInt32 :=
          ((List.range ps.length).filter fun i => keep i && tables.owns (ps.getD i 0)).toArray.map (.ofNat <| n + ·)
        let nothing := tables.types[r.toNat]? == some (.tuple #[])
        let (i, requests) := tables.requests.get key fun _ =>
          { name := text (), targs := ts.toArray, params := (first ++ ps ++ unit).toArray
            take := at_ fun i => !lent.contains i
            borrows := ((List.range ps.length).filter fun i => lent.contains i && tables.owns (ps.getD i 0) || borrowed i).toArray.map (.ofNat <| n + ·)
            yields := does.yields, enters, pres
            replies := #[{ tag := does.tag, payload := if nothing then #[] else #[r] }] ++
              if does.fails then #[{ tag := does.fault, payload := #[fault], kind := .fault }] else #[] }
        (.ask i, { w with tables := { tables with requests } })

/-- A primitive of Σ④, which only reads its operands. -/
def primitive (N : Names) {ps : List Ty} {r : Ty} (name : Lean.Name) (types : List Ty := [])
    (needs : Unit → List Need := fun _ => []) (text : Unit → String := fun _ => N.row name) : Row ps r where
  name
  lent := List.range ps.length
  op ps r := do
    let ts ← N.ids types
    let key : Emit.RowKey := ⟨name, ts.toArray⟩
    match (← get).tables.prims.ids[key]? with
    | some i => return .row i
    | none =>
      let ps ← ps
      let pres ← Family.needs N (needs ())
      modifyGet fun w =>
        let (i, prims) := w.tables.prims.get key fun _ =>
          { name := text (), targs := ts.toArray, params := ps.toArray, result := r, pres }
        (.row i, { w with tables := { w.tables with prims } })

/-- A read of a storage family. -/
def reading (N : Names) {ps : List Ty} {r : Ty} (name : Lean.Name) (family : Unit → Family) : Row ps r where
  name
  lent := List.range ps.length
  loads := true
  op _ _ := return .load (← (family ()).id N)

/-- The last operand goes into the slot, and what stood there goes with the statement. -/
def writing (N : Names) {ps : List Ty} (content : Ty) (family : Unit → Family) : Row (ps ++ [content]) .void where
  lent := List.range ps.length
  ends := true
  old := some do
    let i ← N.id content
    modifyGet fun w => let (e, tables) := w.tables.type (.emptyPlus i) (N.weight content); (e, { w with tables })
  op _ _ := return .swapIn (← (family ()).id N)

/-- The type of the language that the kind of a primitive's operand is. -/
def kindTy : CoreK.Kind → Ty
  | .bool => .builtin .bool
  | _ => .builtin .int

/-- A primitive that Core-K knows itself: `addInt`, `notBool`. -/
def core (p : Prim) (_ : Names) : Row (p.sig.args.map kindTy) (kindTy p.sig.res) where
  name := .mkSimple p.name
  lent := List.range p.sig.args.length
  op _ _ := do
    -- The request that raises what it checks for: `divInt` refuses a zero.
    if let some c := p.pre then modify fun w => { w with tables := w.tables.raised c.fault }
    return .prim p

/-! Values of `Option` and `Result`, made of what they hold. -/
section
variable {t a e : Ty}
def makeSome (_ : Names) : Row [t] (.option t) := { name := `Some, op := fun _ r => pure (.make r "Some"), moves := true }
def makeNone (_ : Names) : Row [] (.option t) := { name := `None, op := fun _ r => pure (.make r "None"), moves := true }
def makeOk (_ : Names) : Row [a] (.result a e) := { name := `Ok, op := fun _ r => pure (.make r "Ok"), moves := true }
def makeErr (_ : Names) : Row [e] (.result a e) := { name := `Err, op := fun _ r => pure (.make r "Err"), moves := true }
end

/-- What a function takes that some arguments can be left out of: all of them as one value of a
sum, with an arm for each number that can be given, whose last has the tail too (§8.2.1
point 3). -/
structure Packed where
  sum   : TyId
  /-- `Seg[W]`, for a tail of `W`. -/
  tail  : Option TyId
  fixed : Nat

def Packed.of (N : Names) (req opt : List Ty) (rest : Option Ty) : W Packed := do
  let fixed := req ++ opt
  let is ← N.ids fixed
  let tail ← rest.mapM fun t => do
    let i ← N.id t
    modifyGet fun w => let (j, tables) := w.tables.type (.named "Seg" #[i]) (N.weigh t); (j, { w with tables })
  let arms := (List.range (opt.length + 1)).map fun k =>
    let j := req.length + k
    (s!"A{j}", ((is.take j ++ if j = fixed.length then tail.toList else []).map ("", ·)).toArray)
  let held := (fixed ++ rest.toList).foldl (fun w t => w.with (N.weigh t)) {}
  let sum ← modifyGet fun w => let (i, tables) := w.tables.type (.sum arms.toArray) held; (i, { w with tables })
  return { sum, tail, fixed := fixed.length }

/-- The arguments `es` as that value. -/
def Packed.make (p : Packed) (loc : Loc) (es : List Code) : Code :=
  let given := min es.length p.fixed
  let tail := match p.tail with
    | some j => if given = p.fixed then [Code.op (.make j "") (es.drop given) loc] else []
    | none => []
  .op (.make p.sum s!"A{given}") (es.take given ++ tail) loc

/-- A call of a function value, which is lent. -/
def calling (N : Names) {ps : List Ty} {r : Ty} : Row (Ty.mkFunc false ps [] none r :: ps) r where
  lent := [0]
  ends := true
  runs := true
  before := front N true [] false
  op _ _ := pure .value

/-- The type parameter of an entry of the library with this letter. -/
def libraryParam (letter : Char) : Ty := .param ⟨⟨library, 0⟩, letter.toNat⟩

/-- An entry of the library, which has the type parameters `params` with their bounds, at
`types`. `sig` is what it takes and gives. -/
def libraryEntry (N : Names) {ps : List Ty} {r : Ty} (name : Lean.Name) (params : List (Char × List String)) (types : List Ty)
    (sig : Unit → List Ty × Ty) (lent : List Nat) : Row ps r where
  name
  lent
  ends := true
  runs := true
  before := front N true types false
  op ps r := do
    let ts ← N.ids types
    let key : Emit.RowKey := ⟨name, ts.toArray⟩
    -- What the entry takes: its context, a description for each type, and the operands, of
    -- which it borrows those that are lent.
    let inputs (types : List Ty) (ps : List TyId) : W (List TyId) := do
      let first ← frontTypes N true types false
      let rest ← ps.zipIdx.mapM fun (p, i) => modifyGet fun w =>
        if lent.contains i && (w.tables.owns p) then
          let (b, tables) := w.tables.type (.borrow p) {}
          (b, { w with tables })
        else (p, w)
      return first ++ rest
    let outputs (r : TyId) : W (Array TyId) := return if (← get).tables.types[r.toNat]? == some (.tuple #[]) then #[] else #[r]
    if types.isEmpty then
      match (← get).tables.contracts.ids[key]? with
      | some i => return .via i
      | none =>
        let inputs ← inputs types (← ps)
        let outputs ← outputs r
        return .via (← contract key [] inputs outputs)
    match (← get).tables.insts.ids[key]? with
    | some i => return .inst i
    | none =>
      if !(← get).tables.contracts.ids.contains ⟨name, #[]⟩ then
        let (takes, gives) := sig ()
        let inputs ← inputs (params.map (libraryParam ·.1)) (← N.ids takes)
        let outputs ← outputs (← N.id gives)
        let _ ← contract ⟨name, #[]⟩ params inputs outputs
      let inputs ← inputs types (← ps)
      let outputs ← outputs r
      modifyGet fun w =>
        let (i, insts) := w.tables.insts.get key fun _ =>
          { name := name.toString, targs := ts.toArray, inputs := inputs.toArray, outputs }
        (.inst i, { w with tables := { w.tables with insts } })
where
  contract (key : Emit.RowKey) (params : List (Char × List String)) (inputs : List TyId) (outputs : Array TyId) : W UInt32 := do
    let typeParams ← params.mapM fun (name, bounds) => do
      let bounds ← bounds.mapM fun b => modifyGet fun w => let (i, tables) := w.tables.named b; (i, { w with tables })
      return ({ name := String.singleton name, bounds := bounds.toArray } : CoreK.TypeParam)
    modifyGet fun w =>
      let (i, contracts) := w.tables.contracts.get key fun _ =>
        { name := key.name.toString, typeParams := typeParams.toArray, inputs := inputs.toArray, outputs, delta := some false
          thread := none, version := none, exits := #[⟨.ok⟩, ⟨.fault⟩, ⟨.stop⟩], effects := #[] }
      (i, { w with tables := { w.tables with contracts } })

end Check
