module

public import Types.Dec.Conv
public import Types.Spec.Common

public section

/-! Building a value for a target and inferring a common type (§3.2). -/

namespace Types
namespace Common

def arrayTarget : Ty → Option Ty
  | .array t => some t
  | .variant | .builtin .bareArray => some .variant
  | .builtin b => b.elem?.map TyN.builtin
  | _ => none

def dictTarget : Ty → Option (Ty × Ty)
  | .dict k v => some (k, v)
  | .variant | .builtin .bareDict => some (.variant, .variant)
  | _ => none

mutual
/-- A singleton Some(g) adds exactly one layer to the type inferred for g. -/
def check (H : Hier) (Δ : Env) (next : List Src → Option Ty) : Src → Ty → Bool
  | .val o s, t => (conv H Δ o s t).isSome
  | .none, t => t == .variant || (Meet.payload t).isSome
  | .some g, t => match t with
    | .option u => check H Δ next g u
    | _ => t == .variant && (next [g]).any fun s => (conv H Δ g.origin (.option s) t).isSome
  | .array es, t => (arrayTarget t.peel.2).any fun u => checkAll H Δ next es u
  | .dict ks vs, t => (dictTarget t.peel.2).any fun (k, v) =>
    checkAll H Δ next ks k && checkAll H Δ next vs v
  | .ok g, t => (Meet.arms t.peel.2).any fun p => check H Δ next g p.1
  | .err g, t => (Meet.arms t.peel.2).any fun p => check H Δ next g p.2

def checkAll (H : Hier) (Δ : Env) (next : List Src → Option Ty) : List Src → Ty → Bool
  | [], _ => true
  | g :: gs, t => check H Δ next g t && checkAll H Δ next gs t
end

/-- A typed source fixes the group if every other source already has that
type or is a literal for the same kind of container. -/
def accepts (t : Ty) : Src → Bool
  | .val _ u => u == t
  | .array _ => t.isArrayLike
  | .dict .. => t.isDictLike
  | _ => false

def fixed (gs : List Src) : Option Ty :=
  (gs.findSome? Src.ty?).filter fun t => gs.all (accepts t)

def elements : Src → Option (List Src)
  | .array es => some es
  | _ => none

def entries : Src → Option (List Src × List Src)
  | .dict ks vs => some (ks, vs)
  | _ => none

def isResult : Src → Bool
  | .val _ (.result ..) | .ok _ | .err _ => true
  | _ => false

def success : Src → Option Src
  | .val _ (.result a _) => some (.val {} a)
  | .ok g => some g
  | _ => none

def failure : Src → Option Src
  | .val _ (.result _ e) => some (.val {} e)
  | .err g => some g
  | _ => none

def combine (next : List Src → Option Ty) (mk : Ty → Ty → Ty) (xs ys : List Src) : Option Ty :=
  (next xs).bind fun x => (next ys).map (mk x)

/-- In a group of classes, no implemented interface can contribute a
class other than Object. Follow only the declared base and class bounds. -/
def bases (H : Hier) (Δ : Env) : Ty → List Ty
  | .cls c args => (H.cls? c).toList.flatMap fun e =>
    e.base.toList.map fun b => b.ty.subst (Subst.of e.typeParams args)
  | .packedScene _ => [H.scene]
  | .param p => (upsOf H Δ (.param p)).filter TyN.isClass
  | _ => []

def lineage (H : Hier) (Δ : Env) (n : Nat) (s : Ty) : List Ty :=
  if s = H.object then []
  else s :: match n with
    | 0 => []
    | k + 1 => (bases H Δ s).flatMap (lineage H Δ k)

def ancestors (H : Hier) (Δ : Env) (classes : Bool) (s : Ty) : List Ty :=
  if classes then
    ((bases H Δ s).flatMap fun u => lineage H Δ (H.height u) u) ++ [H.object]
  else (Meet.above H Δ s).map Upper.ty

/-- Nominal supertypes include the source itself. A typed scene can also
go up inside its root before dropping the root altogether. -/
def candidates (H : Hier) (Δ : Env) (classes : Bool) (s : Ty) : List Ty :=
  let plain := ancestors H Δ classes s
  match s with
  | .packedScene r => (candidates H Δ classes r).map TyN.packedScene ++ plain
  | _ => s :: plain

/-- If a bare class or interface participates, no typed scene can be an
upper bound. Start there so no scene root needs to be resolved. -/
def seed (ts : List Ty) : Option Ty :=
  (ts.find? fun t => match t with | .packedScene _ => false | _ => true) <|> ts.head?

def least (H : Hier) (Δ : Env) (ts : List Ty) (classes : Bool) : Option Ty :=
  let acceptsAll := fun u : Ty => (!classes || u.isClass) && ts.all (sub H Δ · u)
  (seed ts).bind fun s =>
    if acceptsAll s then some s
    else
      let us := (candidates H Δ classes s).filter acceptsAll
      us.find? fun t => us.all (sub H Δ t)

def tasks (H : Hier) (Δ : Env) (next : List Src → Option Ty) (pack : Ty → Ty)
    (rs : List Ty) : Option Ty :=
  ((next (rs.map (.val {}))).filter fun t => rs.all (keeps H Δ · t)).map pack

/-- Rule out unrelated types before asking for any enum declarations. -/
def numeric (H : Hier) (ts : List Ty) : Bool :=
  ts.all (fun t => match t with | .enum_ .. => true | _ => t.isNumber) && ts.all H.isNumeric

def typed (H : Hier) (Δ : Env) (next : List Src → Option Ty) (ts : List Ty) : Option Ty :=
  (if ts.all (Ty.classLike Δ) then least H Δ ts true
    else if ts.all (Meet.object Δ) then least H Δ ts false else none) <|>
  (if ts.all Ty.isFunc then ts.find? (fun t => ts.all (keeps H Δ · t)) else none) <|>
  ((ts.mapM Meet.taskResult).bind (tasks H Δ next TyN.task)) <|>
  ((ts.mapM Meet.settledResult).bind (tasks H Δ next TyN.settled)) <|>
  (if ts.all Ty.isTextOrPath then some (.builtin .string) else none) <|>
  ((vectorPairs.find? fun p => ts.all fun t => t == .builtin p.1 || t == .builtin p.2).map
    fun p => .builtin p.2) <|>
  (if numeric H ts then
    some (if .builtin .float ∈ ts then .builtin .float else .builtin .int)
   else none)

/-- The second component records when recursive groups already checked all
new constructions. Existing values still need the full target. -/
def inside (H : Hier) (Δ : Env) (next : List Src → Option Ty) (gs : List Src) :
    Option (Ty × Bool) :=
  if gs.isEmpty then none
  else match fixed gs with
  | some t => some (t, false)
  | none =>
    if gs.any (fun g => g.ty? == some .variant) then some (.variant, false)
    else
      (((gs.mapM elements).bind fun ess => (next ess.flatten).map TyN.array) <|>
       ((gs.mapM entries).bind fun ps =>
         combine next TyN.dict (ps.map Prod.fst).flatten (ps.map Prod.snd).flatten) <|>
       (if gs.all isResult then combine next TyN.result (gs.filterMap success) (gs.filterMap failure)
        else none)).map (·, true) <|>
      ((gs.mapM Src.ty?).bind (typed H Δ next)).map (·, false)

/-- Only the payloads that can start another group count towards the bound.
A function, for instance, contributes its whole signature as one source. -/
def typeDepth : Ty → Nat
  | .option t | .task t | .settled t => typeDepth t + 1
  | .result a e => max (typeDepth a) (typeDepth e) + 1
  | _ => 1

mutual
def depth : Src → Nat
  | .val _ t => typeDepth t
  | .none => 1
  | .some g | .ok g | .err g => depth g + 1
  | .array es => depths es + 1
  | .dict ks vs => max (depths ks) (depths vs) + 1

def depths : List Src → Nat
  | [] => 0
  | g :: gs => max (depth g) (depths gs)
end

def infer (H : Hier) (Δ : Env) : Nat → List Src → Option Ty
  | 0, _ => none
  | n + 1, gs =>
    let next := infer H Δ n
    let cores := gs.filterMap (·.peel.2)
    (inside H Δ next cores).bind fun (u, built) =>
      let t := Ty.atDepth (Meet.largest (fun g : Src => g.peel.1) gs) u
      if gs.all (fun g => (built && g.peel.2.any Src.isNew) || check H Δ next g t)
      then some t else none

end Common

/-- The common type of the sources, if they have one (`Common`). -/
def common (H : Hier) (Δ : Env) (gs : List Src) : Option Ty :=
  Common.infer H Δ (Common.depths gs) gs

/-- Decides `Fits`. -/
def fits (H : Hier) (Δ : Env) (g : Src) (t : Ty) : Bool :=
  Common.check H Δ (common H Δ) g t

end Types
