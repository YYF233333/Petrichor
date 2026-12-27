module

public import Types.Spec.Wf

public section

/-! Deciding the shape of types and declarations. -/

namespace Types

/-- Decides `ShapedTy`. -/
def shapedTy (H : Hier) (Δ : Env) (t : Ty) : Bool :=
  match t with
  | .void => false
  | .variant | .builtin _ => true
  | .cls c ts => (H.cls? c).any fun e => ts.length == e.typeParams.length && all ts
  | .iface i ts => (H.iface? i).any fun e => ts.length == e.typeParams.length && all ts
  | .struct_ s ts => (H.struct? s).any fun e => ts.length == e.typeParams.length && all ts
  | .enum_ (.script d) ts => (H.enum? d).any fun e => ts.length == e.typeParams.length && all ts
  | .enum_ (.engine o n) ts => ts.isEmpty && (H.engineEnum? o n).isSome
  | .packedScene u | .option u | .array u => shapedTy H Δ u
  | .dict u v | .result u v => shapedTy H Δ u && shapedTy H Δ v
  | .task u | .settled u => u == .void || shapedTy H Δ u
  | .func _ ps qs r u =>
      (r.isNone || qs.getLast? != r) && all ps && all qs && rest r &&
        (u == .void || shapedTy H Δ u)
  | .signal _ ps => all ps
  | .record ns ts => ns.length == ts.length && 2 ≤ ts.length && decide ns.Nodup && all ts
  | .param p => (Δ.bound? p).isSome
where
  all : List Ty → Bool
    | [] => true
    | u :: us => shapedTy H Δ u && all us
  rest : Option Ty → Bool
    | none => true
    | some u => shapedTy H Δ u

/-- Decides `ShapedEnv`. -/
def shapedEnv (H : Hier) (Δ : Env) : Bool :=
  decide (Δ.map TypeParam.id).Nodup &&
    Δ.all fun p => p.bound.uppers.all fun u => shapedTy H Δ u.ty

/-- A single lookup gives both the arity and the depth of a parent interface. -/
def shapedParent (H : Hier) (Δ : Env) (depth : Nat) (i : IfaceApp) : Bool :=
  (H.iface? i.iface).any fun d =>
    d.depth < depth && i.args.length == d.typeParams.length && shapedTy.all H Δ i.args

/-- Decides `ShapedClass`. -/
def shapedClass (H : Hier) (c : ClassRef) (e : ClassEntry) : Bool :=
  (e.base.isNone == (c == .engine H.objectId)) &&
  (e.base.isNone || 0 < e.depth) &&
  (match c with
    | .script _ => true
    | .engine _ => e.typeParams.isEmpty && e.implements.isEmpty &&
        e.base.all fun b => b.cls matches .engine _) &&
  shapedEnv H e.typeParams &&
  e.base.all (fun b => (H.cls? b.cls).any fun d =>
    d.depth < e.depth && b.args.length == d.typeParams.length && shapedTy.all H e.typeParams b.args) &&
  e.implements.all (shapedParent H e.typeParams e.depth)

/-- Decides `ShapedIface`. -/
def shapedIface (H : Hier) (e : IfaceEntry) : Bool :=
  (e.parents.isEmpty || 0 < e.depth) &&
  shapedEnv H e.typeParams && e.parents.all (shapedParent H e.typeParams e.depth)

/-- Decides `ShapedStruct`. -/
def shapedStruct (H : Hier) (s : DeclId) (e : StructEntry) : Bool :=
  shapedEnv H e.typeParams &&
    e.fields.all fun f => (H.fieldTy? s f.name).any (shapedTy H e.typeParams)

/-- Decides `ShapedEnum`. -/
def shapedEnum (H : Hier) (e : EnumEntry) : Bool :=
  shapedEnv H e.typeParams &&
    match e.cases with
    | .plain _ => true
    | .payload cs => cs.all fun c => c.2.all fun f => shapedTy H e.typeParams f.2

end Types
