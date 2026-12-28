module

public import Front.Build.Emit.Code

public section

/-
An entry of a class, and the row that says what the class uses it for.
-/

namespace Front.Build.Emit
open Front.Check.Program
open Types

/-- The entry `c`, whose code the class `cls` has. `names` are those of its parameters behind the context, and behind the
receiver where it has one. -/
def entry (cls : DeclId) (c : Callee) (names : List String) (code : Locals → M CoreE.Expr) : M CoreE.EEntry := do
  modify ({ · with vars := #[], free := 0, top := 0, labels := #[] })
  let (_, k) ← contractOf c
  let ctx ← fresh "ctx"
  let self ← if ← c.onObject then some <$> fresh "self" else pure none
  let xs ← names.mapM fresh
  let params := ctx :: self.toList ++ xs
  unless k.inputs.size == params.length do stop s!"{k.name} takes another number of values"
  let body ← withReader ({ · with ctxs := k.ctxs })
    (code { cls, ctx, self, vars := xs.zipIdx.map fun (x, i) => (i, .var x) })
  let s ← get
  return { name := k.name, params := params.zip k.inputs.toList, outputs := k.outputs.toList, body
           vars := s.vars, labels := s.labels }

/-- The class `cls` uses the entry `c` for `key`. -/
def implement (cls : DeclId) (key : String) (c : Callee) : M Unit := do
  let owner ← symbolOf cls .self
  let (_, k) ← contractOf c
  let row : CoreK.Impl := { owner, key, entry := k.name }
  discard <| put key (← get).sigma.impls (fun i => i.owner == owner && i.key == key) row
    fun p => { p with impls := p.impls.push row }

def launch (body : Callee) (handle : Ty) (ctx : CoreE.EVar) (args : List CoreE.Expr)
    (convert : Option (CoreK.TyId × UInt32) := none) : M CoreE.Expr := do
  let body := (← contractOf body).2
  let t ← coreType handle
  let some row := (← get).sigma.taskRequest body t (convert.map (·.1)) | stop "the task does not match its entry"
  let after := convert.toList.map fun (_, i) => CoreE.Expr.op (.ask i) [] .none
  return .op (.ask (← addRequest row)) (.atom (.var ctx) :: args ++ after) .none

end Front.Build.Emit
