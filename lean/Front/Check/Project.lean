import Front.Check.Body
import Front.Naming
import Front.Text

/-
What the writer asks of a project (`Names`): what Core-E calls its types and rows
(`Front.Naming`), and what the values of its types hold (docs/spec 08 §8.2.1).
-/

namespace Check
open Types CoreK Out
open Front (DeclView BodyId)

namespace Project
variable (v : DeclView)

/-! ## What values hold -/

/-- The first class above `c` that is none of this language. -/
def native (c : ClassRef) : Option ClassRef :=
  ((ascend (σ := Unit) (α := Unit) (fun _ _ _ => pure (.on ())) (fun _ _ _ => pure ()) (fun _ c => pure c) v.walkBound () c []).run v ()).1.toOption

/-- The class is `RefCounted` or below, or `Object`, which can be one. So can an external script. -/
def isCounted (c : ClassRef) : Bool :=
  match native v c with
  | some (.engine n) => n = Front.Word.Object || engine 64 n
  | _ => true
where
  /-- The engine's classes are not that deep. -/
  engine : Nat → NameId → Bool
    | 0, _ => true
    | k + 1, n => n = Front.Word.RefCounted || match (v.fact (.hostClass (.engine n))).bind (·.base) with
      | some (.engine b) => engine k b
      | _ => false

/-- What a value of the type holds. `fuel` bounds the structs in structs, of which there are no more
than the project has. -/
def weigh : (fuel : Nat) → Ty → Emit.Weight
  | 0, _ => {}
  | fuel + 1, t => match t with
    | .void | .record [0xFFFFFFFF] _ => {}
    | .builtin b =>
      if [.string, .stringName, .nodePath].contains b || b.elem?.isSome then { owns := true }
      else if [.bareArray, .bareDict, .bareSignal, .bareCallable].contains b then .handle
      else {}
    | .variant | .func .. | .task _ | .param _ => .handle
    | .signal .. => { owns := true }
    | .cls c _ => if isCounted v c then object else {}
    | .iface .. | .packedScene _ => object
    | .array t | .settled t => { owns := true, seen := (weigh fuel t).seen }
    | .dict a b => { owns := true, seen := (weigh fuel a).seen || (weigh fuel b).seen }
    | .option t => weigh fuel t
    | .result a b => (weigh fuel a).with (weigh fuel b)
    | .record _ ts => (ts.map (weigh fuel)).foldl .with {}
    | .struct_ s args => fields fuel s args
    | .enum_ (.script e) args => ((v.fact (.members e)).map (fields fuel · args)).foldl .with {}
    | .enum_ (.engine ..) _ => {}
where
  object : Emit.Weight := { owns := true, object := true, seen := true }
  /-- Of a struct, or of a case. -/
  fields (fuel : Nat) (d : DeclId) (args : List Ty) : Emit.Weight :=
    ((v.fact (.members d)).map fun f => match v.decl? f, v.item (.type f .value) with
      | some { kind := .field, .. }, some t => weigh fuel (if args.isEmpty then t.ty else t.ty.subst ((v.scopeIds d).zip args))
      | _, _ => {}).foldl .with {}

/-! ## What things are called -/

def text (n : NameId) : String := v.fact (.text n)

def builtin (b : Builtin) : String := v.shown (.builtin b)

def typeText (d : DeclId) : String := ((v.typeSym? d).map (·.text)).getD s!"script.?{d.file}_{d.path}"

/-- The type that `d` stands in. -/
def owner (d : DeclId) : Option Front.TypeName := ((v.decl? d).bind (·.parent)).bind v.typeName?

/-- The row `what` of the declaration `d` (`Front.Check.Rows`). -/
def row (what : Lean.Name) (d : DeclId) : String :=
  let x := ((v.decl? d).bind (·.name)).elim "" (text v)
  let of (t : Option Front.TypeName) (w : Front.Of) : String := match t with
    | some t => (Front.Sym.of t w).text
    | none => s!"{what}.?{d.file}_{d.path}"
  match what with
  | `decl => v.pathText d
  | `member => of (owner v d) (.member x)
  | `static => of (owner v d) (.static x)
  | `func => of (owner v d) (.code (.func x))
  | `default => of (owner v d) (.code (.init x))
  | `call => of (owner v d) (.slot (.call x))
  | `get => of (owner v d) (.slot (.get x))
  | `set => of (owner v d) (.slot (.set x))
  | `new => of (v.typeName? d) .new
  | `alive => "rt.binding_live." ++ typeText v d
  | `signal => "signal." ++ of (owner v d) (.signal x)
  | w => s!"{w}.{typeText v d}"

def names : Names where
  host
    | .engine n => (Front.Sym.engine (text v n)).text
    | .script d => typeText v d
  decl := typeText v
  enum := typeText v
  param p := (Front.Sym.param p.idx ((((v.decl? p.owner).bind (·.typeParams[p.idx]?)).elim "" (text v)))).text
  builtin := builtin v
  field := text v
  own := row v
  weight := weigh v ((v.fact .counts).datas + 64)
  parts t := match t with
    | .struct_ s args => [("", fields s args)]
    | .enum_ (.script e) args => (v.fact (.members e)).filterMap fun c =>
        match v.decl? c with
        | some { kind := .case, name := some x, .. } => some (text v x, fields c args)
        | _ => none
    | _ => []
  conversionError := .struct_ Front.conversionError []
where
  fields (d : DeclId) (args : List View) : List View :=
    let ps := v.scopeIds d
    (v.fact (.members d)).filterMap fun f => match v.decl? f, v.item (.type f .value) with
      | some { kind := .field, .. }, some t => some (if args.isEmpty then t else t.subst (ps.zip args))
      | _, _ => none

/-! ## A body and a file -/

/-- One body, as its file has it. A part that is missing is said once, and what stands behind it
says nothing of it again. -/
def body (N : Names) (b : BodyId) (t : b.role.Tree) : BodyOut :=
  let s := runBody v N b t {}
  { diags := once false s.reports.reverse }
where
  once (seen : Bool) : List Diag → List Diag
    | [] => []
    | d :: ds => if d.issue matches .internal _ then if seen then once true ds else d :: once true ds else d :: once seen ds

end Project
end Check
