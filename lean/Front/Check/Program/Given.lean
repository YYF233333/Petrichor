module

public import Front.Check.Program.Project.Outline
public import Front.Check.Body

public section

/-
What the arguments of annotations are worth (§2.5): constants (§3.6.3), found by the judges of every other constant, with the
names that the code has where the annotation stands.

In a function only the walk through its body (`Check.Walk`) knows these names, and only while it is there: what a lambda declares
is gone behind it. That walk goes past annotations. So it is taken once more through a body in which each argument is the value of a
constant in the place of its annotation, and of what it says there only that about the arguments counts. The check of the body itself
says all else.
-/

namespace Front.Check.Program
open Types Out Syntax SyntaxKinds

/-! ## Literals -/

def constOf : Literal → Option ConstVal
  | .int n => some (.int n)
  | .twoTo63 => none
  | .float x => some (.float x)
  | .string s => some (.string s)
  | .stringName s => some (.stringName s)
  | .nodePath s => some (.nodePath s)
  | .bool b => some (.bool b)
  | .null | .none => some .none

/-- The value of an argument that is written as a literal. It is the same everywhere. -/
def literal : Expr → Option ConstVal
  | .literal _ x => constOf x
  | .paren _ e => literal e
  | .unary _ .negate (.literal _ (.int n)) => some (.int (-n))
  | .unary _ .negate (.literal _ (.float x)) => some (.float (x ^^^ 0x8000000000000000))
  | _ => none

/-! ## Outside of functions -/

/-- The value of the argument at the node `n`, which has been worked out. -/
def given (c : Check.Cx) (n : UInt32) : Judge Check.St ConstVal := do
  if (← Check.look (.worth n)) matches .uncomputed .. then Check.unwritten "constants" (c.at_ n)
  Check.constant c.site.piece n

/-- Works `args` out, each by itself, as an initial value is (`Check.constantValue`). -/
def working (args : List Expr) (c : Check.Cx) : Check.Step :=
  .each <| (args.map (·.grouped)).map fun e =>
    (c.valueFor e.id (pure none) (Check.Walk.expr c e)).seq (.worth e.id (Check.Constant.worth c e))

/-- What `k` finds once `args` have been worked out. Names in them mean what they do in the scope of the owner of `b`, and
places in them are in `b`. -/
def arguments {α : Type} (v : DeclView) (b : BodyId) (args : List Expr) (k : Check.Cx → Judge Check.St α) :
    Except Reason α × List Diag :=
  Check.inside v b (working args) k

/-! ## In the code of a function -/

/-- `const x = e` in the place of an annotation at `loc`. No file has a name with this number. -/
def constantOf (loc : Loc) (e : Raw) : Raw :=
  slotted .constDecl loc (data := .name (some ⟨0xFFFFFFFD - e.loc.id, loc.first⟩)) fun
    | Slot.Var.initializer => some e
    | _ => none

mutual

/-- The code `r`, in which each argument of an annotation is the value of a constant instead. All nodes keep their numbers. -/
def asking : Raw → Raw
  | .slots kind form loc attrs data a b c d e =>
    .slots kind form loc attrs data (askingIn a) (askingIn b) (askingIn c) (askingIn d) (askingIn e)
  | .list kind form loc attrs data items => .list kind form loc attrs data (askingAll items)
  | .chain loc one rest => .chain loc (asking one) (askingOperands rest)

def askingIn : Option Raw → Option Raw
  | none => none
  | some r => some (asking r)

def askingAll : List Raw → List Raw
  | [] => []
  | .list .annotation _ loc _ _ args :: rest => args.map (constantOf loc) ++ askingAll rest
  | r :: rest => asking r :: askingAll rest

def askingOperands : List (BinaryOp × Raw) → List (BinaryOp × Raw)
  | [] => []
  | (op, r) :: rest => (op, asking r) :: askingOperands rest

end

/-- What an argument is worth, by its first word in the file, and what is wrong with it. -/
structure Argued where
  word  : UInt32
  value : Except Reason ConstVal
  diags : List Diag

/-- Those of the annotations in a body of `d` that are no literals. `code` is the body as the file has it. An argument in code
that the check does not go through has a reason and no diagnostic. -/
def arguedIn (v : DeclView) (d : DeclId) (role : Role) (code : Raw) : List Argued :=
  let r := code.alone
  let args := (r.nodes.filter (·.kind == .annotation)).flatMap (·.items)
  let args := args.filter fun e => ((Expr.ofRaw? e).bind literal).isNone
  if args.isEmpty then [] else
  match treeFrom (asking r) role, v.decl? d, (Check.scopeEnv (σ := Unit) d).run v () with
  | some t, some e, (.ok Δ, _) =>
    let b : BodyId := ⟨d, role⟩
    let c := Check.Cx.ofBody v b Δ
    let s := (Check.runIn c v b e t).2
    args.map fun e =>
      let within (report : Diag) : Bool := match report.at_ with
        | .code { spot := .node id, .. } | .code { spot := .name id, .. } | .code { spot := .operator id _, .. } =>
          e.loc.id ≤ id && id < e.loc.id + e.nodes.length.toUInt32
        | _ => false
      let (value, more) := (given c e.loc.id).run v s
      { word := code.loc.first + e.loc.first, value, diags := Judge.firsts (s.reports.reverse.filter within ++ more) }
  | _, _, _ => []

end Front.Check.Program
