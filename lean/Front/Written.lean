module

public import Front.Resolve
public import Front.Syntax

public section

/-
What a type written in the source is to the lookup of names: the syntax tree's
types and paths, and the expressions that can be read as types (§1.4.2),
as `Written`. No name is looked up here; whether `A[B]` is a type is for
`resolve` to tell.
-/

namespace Front
open Types Syntax

namespace Written

/-- The `?` after a type, as many as there are. -/
def options (at_ : UInt32) (w : Written) : Nat → Written
  | 0 => w
  | n + 1 => .option at_ (options at_ w n)

mutual

def ofType : TypeExpr → Written
  | .path p n => options (idOf p) (ofPath p) n.toNat
  | .paren loc t n => options loc.id (ofType t) n.toNat
  | .func loc async params ret =>
    match params with
    | .present _ ps =>
      .func loc.id async (fixed false ps) (fixed true ps) (tail ps) (match ret with
        | some r => some (ofType r)
        | none => none)
    | .missing l => .hole l.id
  | .hole loc _ => .hole loc.id

/-- A type path as `extends`, a constraint or a pattern has it. -/
def ofPath : TypePath → Written
  | .mk _ root members cut =>
    let w := ofMembers (ofSegment none root) members
    match cut with
    | some loc => .hole loc.id
    | none => w

def ofMembers (w : Written) : List TypeSegment → Written
  | [] => w
  | s :: ss => ofMembers (ofSegment (some w) s) ss

def ofSegment (of : Option Written) : TypeSegment → Written
  | .mk loc n args =>
    let w := match of with
      | none => .name loc.id n
      | some o => .member loc.id o n
    match args with
    | [] => w
    | a :: as => .apply loc.id w (ofType a :: ofTypes as)

def ofTypes : List TypeExpr → List Written
  | [] => []
  | t :: ts => ofType t :: ofTypes ts

/-- The parameters of a function type that may be left out, or the others. -/
def fixed (optional : Bool) : List FuncTypeParam → List Written
  | [] => []
  | .param _ rest elided t :: ps =>
    if !rest && elided == optional then ofType t :: fixed optional ps else fixed optional ps
  | .missing loc :: ps => if optional then fixed optional ps else .hole loc.id :: fixed optional ps

/-- The type after `...`. -/
def tail : List FuncTypeParam → Option Written
  | [] => none
  | .param _ rest _ t :: ps => if rest then some (ofType t) else tail ps
  | .missing _ :: ps => tail ps

def idOf : TypePath → UInt32
  | .mk loc .. => loc.id

end

mutual

/-- An expression where a type can stand: the argument of `[...]` after a name,
what `.try_from` follows, the argument of `@owner`. -/
def ofArg (pre : NameId) : Expr → Written
  | .paren _ e => ofArg pre e
  | .type _ t => ofType t
  | .postfix loc (.paren _ e) links =>
    -- After parentheses a type goes on with `?` alone.
    if links.all (fun | .try_ _ => true | _ => false) then options loc.id (ofArg pre e) links.length
    else .value loc.id
  | e => ofExpr pre e

/-- The initializer of a constant that may name a type (§2.3): a path with
type arguments and `?`, which starts with a name or with `preload` of a file.
Any other expression, one in parentheses too, is a value. `pre` is the number of
the name `preload`. -/
def ofExpr (pre : NameId) : Expr → Written
  | .name loc n => .name loc.id n
  | .hole loc _ => .hole loc.id
  | .postfix loc base links =>
    match base, links with
    | .name _ n, .call at_ [.value (.literal _ (.string path))] :: ls =>
      -- No declaration takes the name of a direct call from it (§2.3).
      if n == pre then ofLinks pre (.preload at_.id path) ls else .value loc.id
    | .name at_ n, ls => ofLinks pre (.name at_.id n) ls
    | .hole at_ _, _ => .hole at_.id
    | _, _ => .value loc.id
  | .paren loc _ | .super loc | .self loc | .literal loc _ | .getNode loc _ | .array loc _ | .dict loc _
  | .lambda loc .. | .binary loc .. | .unary loc .. | .await loc _ | .cast loc .. | .typeTest loc ..
  | .ternary loc .. | .type loc _ => .value loc.id

def ofLinks (pre : NameId) (w : Written) : List Link → Written
  | [] => w
  | .member loc m :: ls => ofLinks pre (match m with | some m => .member loc.id w m.name | none => .hole loc.id) ls
  | .subscript loc e :: ls => ofLinks pre (.apply loc.id w [ofArg pre e]) ls
  | .typeArgs loc ts :: ls => ofLinks pre (.apply loc.id w (ofTypes ts)) ls
  | .try_ loc :: ls => ofLinks pre (.option loc.id w) ls
  | .call loc _ :: _ => .value loc.id

end

end Written
end Front
