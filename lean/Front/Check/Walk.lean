import Front.Check.Literal
import Front.Check.Call

/-
The way through a body: one line for each form of the syntax, which gives the parts of the
checker the steps of what is inside. A form whose part is not there yet says so with
`Cx.unwritten`, after what is inside it.
-/

namespace Check.Walk
open Syntax Out

/-- One after the other. -/
local infixr:60 " ≫ " => Step.seq

/-- What a link stands behind. -/
structure Base where
  node  : UInt32
  /-- It is a name or a member, and stands for something (`Key.thing`). Else it has a value. -/
  thing : Bool
  /-- The node before its own dot. -/
  on    : Option UInt32
  /-- It stands behind `super`. -/
  super : Bool

/-- The member `x` of `self`, which stands at `n`. -/
def ofSelf (c : Cx) (self n : UInt32) (x : Types.NameId) (last : Bool) : Step :=
  Step.means n (if c.site.self then member c.site n c.view x else .refuse .noSelf (c.at_ self)) ≫ Read.step c n none true last

def literal? : Expr → Option Literal
  | .literal _ v => some v
  | .paren _ e => literal? e
  | _ => none

/-- The call at `l` of what `b` stands for. `args` works its arguments out. -/
def call (c : Cx) (l : Loc) (b : Base) (as : List Arg) (args : Step) : Step :=
  let given := as.map fun
    | .value e => { node := e.id, literal := literal? e : Call.Given }
    | .named l x e => { node := e.id, literal := literal? e, name := some (x.name, l.id) }
  if b.thing then Call.callee c l.id b.node b.on b.super l.damaged given ≫ args ≫ Call.finish c l.id b.on given
  else args ≫ .refused l.id (do .refuse (.notCallable (← look (.type b.node)).ty) (c.at_ l.id))

mutual

/-- Works out `e`. What is known of it then stands at `e.id` (`Got`). -/
def expr (c : Cx) : Expr → Step
  | .literal l v => Literal.literal c l.id v
  | .array l es => items c l.id es ≫ .array l.id (es.map (·.id))
  | .dict l es => entries c l.id es ≫ .dict l.id (es.filterMap keyId) (es.filterMap valueId)
  | .ternary l bs last => Literal.chain c l.id (last.id, expr c last) (branches c bs)
  | .paren l e => .want e.id (look (.goal l.id)) ≫ expr c e ≫ .same l.id e.id
  | .name l x => Read.name c l.id x ≫ Read.step c l.id none true true
  | .self l => Read.self c l.id
  | .super l => .refused l.id (.refuse .superValue (c.at_ l.id))
  | .type l _ => c.unwritten "names" l.id
  | .getNode l p => Read.path c l.id p
  | .lambda l .. => c.unwritten "functions" l.id
  | .postfix l base ls =>
    -- What the place wants is for the last link, which can go by it.
    (match ls.getLast? with | some last => .want last.id (look (.goal l.id)) | none => .stay) ≫ (match base with
      | .name b x => Read.name c b.id x ≫ Read.step c b.id none true false ≫ links c ⟨b.id, true, none, false⟩ ls
      | .self b => match ls with
        -- A member of `self` is one without anything before it, so no reference is counted for
        -- it (§4.3.1 point 3).
        | .member l (some x) :: ls => ofSelf c b.id l.id x.name ls.isEmpty ≫ links c ⟨l.id, true, none, false⟩ ls
        | ls => Read.self c b.id ≫ links c ⟨b.id, false, none, false⟩ ls
      -- Alone it is no value, and `super(...)` is the `_init` above.
      | .super b => match ls with
        | .member l (some x) :: .call k as :: ls =>
          Step.means l.id (above c.site b.id x.name) ≫ call c k ⟨l.id, true, none, true⟩ as (args c k.id 0 as)
            ≫ links c ⟨k.id, false, none, false⟩ ls
        | .call l as :: ls => args c l.id 0 as ≫ c.unwritten "classes" l.id ≫ links c ⟨l.id, false, none, false⟩ ls
        | ls => .refused b.id (.refuse .superValue (c.at_ b.id)) ≫ links c ⟨b.id, false, none, false⟩ ls
      | base => expr c base ≫ c.value base.id ≫ links c ⟨base.id, false, none, false⟩ ls)
    ≫ .same l.id ((ls.getLast?.map Link.id).getD base.id)
  | .binary l first rest =>
    if rest.any (·.1 matches .and | .or) then expr c first ≫ operands c rest ≫ c.unwritten "tests" l.id
    else expr c first ≫ chain c l.id first.id 0 rest
  -- The one number that has no literal without its minus (§1.3).
  | .unary l .negate (.literal _ .twoTo63) => Literal.literal c l.id (.int (-9223372036854775808))
  | .unary l op e => expr c e ≫ (if op matches .not then c.unwritten "tests" l.id else Operator.unary c l.id e.id op)
  | .await l e => expr c e ≫ c.unwritten "tasks" l.id
  | .cast l e _ | .typeTest l _ e _ => expr c e ≫ c.unwritten "tests" l.id
  | .hole l _ => c.hole l.id
where
  keyId : DictEntry → Option UInt32
    | .entry _ k _ => some k.id
    | .named l .. => some l.id
    | .missing _ => none
  valueId : DictEntry → Option UInt32
    | .entry _ _ v | .named _ _ v => some v.id
    | .missing _ => none

def items (c : Cx) (n : UInt32) : List Expr → Step
  | [] => .stay
  | e :: es => Literal.part n e.id Literal.item (expr c e) ≫ items c n es

def entries (c : Cx) (n : UInt32) : List DictEntry → Step
  | [] => .stay
  | .entry _ k v :: es => Literal.part n k.id Literal.key (expr c k) ≫ Literal.part n v.id Literal.entry (expr c v) ≫ entries c n es
  | .named l k v :: es => Literal.part n l.id Literal.key (Literal.text c l.id k) ≫ Literal.part n v.id Literal.entry (expr c v) ≫ entries c n es
  | .missing _ :: es => entries c n es

/-- The arms of a conditional, each with its condition. -/
def branches (c : Cx) : List (Expr × Expr) → List ((UInt32 × Step) × (UInt32 × Step))
  | [] => []
  | (v, k) :: bs => ((v.id, expr c v), (k.id, expr c k)) :: branches c bs

def operands (c : Cx) : List (SyntaxKinds.BinaryOp × Expr) → Step
  | [] => .stay
  | (_, e) :: es => expr c e ≫ operands c es

/-- The operators of one node, from the left: each runs before the next operand is worked out
(§4.2). `left` is the operand on the left, and then `n` itself with the result so far. -/
def chain (c : Cx) (n left : UInt32) (i : Nat) : List (SyntaxKinds.BinaryOp × Expr) → Step
  | [] => .stay
  | (op, e) :: es => expr c e ≫ Operator.binary c n left e.id op i ≫ chain c n n (i + 1) es

/-- The links behind `b`, each on the one before. -/
def links (c : Cx) (b : Base) : List Link → Step
  | [] => .stay
  | .member l x :: ls => (match x with
      | some x => Read.member c l.id b.node b.thing x.name ≫ Read.step c l.id (some b.node) false ls.isEmpty
      | none => c.hole l.id) ≫ links c ⟨l.id, true, some b.node, false⟩ ls
  | .call l as :: ls => call c l b as (args c l.id 0 as) ≫ links c ⟨l.id, false, none, false⟩ ls
  | .subscript l e :: ls => expr c e ≫ Operator.subscript c l.id b.node e.id ≫ links c ⟨l.id, false, none, false⟩ ls
  | .typeArgs l _ :: ls => c.unwritten "calls" l.id ≫ links c ⟨l.id, false, none, false⟩ ls
  | .try_ l :: ls => c.unwritten "tasks" l.id ≫ links c ⟨l.id, false, none, false⟩ ls

def args (c : Cx) (n : UInt32) (i : Nat) : List Arg → Step
  | [] => .stay
  | .value e :: as => Call.argument c n i { node := e.id, literal := literal? e } (expr c e) ≫ args c n (i + 1) as
  | .named l x e :: as =>
    Call.argument c n i { node := e.id, literal := literal? e, name := some (x.name, l.id) } (expr c e) ≫ args c n (i + 1) as

end

mutual

/-- Runs `s`. A statement has no value. -/
def stmt (c : Cx) : Stmt → Step
  | .expr l e => expr c e ≫ c.unwritten "flow" l.id
  | .var l _ _ _ e | .return_ l e => optional c e ≫ c.unwritten "flow" l.id
  | .const l _ _ _ e => expr c e ≫ c.unwritten "flow" l.id
  | .assign l _ target e => expr c target ≫ expr c e ≫ c.unwritten "places" l.id
  | .assert l e message => expr c e ≫ optional c message ≫ c.unwritten "flow" l.id
  | .if_ l bs last => ifs c bs ≫ (match last with | some (.mk _ b) => block c b | none => .stay) ≫ c.unwritten "flow" l.id
  | .while_ l e b => expr c e ≫ block c b ≫ c.unwritten "flow" l.id
  | .for_ l _ _ e b => expr c e ≫ block c b ≫ c.unwritten "flow" l.id
  | .match_ l e bs => expr c e ≫ (match bs with | .present _ bs => cases c bs | .missing _ => .stay) ≫ c.unwritten "patterns" l.id
  | .break_ l | .continue_ l | .breakpoint l => c.unwritten "flow" l.id
  | .pass _ | .skipped _ | .annotation _ => .stay
  | .hole l _ => c.hole l.id

def optional (c : Cx) : Option Expr → Step
  | some e => expr c e
  | none => .stay

def ifs (c : Cx) : List IfBranch → Step
  | [] => .stay
  | .mk _ e b :: bs => expr c e ≫ block c b ≫ ifs c bs

def cases (c : Cx) : List MatchBranch → Step
  | [] => .stay
  | .mk _ _ guard b :: bs => optional c guard ≫ block c b ≫ cases c bs

def block (c : Cx) : Syntax.Block → Step
  | .present _ ss => stmts c ss
  | .missing _ => .stay

def stmts (c : Cx) : List Stmt → Step
  | [] => .stay
  | s :: ss => stmt c s ≫ stmts c ss

end

end Check.Walk
