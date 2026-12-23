/-
Expressions: spec 01 §1.4.2 with §1.5, and the functions in them.
-/
import Grammar.Blocks
import Grammar.Ranks
import Grammar.Types

namespace Grammar
open Syntax SyntaxKinds

/-! ## Values with a name and a type -/

/-- [1.4.1] `[ ":" type ] [ ( "=" | ":=" ) value ]`: the type, whether it is left to the
value by `:=`, and the value. -/
def typeAndValue {α : Type} (deeper : Deeper) (value : Read α) : Read (Option TypeExpr × Bool × Option α) := do
  -- [1.4.1.3a] Blanks can stand between `:` and `=`, and `:=` is instead of a type.
  if ← takes (.sign ":=") then return (none, true, some (← value))
  if ← takes (.sign ":") then
    if ← takes (.sign "=") then return (none, true, some (← value))
    let type ← deeper.type
    return (some type, false, ← optional (takes (.sign "=")) value)
  return (none, false, ← optional (takes (.sign "=")) value)

/-! ## The parameters of a function -/

/-- [1.4.1] `param` -/
def param (deeper : Deeper) : Read Param := placed do
  let rest ← takes (.sign "...")
  let name ← declared
  let (type, inferred, value) ← typeAndValue deeper do
    -- [1.4.1.3b] `...` in place of a default.
    if ← takes (.sign "...") then return none else return some (← deeper.expr loosest)
  return (.mk · rest (some name) type inferred (value matches some none) value.join)

/-- [1.4.1.3c] -/
def given : Param → Given
  | .mk _ rest _ _ _ elided default => ⟨rest, elided || default.isSome⟩

/-- [1.4.1] `signature`: the parameters and the type of the result. -/
def signature (deeper : Deeper) : Read (Params × Option TypeExpr) := do
  let params ← placed do
    let items ← list "(" ")" (param deeper)
    if !inOrder (items.map given) then refuse "1.4.1.3c" "the parameters are out of order"
    return (.present · items)
  return (params, ← optional (takes (.sign "->")) deeper.type)

/-- [1.4.1.3b] A function with a body has a value for a parameter that can be left out,
and one without has `...`. -/
def defaultsFit (body : Bool) : Params → Bool
  | .present _ items => items.all fun (.mk _ _ _ _ _ elided default) => if body then !elided else default.isNone
  | .missing _ => true

/-- [1.4.1] `lambda_expr` -/
def lambda (deeper : Deeper) : Read Expr := placed do
  let async ← takes (.word "async")
  need "func"
  let name ← optional (return (← next).identifier?.isSome) identifier
  let (params, ret) ← signature deeper
  if !defaultsFit true params then refuse "1.4.1.3b" "`...` stands for a default"
  need ":"
  return (.lambda · async name params ret (← lambdaBody deeper))

/-! ## Values that no operator is in -/

/-- [1.4.2c] The parts of a node's path: `[ "%" ]` and a name or a text. -/
def pathPart? : Read (Option String) := do
  let unique := (← next) == .sign "%"
  let name ← if unique then ahead 0 else next
  match name with
  | .word text | .literal (.string text) =>
    if unique then take
    take
    return some (if unique then "%" ++ text else text)
  | _ => return none

/-- [1.4.2c] `$`, or a `%` where a value begins, and as many parts as there are. -/
def nodePath : Read Expr := placed do
  let root := (← takes (.sign "$")) && (← takes (.sign "/"))
  match ← pathPart? with
  | none => refuse "1.4.2c" "the path has no name"
  | some first =>
    let more ← many do
      let left ← get
      if ← takes (.sign "/") then
        if let some part ← pathPart? then return some part
        set left
      return none
    return (.getNode · (some ((if root then "/" else "") ++ "/".intercalate (first :: more))))

/-- [1.4.2b] An entry of a dictionary. -/
def dictEntry (deeper : Deeper) : Read DictEntry := placed do
  let key := match ← next with
    | .literal (.string text) => some text
    | token => token.identifier?
  match key, ← ahead 0 with
  | some key, .sign "=" =>
    take
    take
    return (.named · key (← deeper.expr loosest))
  | _, _ =>
    let key ← deeper.expr loosest
    need ":"
    return (.entry · key (← deeper.expr loosest))

/-- [1.4.2b] Every entry is `name = value`, or every one is `key: value`. -/
def oneStyle (entries : List DictEntry) : Bool :=
  entries.all (· matches .named ..) || entries.all (· matches .entry ..)

/-- [1.4.2f2], [1.4.2f3] The type of a function in parentheses, which is no value: only
`.try_from(` can follow it. -/
def functionType? (deeper : Deeper) : Read (Option Expr) := do
  let first := (← get).index
  let found ← attempt do
    let type ← deeper.type
    if !isFunction type then refuse "1.4.2f3" "this can be a value"
    return type
  let some type := found | return none
  match ← next, ← ahead 0, ← ahead 1 with
  | .sign ".", .word "try_from", .sign "(" => return some (.type (← since first) type)
  | _, _, _ => refuse "1.4.2f3" "the type of a function is no value"

/-- [1.4.2a] -/
def atom (deeper : Deeper) : Read Expr := do
  if ← atFunc then return ← lambda deeper
  match ← next with
  | .literal value => word (.literal · value)
  -- [1.3.2a], [1.3.2b]
  | .word "true" => word (.literal · (.bool true))
  | .word "false" => word (.literal · (.bool false))
  | .word "null" => word (.literal · .null)
  | .word "None" => word (.literal · .none)
  | .word "self" => word .self
  | .word "super" => word .super
  | .sign "(" =>
    if let some type ← functionType? deeper then return type
    placed do return (.paren · (← brackets "(" ")" (deeper.expr loosest)))
  | .sign "[" => placed do return (.array · (← list "[" "]" (deeper.expr loosest)))
  | .sign "{" => placed do
    let entries ← list "{" "}" (dictEntry deeper)
    if !oneStyle entries then refuse "1.4.2b" "the dictionary has entries of both kinds"
    return (.dict · entries)
  | .sign "$" | .sign "%" => nodePath
  | _ => placed do return (.name · (← identifier).name)
where
  word (make : Loc → Expr) : Read Expr := placed do take; return make

/-! ## What can stand behind a value -/

/-- [1.4.2d], [1.4.2f1] What a value ends in, as far as brackets behind it depend on it. -/
inductive Tail where
  /-- A name: `[...]` can be type arguments, and it can be called. -/
  | name
  /-- `[...]` behind a name: it can be called. -/
  | typeArgs
  | other
  deriving DecidableEq

def Tail.behind (before : Tail) : Link → Tail
  | .member .. => .name
  | .subscript .. => if before = .name then .typeArgs else .other
  | .typeArgs .. => .typeArgs
  | .call .. | .try_ .. => .other

/-- [1.4.2d] In parentheses a value is what it is without them. -/
def tail : Expr → Tail
  | .name .. | .super .. => .name
  | .paren _ inner => tail inner
  | .postfix _ base links => links.foldl Tail.behind (tail base)
  | _ => .other

/-- [1.4.2e] -/
def argument (deeper : Deeper) : Read Arg := do
  match (← next).identifier?, ← ahead 0 with
  | some _, .sign "=" => placed do
    let name ← identifier
    take
    return (.named · name (← deeper.expr loosest))
  | _, _ => return .value (← deeper.expr loosest)

/-- [1.4.2e] The arguments by place stand before those by name. -/
def placesFirst (args : List Arg) : Bool :=
  (args.dropWhile (· matches .value ..)).all (· matches .named ..)

/-- [1.5a], [1.5b] One more link, a `?` only if `question`. -/
def link (deeper : Deeper) (question : Bool) (before : Tail) : Read (Option Link) := do
  match ← next with
  | .sign "." => return some (← placed do take; return (.member · (← ident Token.memberName?)))
  | .sign "?" => if question then return some (← placed do take; return .try_) else return none
  | .sign "(" => return some <| ← placed do
    if before = .other then refuse "1.4.2d" "only a name can be called"
    let args ← list "(" ")" (argument deeper)
    if !placesFirst args then refuse "1.4.2e" "an argument by place behind one by name"
    return (.call · args)
  | .sign "[" => return some <| ← placed do
    -- [1.4.2f1], [1.4.2f3], [1.4.2f5]
    if before = .name then
      if let some types ← attempt (onlyTypeArgs deeper) then return (.typeArgs · types)
    return (.subscript · (← brackets "[" "]" (deeper.expr loosest)))
  | _ => return none

/-- [1.4.2a], [1.4.2d] Behind `super` or `super.m`, and their type arguments, stands a call. -/
def superCalls : List Link → Bool
  | .member .. :: links | links => match links with
    | .call .. :: _ | .typeArgs .. :: .call .. :: _ | .subscript .. :: .call .. :: _ => true
    | _ => false

/-- [1.5a], [1.5b] `base`, which began with the word `first`, with the links behind it. -/
def linked (deeper : Deeper) (question : Bool) (first : UInt32) (base : Expr) : Read Expr := do
  let (links, _) ← repeated ([], tail base) fun (links, before) => do
    match ← link deeper question before with
    | some link => return some (link :: links, before.behind link)
    | none => return none
  let links := links.reverse
  if base matches .super .. && !superCalls links then refuse "1.4.2d" "`super` stands before a call only"
  if links.isEmpty then return base else return .postfix (← since first) base links

/-! ## Operators [1.5] -/

/-- An operand: what the operators of a rank below `rank` make of the words here, up to the
first one that stands between two operands. Those before an operand can begin any one, and
take what stands behind them by a rank of their own. -/
def operand (deeper : Deeper) (rank : Nat) : Read Expr := do
  let first := (← get).index
  match ← operator Role.opens with
  | some ⟨own, _, .before op⟩ =>
    take
    let value ← deeper.expr (own + 1)
    return .unary (← since first) op value
  | some ⟨own, _, .await⟩ =>
    take
    -- The `?` has the same rank, and does not belong to the operand.
    let value ← deeper.expr own
    linked deeper (own < rank) first (.await (← since first) value)
  | _ => linked deeper (2 < rank) first (← atom deeper)

/-- `left op right`, which goes on with the operators of the same rank in `left`. -/
def chain (loc : Loc) (left : Expr) (op : BinaryOp) (right : Expr) : Expr :=
  match left with
  | .binary _ first rest =>
    if rest.all (·.1.level = op.level) then .binary loc first (rest ++ [(op, right)])
    else .binary loc left [(op, right)]
  | _ => .binary loc left [(op, right)]

/-- `value if condition else last`, in one with those in `last`. -/
def choice (loc : Loc) (value condition last : Expr) : Expr :=
  match last with
  | .ternary _ branches last => .ternary loc ((value, condition) :: branches) last
  | _ => .ternary loc [(value, condition)] last

/-- [1.5] The operators of a rank below `rank`, from the left: each takes what stands before
it, and behind it what binds tighter. -/
def expr (deeper : Deeper) (rank : Nat) : Read Expr := do
  let first := (← get).index
  repeated (← operand deeper rank) fun left => do
    let some ⟨own, words, role⟩ ← operator Role.joins | return none
    if own ≥ rank then return none
    words.forM fun _ => take
    match role with
    | .between op =>
      let right ← deeper.expr own
      return some (chain (← since first) left op right)
    | .test negated =>
      let type ← deeper.type
      return some (.typeTest (← since first) negated left type)
    | .cast =>
      let type ← deeper.type
      return some (.cast (← since first) left type)
    | .choice =>
      -- Both take a further `a if c else b`, but no `as`.
      let condition ← deeper.expr (own + 1)
      need "else"
      let last ← deeper.expr (own + 1)
      return some (choice (← since first) left condition last)
    | .link | .before _ | .await => return none

end Grammar
