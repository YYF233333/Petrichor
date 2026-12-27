/-
Expressions: spec 01 §1.4.2 with §1.5, and the functions in them.
-/
module

public import Grammar.Blocks
public import Grammar.Ranks
public import Grammar.Types

public section

namespace Grammar
open Syntax SyntaxKinds

/-! ## Values with a name and a type -/

/-- [1.4.1] `[ ":" type ] [ ( "=" | ":=" ) value ]`: the type, whether it is left to the
value by `:=`, and the value, which can depend on whether a type is written. -/
def typeAndValue {α : Type} (deeper : Deeper) (value : (typed : Bool) → Read α) :
    Read (Option TypeExpr × Bool × Option α) := do
  -- [1.4.1.3a] Blanks can stand between `:` and `=`, and `:=` is instead of a type.
  if ← takes (.sign ":=") then return (none, true, some (← value false))
  if ← takes (.sign ":") then
    if ← takes (.sign "=") then return (none, true, some (← value false))
    let type ← deeper.type
    return (some type, false, ← optional (takes (.sign "=")) (value true))
  return (none, false, ← optional (takes (.sign "=")) (value false))

/-! ## The parameters of a function -/

/-- [1.4.1] `param`. [1.4.1.3b] A function with a body has a value for a parameter that can be left
out, and one without has `x: T = ...`. [1.4.1.3a] A `:` with nothing behind it says nothing. -/
def param (deeper : Deeper) (body : Bool) : Read (Given × Param) := do
  let first := (← get).index
  let rest ← takes (.sign "...")
  let name ← declared
  if (← isNext (.sign ":")) && [.sign ",", .sign ")"].contains (← ahead 0) then
    take
    return (⟨rest, false⟩, .mk (← since first) rest (some name) none false false none)
  let (type, inferred, value) ← typeAndValue deeper fun typed => do
    if rest then refuse "1.4.1.3c" "`...` has no default"
    if (← isNext (.sign "...")) == body || (!body && !typed) then
      refuse "1.4.1.3b" (if body then "a function with a body has a value here" else "without a body it is `x: T = ...`")
    if body then return some (← deeper.expr loosest) else take; return none
  return (⟨rest, value.isSome⟩, .mk (← since first) rest (some name) type inferred (value matches some none) value.join)

/-- [1.4.1] `signature`: the parameters and the type of the result. -/
def signature (deeper : Deeper) (body : Bool) : Read (Params × Option TypeExpr) := do
  let params ← parameters (param deeper body)
  return (params, ← optional (takes (.sign "->")) deeper.type)

/-- [1.4.1] `lambda_expr` -/
def lambda (deeper : Deeper) : Read Expr := placed do
  let async ← takes (.word "async")
  need "func"
  let name ← optional (return (← next).identifier?.isSome) identifier
  let (params, ret) ← signature deeper true
  need ":"
  return (.lambda · async name params ret (← lambdaBody deeper))

/-! ## Values that no operator is in -/

/-- [1.4.2c] A part of a node's path: `[ "%" ]` and a name or a text. -/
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

/-- [1.4.2b] An entry of a dictionary, which is written like those before it: `key: value`, or
`name = value`. -/
def dictEntry (deeper : Deeper) (before : List DictEntry) : Read DictEntry := placed do
  let key := match ← next with
    | .literal (.string text) => some text
    | token => token.identifier?
  match key, (← ahead 0) == .sign "=" && !before.any (· matches .entry ..) || before.any (· matches .named ..) with
  | some key, true =>
    take
    if !(← takes (.sign "=")) then refuse "1.4.2b" "the entries before this one are written with `=`"
    return (.named · key (← deeper.expr loosest))
  | none, true => refuse "1.4.2b" "the entries before this one are written with `=`"
  | _, false =>
    let key ← deeper.expr loosest
    if !(← takes (.sign ":")) then refuse "1.4.2b" "`:` is missing"
    return (.entry · key (← deeper.expr loosest))

/-- [1.4.2f2], [1.4.2f3] The type of a function in parentheses, which is no value: only
`.try_from(` can follow it. -/
def functionType (deeper : Deeper) : Read Expr := do
  let { here, behind, index := first, .. } ← get
  let inner := (here :: behind).find? (·.token != .sign "(")
  if !inner.any fun word => word.token == .word "func" || word.token == .word "async" then
    refuse "1.4.2f3" "this can be a value"
  let type ← deeper.type
  if !isFunction type then refuse "1.4.2f3" "this can be a value"
  match ← next, ← ahead 0, ← ahead 1 with
  | .sign ".", .word "try_from", .sign "(" => return .type (← since first) type
  | _, _, _ => refuse "1.4.2f3" "the type of a function is no value"

/-- [1.3.2c] `2^63`, which only a `-` can stand directly before, and nothing behind it that
would take it first. -/
def limit : Read Expr := do
  if (← read).minus != some (← get).index then refuse "1.3.2c" "more than 2^63 - 1"
  let value ← placed do take; return (.literal · .twoTo63)
  let minus := table.find? (·.role = .before .negate)
  if let some row ← operator (!·.opens) then
    if minus.any (row.rank < ·.rank) then refuse "1.3.2c" "it stands before the `-`"
  return value

/-- [1.4.2a] -/
def atom (deeper : Deeper) : Read Expr := do
  if ← atFunc then return ← lambda deeper
  match ← next with
  | .literal .twoTo63 => limit
  | .literal value => word (.literal · value)
  -- [1.3.2a], [1.3.2b]
  | .word "true" => word (.literal · (.bool true))
  | .word "false" => word (.literal · (.bool false))
  | .word "null" => word (.literal · .null)
  | .word "None" => word (.literal · .none)
  | .word "self" => word .self
  | .word "super" => word .super
  | .sign "(" => either (functionType deeper) (placed do
      return (.paren · (← brackets "(" ")" (deeper.expr loosest))))
  | .sign "[" => placed do return (.array · (← list "[" "]" (deeper.expr loosest)))
  | .sign "{" => placed do return (.dict · (← listed "{" "}" true (dictEntry deeper)).1)
  | .sign "$" | .sign "%" => nodePath
  | _ => placed do return (.name · (← identifier).name)
where
  word (make : Loc → Expr) : Read Expr := placed do take; return make

/-! ## What can stand behind a value -/

mutual

/-- [1.4.2d], [1.4.2f5] Whether a value is written like a type, so that in `[...]` it can be one. -/
def likeType : Expr → Bool
  | .name .. => true
  | .paren _ inner => likeType inner
  | .postfix _ base links => likeType base && likePath (base matches .name ..) links
  | _ => false

/-- The rest of a type behind its first name: `.x`, `[...]` behind a name, and at the end `?`. -/
def likePath (name : Bool) : List Link → Bool
  | [] => true
  | .member .. :: links => likePath true links
  | .subscript _ index :: links => name && likeType index && likePath false links
  | .typeArgs .. :: links => name && likePath false links
  | .try_ .. :: links => links.all (· matches .try_ ..)
  | .call .. :: _ => false

end

/-- [1.4.2d], [1.4.2f1] What a value ends in, as far as it decides what can stand behind it. -/
inductive Tail where
  /-- A name: `[...]` can be type arguments, and it can be called. -/
  | name
  /-- Type arguments, or what is written like them, behind a name: it can be called. -/
  | typeArgs
  | other
  /-- [1.4.2a] `super`, `super.m`, and either with type arguments: a call has to follow. -/
  | super | superName | superArgs
  deriving DecidableEq

/-- A call has to follow. -/
def Tail.calls (tail : Tail) : Bool := tail matches .super | .superName | .superArgs

def Tail.behind (before : Tail) : Link → Tail
  | .member .. => if before = .super then .superName else .name
  | .typeArgs .. => if before.calls then .superArgs else .typeArgs
  | .subscript _ index =>
    if before.calls then .superArgs else if before = .name && likeType index then .typeArgs else .other
  | .call .. | .try_ .. => .other

/-- [1.4.2d] In parentheses a value is what it is without them. -/
def tail : Expr → Tail
  | .name .. => .name
  | .super .. => .super
  | .paren _ inner => tail inner
  | .postfix _ base links => links.foldl Tail.behind (tail base)
  | _ => .other

/-- [1.4.2e] An argument, which has a name if one before it has. -/
def argument (deeper : Deeper) (before : List Arg) : Read Arg := do
  let named := before.any (· matches .named ..)
  if named || ((← next).identifier?.isSome && (← ahead 0) == .sign "=") then placed do
    let name ← identifier
    if !(← takes (.sign "=")) then refuse "1.4.2e" "an argument by place stands behind one by name"
    return (.named · name (← deeper.expr loosest))
  else return .value (← deeper.expr loosest)

/-- [1.5a], [1.5b] One more link behind what ends in `before`, which it puts a level lower; a
`?` only if `question`. -/
def link (deeper : Deeper) (question : Bool) (before : Tail) : Read (Option Link) := do
  let found (rest : Read (Loc → Link)) : Read (Option Link) :=
    return some (← placed do lower deeper; rest)
  match ← next, before with
  | .sign "[", .superArgs => refuse "1.4.2a" "`super` calls a method"
  | .sign "[", _ => found do
    let value : Read (Loc → Link) := do
      let index ← brackets "[" "]" (deeper.expr loosest)
      if before.calls && !likeType index then refuse "1.4.2a" "`super` calls a method"
      return (.subscript · index)
    -- [1.4.2f1], [1.4.2f3], [1.4.2f5]
    if before = .other ∨ before = .typeArgs then value
    else either (return (.typeArgs · (← onlyTypeArgs deeper))) value
  | .sign "(", .other => refuse "1.4.2d" "only what has a name can be called"
  | .sign "(", _ => found do return (.call · (← listed "(" ")" true (argument deeper)).1)
  | _, .superName | _, .superArgs => refuse "1.4.2a" "`super` calls a method"
  | .sign ".", _ => found do take; return (.member · (← ident Token.memberName?))
  | _, .super => refuse "1.4.2a" "`super` calls a method"
  | .sign "?", _ => if question then found do take; return .try_ else return none
  | _, _ => return none

/-- [1.5a], [1.5b] `base`, which began with the word `first`, with the links behind it. -/
def linked (deeper : Deeper) (question : Bool) (first : UInt32) (base : Expr) : Read Expr := do
  let (links, _) ← repeated ([], tail base) fun (links, before) => do
    match ← link deeper question before with
    | some link => return some (link :: links, before.behind link)
    | none => return none
  if links.isEmpty then return base else return .postfix (← since first) base links.reverse

/-! ## Operators -/

/-- [1.5] An operand: what the operators of a rank below `rank` make of the words here, up to the
first one that stands between two operands. Those before an operand can begin any one, and
take what stands behind them by a rank of their own. -/
def operand (deeper : Deeper) (rank : Nat) : Read Expr := do
  let first := (← get).index
  match ← operator Role.opens with
  | some ⟨own, _, .before op⟩ =>
    take
    let index := (← get).index
    let minus := if op = .negate then some index else none
    let value ← withReader ({ · with minus }) (deeper.expr (own + 1))
    return .unary (← since first) op value
  | some ⟨own, _, .await⟩ =>
    take
    -- The `?` has the same rank, and does not belong to the operand.
    let value ← deeper.expr own
    linked deeper (own < rank) first (.await (← since first) value)
  | _ => linked deeper (2 < rank) first (← atom deeper)

/-- Where `left` ends in operators of the rank of `op`: its first operand and the rest, with
which `op` goes on. -/
def sameRank (left : Expr) (op : BinaryOp) : Option (Expr × List (BinaryOp × Expr)) :=
  match left with
  | .binary _ first rest => if rest.all (·.1.level = op.level) then some (first, rest) else none
  | _ => none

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
    let before := match role with
      | .between op => sameRank left op
      | _ => none
    -- [1.5d]
    if before.isSome && role = .between .power then refuse "1.5d" "`**` behind `**` needs parentheses"
    -- [1.1.5b], [1.1.5c]
    if before.isNone then lower deeper
    words.forM fun _ => take
    match role with
    | .between op =>
      let right ← deeper.expr own
      let (start, rest) := before.getD (left, [])
      return some (.binary (← since first) start (rest ++ [(op, right)]))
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
