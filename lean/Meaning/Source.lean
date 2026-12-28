/-
That a tree without its additions is the source: nothing lost, nothing twice, nothing else.

Both are turned into plain nodes, each with its number, what it says itself, and its parts, and
compared from the top. A difference stands at the topmost node whose own fields, number or number
of parts differ. Names are compared as they are spelled, each side by its own table.

- The tree's nodes leave out what it adds: types, conversions, the `self` that nobody wrote,
  and what a name means.
- The source's nodes leave out what `Unread` lists, with the clause that says why it means
  nothing. Every other field has a name in the patterns here. So a field that Syntax.lean gets
  is a pattern that does not fit, and one that is read and forgotten an unused variable: both
  stop the build.
- What the parser could not read is `broken`, and a form outside of the slice `outside`. No tree has
  either.
-/
import Grammar.Words
import Meaning.Tree

namespace Meaning
open Types (NameId)
open SyntaxKinds (BinaryOp UnaryOp AssignOp)

/-- §1.4.2 What a node says besides its number and its parts. -/
inductive Says where
  | file
  | className (name : String)
  | extends_
  | class_ (name : String) (pub : Bool) (annotations : Nat)
  | struct (name : String) (pub : Bool) (annotations : Nat)
  | annotation (name : String)
  | var (name : String) (pub static : Bool) (annotations : Nat) (typed init : Bool)
  | const (name : String) (pub : Bool) (annotations : Nat) (typed : Bool)
  | func (name : String) (pub static : Bool) (annotations params : Nat) (typed : Bool)
  | param (name : String) (typed : Bool)
  | field (name : String) (annotations : Nat) (typed init : Bool)
  | path (options : Nat)
  | paren (options : Nat)
  | part (name : String)
  | block
  | local (name : String) (typed init : Bool)
  | assign (op : Option BinaryOp)
  | expr
  | ret
  | pass
  | literal (value : Syntax.Literal)
  | name (name : String)
  | super
  | self
  | array
  | dict
  | pair
  | key (name : String)
  | chain
  | member (name : String)
  | call
  | index
  | named (name : String)
  | binary (ops : List BinaryOp)
  | unary (op : UnaryOp)
  /-- An item that the tree leaves out. -/
  | leftOut
  /-- A form outside of the slice. -/
  | outside (form : String)
  | broken
  deriving DecidableEq

/-- §1.4.2 `numbered`: the number is compared. -/
inductive Node where
  | mk (id : UInt32) (numbered : Bool) (says : Says) (parts : List Node)

/-- §1.4.2 -/
def Node.of (id : UInt32) (says : Says) (parts : List Node := []) : Node := .mk id true says parts

/-- §1.5a Links behind a first part. The node that strings them together has no counterpart in a tree. -/
def Node.chain (id : UInt32) : List Node → Node
  | [node] => node
  | nodes => .mk id false .chain nodes

/-- §1.3.1a -/
def isName (s : String) : Bool := s.toList.head?.any Grammar.beginsName && s.all Grammar.continuesName

/-- §1.4.1 §1.4.2 Whether a source can say this and be a program of the slice. A tree can say `broken` too, so it is not enough
that both sides say the same. -/
def Says.sound : Says → Bool
  | .broken | .outside _ | .leftOut => false
  | .className n | .class_ n .. | .struct n .. | .annotation n | .var n .. | .const n .. | .func n .. | .param n _
  | .field n .. | .part n | .local n .. | .name n | .member n | .named n => isName n
  | .file | .extends_ | .path _ | .paren _ | .block | .assign _ | .expr | .ret | .pass | .literal _ | .super | .self
  | .array | .dict | .pair | .key _ | .chain | .call | .index | .binary _ | .unary _ => true

/-- §1.4.1 Whether this is said of an item of a class, which a tree can leave out. -/
def Says.isItem : Says → Bool
  | .className _ | .extends_ | .class_ .. | .struct .. | .var .. | .const .. | .func .. | .outside _ => true
  | _ => false

/-- §1.4.1 §1.4.2 The clause that a difference is reported by. -/
def Says.rule : Says → String
  | .file | .className _ | .class_ .. | .struct .. | .annotation _ | .var .. | .const .. | .func .. | .param ..
  | .field .. | .extends_ | .leftOut => "1.4.1"
  | .path _ | .paren _ | .part _ => "1.4.1.4"
  | _ => "1.4.2"

mutual

/-- §1.4.2 Where the source `s` differs from the tree `t`: the rule and the number in the source. An item
that the tree leaves out gives `outside`, and so does a form that the slice does not have, whatever stands for it. -/
def Node.differ : Node → Node → List (String × UInt32)
  | .mk id numbered says parts, .mk id' numbered' says' parts' =>
    if (says' == .leftOut && says.isItem && id == id') || says matches .outside _ then [("outside", id)]
    else if !says.sound || says != says' || (numbered && numbered' && id != id') then [(says.rule, id)]
    else (Node.differAll parts parts').getD [(says.rule, id)]

/-- §1.4.2 `none` where there are more on one side. -/
def Node.differAll : List Node → List Node → Option (List (String × UInt32))
  | [], [] => some []
  | s :: ss, t :: ts => (Node.differAll ss ts).map (s.differ t ++ ·)
  | _ :: _, [] | [], _ :: _ => none

end

/-! ## The nodes of a source -/

/-- §1.4.2 The fields of a source that are not compared, and why. This is the whole list. -/
inductive Unread where
  /-- §1.4.2a Parentheses group, and the grouping is the shape of the nodes. -/
  | parentheses
  /-- §1.4.2 The numbers of the tokens of a node or a name say where it stands in the text. -/
  | tokens
  /-- §1.4.2 The number of a list or block, whose items are compared, and that of a chain. -/
  | group
  /-- §3.2.2a §1.4.1.3a `var x := e` is `var x = e`. -/
  | inferred
  /-- §1.4.1.2a A string alone among the members is a comment, and `pass` fills an empty body. -/
  | filler

/-- §1.4.2 -/
def Unread.drops {α β : Type} (_ : Unread) (_ : α) (x : β) : β := x

section
variable (text : NameId → String)

/-- §1.4.2 The number of a node whose tokens the parser has all read. -/
def number : Syntax.Loc → Option UInt32
  | ⟨id, first, stop, damaged⟩ => Unread.tokens.drops (first, stop) (if damaged then none else some id)

/-- §1.4.2 -/
def broken (loc : Syntax.Loc) : Node := .of loc.id .broken

/-- §1.4.2 -/
def outside (loc : Syntax.Loc) (form : String) : Node := .of loc.id (.outside form)

/-- §1.4.2 -/
def made (loc : Syntax.Loc) (says : Says) (parts : List Node := []) : Node :=
  match number loc with
  | some id => .of id says parts
  | none => broken loc

/-- §1.4.2 The nodes in a list or block with the place `loc`. -/
def held (loc : Syntax.Loc) (nodes : List Node) : List Node :=
  match number loc with
  | some id => Unread.group.drops id nodes
  | none => broken loc :: nodes

/-- §1.4.2a A name that the source lacks is spelled as none can be. -/
def spelled : Option Syntax.Ident → String
  | some ⟨name, token⟩ => Unread.tokens.drops token (text name)
  | none => ""

mutual

/-- §1.4.1.4 -/
def typeNode : Syntax.TypeExpr → Node
  | .path (.mk loc root members cut) options => match cut with
    | none => made loc (.path options.toNat) (partNode root :: partNodes members)
    | some cut => broken cut
  | .paren loc inner options => made loc (.paren options.toNat) [typeNode inner]
  | .func loc .. => outside loc "a function type"
  | .hole loc _ => broken loc

/-- §1.4.1.4 -/
def typeNodes : List Syntax.TypeExpr → List Node
  | [] => []
  | t :: ts => typeNode t :: typeNodes ts

/-- §1.4.1.4c -/
def partNode : Syntax.TypeSegment → Node
  | .mk loc name args => made loc (.part (text name)) (typeNodes args)

/-- §1.4.1.4c -/
def partNodes : List Syntax.TypeSegment → List Node
  | [] => []
  | s :: ss => partNode s :: partNodes ss

end

/-- §1.4.1.4 -/
def typeNode? : Option Syntax.TypeExpr → List Node
  | none => []
  | some t => [typeNode text t]

/-- §1.4.2 -/
def operatorOf : AssignOp → Option BinaryOp
  | .equal => none
  | .plusEqual => some .add
  | .minusEqual => some .subtract
  | .starEqual => some .multiply
  | .starStarEqual => some .power
  | .slashEqual => some .divide
  | .percentEqual => some .modulo
  | .ampersandEqual => some .bitAnd
  | .pipeEqual => some .bitOr
  | .caretEqual => some .bitXor
  | .shiftLeftEqual => some .shiftLeft
  | .shiftRightEqual => some .shiftRight

/-- §1.5a The number of the chain that an expression is, through its parentheses. Any other expression is one node,
which `Node.chain` gives without this number. -/
def chainId : Syntax.Expr → UInt32
  | .postfix loc .. => loc.id
  | .paren _ e => chainId e
  | _ => 0

/-- §2.6.3.3a `super` stands right before its call, as `super(...)` or `super.m(...)`: parentheses that end between the two
are an error. Everywhere else they only group. -/
def superAlone : List Node → Bool
  | [.mk _ _ .super _] | [.mk _ _ .super _, .mk _ _ (.member _) _] => true
  | _ => false

mutual

/-- §1.4.2 §1.5a An expression as a first part and the links behind it. Of any other form than a chain
there is one part. -/
def links : Syntax.Expr → List Node
  | .name loc name => [made loc (.name (text name))]
  | .super loc => [made loc .super]
  | .self loc => [made loc .self]
  | .literal loc value => [made loc (.literal value)]
  | .array loc elements => [made loc .array (nodes elements)]
  | .dict loc entries => [made loc .dict (entryNodes entries)]
  -- §1.3.2c: `2^63` is a number only right behind a minus.
  | .paren _ (.literal loc .twoTo63) => [broken loc]
  | .paren loc inner =>
    let within := links inner
    if superAlone within then [broken loc] else Unread.parentheses.drops () (held loc within)
  | .postfix loc base rest => held loc (links base ++ linkNodes rest)
  | .binary loc first rest => [made loc (.binary (rest.map (·.1))) (.chain (chainId first) (links first) :: operandNodes rest)]
  | .unary loc op operand => [made loc (.unary op) [.chain (chainId operand) (links operand)]]
  | .getNode loc .. => [outside loc "a node path"]
  | .lambda loc .. => [outside loc "a lambda"]
  | .await loc .. => [outside loc "`await`"]
  | .cast loc .. => [outside loc "`as`"]
  | .typeTest loc .. => [outside loc "`is`"]
  | .ternary loc .. => [outside loc "a conditional expression"]
  | .type loc .. => [outside loc "a function type"]
  | .hole loc _ => [broken loc]

/-- §1.4.2 -/
def nodes : List Syntax.Expr → List Node
  | [] => []
  | e :: es => .chain (chainId e) (links e) :: nodes es

/-- §1.5 -/
def operandNodes : List (BinaryOp × Syntax.Expr) → List Node
  | [] => []
  | (_, e) :: es => .chain (chainId e) (links e) :: operandNodes es

/-- §1.5a -/
def linkNodes : List Syntax.Link → List Node
  | [] => []
  | .member loc name :: ls => made loc (.member (spelled text name)) :: linkNodes ls
  | .call loc args :: ls => made loc .call (argNodes args) :: linkNodes ls
  | .subscript loc index :: ls => made loc .index [.chain (chainId index) (links index)] :: linkNodes ls
  | .typeArgs loc .. :: ls => outside loc "type arguments" :: linkNodes ls
  | .try_ loc :: ls => outside loc "`?`" :: linkNodes ls

/-- §1.4.2e -/
def argNodes : List Syntax.Arg → List Node
  | [] => []
  | .value e :: as => .chain (chainId e) (links e) :: argNodes as
  | .named loc name e :: as => made loc (.named (spelled text (some name))) [.chain (chainId e) (links e)] :: argNodes as

/-- §1.4.2b -/
def entryNodes : List Syntax.DictEntry → List Node
  | [] => []
  | .entry loc k v :: es =>
    made loc .pair [.chain (chainId k) (links k), .chain (chainId v) (links v)] :: entryNodes es
  | .named loc key v :: es => made loc (.key key) [.chain (chainId v) (links v)] :: entryNodes es
  | .missing loc :: es => broken loc :: entryNodes es

end

/-- §1.4.2 -/
def exprNode (e : Syntax.Expr) : Node := .chain (chainId e) (links text e)

/-- §1.4.2 -/
def exprNode? : Option Syntax.Expr → List Node
  | none => []
  | some e => [exprNode text e]

/-- §1.4.2 -/
def stmtNode : Syntax.Stmt → Node
  | .var loc name type inferred init =>
    Unread.inferred.drops inferred
      (made loc (.local (spelled text name) type.isSome init.isSome) (typeNode? text type ++ exprNode? text init))
  | .assign loc op target value => made loc (.assign (operatorOf op)) [exprNode text target, exprNode text value]
  | .expr loc value => made loc .expr [exprNode text value]
  | .return_ loc value => made loc .ret (exprNode? text value)
  | .pass loc => made loc .pass
  | .const loc .. => outside loc "a local constant"
  | .if_ loc .. => outside loc "`if`"
  | .while_ loc .. => outside loc "`while`"
  | .for_ loc .. => outside loc "`for`"
  | .match_ loc .. => outside loc "`match`"
  | .assert loc .. => outside loc "`assert`"
  | .break_ loc | .continue_ loc => outside loc "a jump"
  | .breakpoint loc => outside loc "`breakpoint`"
  | .annotation (.mk loc ..) => outside loc "an annotation"
  | .skipped loc | .hole loc _ => broken loc

/-- §1.2.3a -/
def blockNode : Syntax.Block → Node
  | .present loc stmts => made loc .block (stmts.map (stmtNode text))
  | .missing loc => broken loc

/-- §2.5 -/
def annotationNode : Syntax.Annotation → Node
  | .mk loc name parens args =>
    if parens || !args.isEmpty then outside loc "an annotation" else made loc (.annotation (spelled text name))

/-- §2.5 -/
def annotationNodes : Option Syntax.Annotations → List Node
  | none => []
  | some ⟨loc, items⟩ => held loc (items.map (annotationNode text))

/-- §1.4.1.3 -/
def paramNode : Syntax.Param → Node
  | .mk loc rest name type inferred elided default =>
    if rest || inferred || elided || default.isSome then outside loc "a parameter that can be left out"
    else made loc (.param (spelled text name) type.isSome) (typeNode? text type)

/-- §2.1.1.3 -/
def extendsNode : Syntax.Extends → Node
  | ⟨loc, .path path⟩ => made loc .extends_ [typeNode text (.path path 0)]
  | ⟨loc, .script ..⟩ | ⟨loc, .within ..⟩ => outside loc "a base by its path"
  | ⟨_, .missing loc⟩ => broken loc

/-- §2.1.2.1 -/
def fieldNodes : List Syntax.StructMember → List Node
  | [] => []
  | .field loc annotations name type inferred init :: ms =>
    let notes := annotationNodes text annotations
    Unread.inferred.drops inferred
      (made loc (.field (spelled text name) notes.length type.isSome init.isSome)
        (notes ++ typeNode? text type ++ exprNode? text init)) :: fieldNodes ms
  | .method loc .. :: ms => outside loc "a method of a struct" :: fieldNodes ms
  | .annotation (.mk loc ..) :: ms => outside loc "an annotation" :: fieldNodes ms
  | .comment loc :: ms | .pass loc :: ms => Unread.filler.drops () (held loc (fieldNodes ms))
  | .skipped loc :: ms => broken loc :: fieldNodes ms

mutual

/-- §1.4.1 -/
def itemNodes : List Syntax.Item → List Node
  | [] => []
  | item :: items => itemNode item ++ itemNodes items

/-- §1.4.1 §1.4.1.2f A function without a body has no node. -/
def itemNode : Syntax.Item → List Node
  | .className loc name typeParams =>
    if typeParams.isSome then [outside loc "type parameters"] else [made loc (.className (spelled text name))]
  | .extends_ clause => [extendsNode text clause]
  | .implements ⟨loc, _⟩ => [outside loc "`implements`"]
  | .annotation annotation => match annotation with
    | .mk loc .. => [outside loc "an annotation"]
  | .comment loc | .pass loc => Unread.filler.drops () (held loc [])
  | .class_ loc annotations pub name typeParams base interfaces body =>
    if typeParams.isSome || interfaces.isSome then [outside loc "type parameters or `implements`"] else
    let notes := annotationNodes text annotations
    [made loc (.class_ (spelled text name) pub notes.length)
      (notes ++ (base.map (extendsNode text)).toList ++ bodyNodes body)]
  | .var loc annotations pub static name type inferred init accessors =>
    let notes := annotationNodes text annotations ++ if accessors.isSome then [outside loc "accessors"] else []
    [Unread.inferred.drops inferred
      (made loc (.var (spelled text name) pub static notes.length type.isSome init.isSome)
        (notes ++ typeNode? text type ++ exprNode? text init))]
  | .const loc annotations pub name type inferred init =>
    let notes := annotationNodes text annotations
    [Unread.inferred.drops inferred
      (made loc (.const (spelled text name) pub notes.length type.isSome) (notes ++ typeNode? text type ++ [exprNode text init]))]
  | .func loc annotations pub static async name typeParams params ret body =>
    let notes := annotationNodes text annotations
      ++ if async || typeParams.isSome then [outside loc "`async` or type parameters"] else []
    match params, body with
    | .present list params, some body =>
      [made loc (.func (spelled text name) pub static notes.length params.length ret.isSome)
        (notes ++ held list (params.map (paramNode text)) ++ typeNode? text ret ++ [blockNode text body])]
    | .missing list, _ => [broken list]
    | .present .., none => [made loc (.func (spelled text name) pub static 0 0 false) [outside loc "an abstract method"]]
  | .struct loc annotations pub name typeParams body =>
    if typeParams.isSome then [outside loc "type parameters"] else
    let notes := annotationNodes text annotations
    match body with
    | .present list members =>
      [made loc (.struct (spelled text name) pub notes.length) (notes ++ held list (fieldNodes text members))]
    | .missing list => [broken list]
  | .signal loc .. => [outside loc "a signal"]
  | .enum loc .. => [outside loc "an enum"]
  | .interface loc .. => [outside loc "an interface"]
  | .skipped loc => [broken loc]

/-- §1.4.1 -/
def bodyNodes : Syntax.ClassBody → List Node
  | .block loc items => held loc (itemNodes items)
  | .hole loc _ => [broken loc]

end

/-- §1.4.1 -/
def rootNode : Syntax.Root → Node
  | .file loc items =>
    -- `class_name` comes first: §1.4.1.1a lets it stand before and behind `extends`.
    let (named, others) := (itemNodes text items).partition fun | .mk _ _ says _ => says matches .className _
    made loc .file (named ++ others)
  | .item _ | .accessor _ | .block _ | .expr _ | .type _ => .of 0 .broken

end

/-! ## The nodes of a tree -/

section
variable (text : NameId → String)

/-- §1.4.2 The number in the file of a node that counts from `root`. A place that is no node has the last number that there
is, which no file reaches: an operator says so where a node belongs, and is not taken for its
chain. -/
def placed (root : UInt32) : At → UInt32
  | .node i => root + i
  | .operator .. | .name _ => 0xFFFFFFFF

mutual

/-- §1.4.1.4 -/
def Written.node (root : UInt32) : Written → Node
  | .path loc first members options => .of (placed root loc) (.path options) (first.node root :: Part.nodes root members)
  | .paren loc of options => .of (placed root loc) (.paren options) [of.node root]

/-- §1.4.1.4 -/
def Written.nodes (root : UInt32) : List Written → List Node
  | [] => []
  | t :: ts => t.node root :: Written.nodes root ts

/-- §1.4.1.4c -/
def Part.node (root : UInt32) : Part → Node
  | .mk loc name args _ => .of (placed root loc) (.part (text name)) (Written.nodes root args)

/-- §1.4.1.4c -/
def Part.nodes (root : UInt32) : List Part → List Node
  | [] => []
  | p :: ps => p.node root :: Part.nodes root ps

end

/-- §2.3.3b What stands before a member, or nothing where it is a bare name. -/
def dotted (id : UInt32) (name : String) : List Node → List Node
  | [] => [.of id (.name name)]
  | before => before ++ [.of id (.member name)]

/-- §2.3.5a2 -/
def Path.links (root : UInt32) (path : Path) : List Node :=
  path.foldl (fun before n => dotted (placed root n.loc) (text n.id) before) []

/-- §1.5 One more operator of the chain `loc`: `left` is the chain so far, or its first operand. -/
def binaryNode (root : UInt32) (loc : At) (op : BinaryOp) (left right : Node) : Node :=
  match loc, left with
  | .operator id i, .mk id' true (.binary ops) parts =>
    if id' == root + id then
      if ops.length == i.toNat then .of id' (.binary (ops ++ [op])) (parts ++ [right]) else .of id' .broken
    else if i == 0 then .of (root + id) (.binary [op]) [left, right] else .of (root + id) .broken
  | .operator id 0, _ => .of (root + id) (.binary [op]) [left, right]
  | _, _ => .of (placed root loc) .broken

mutual

/-- §1.4.2 §1.5a -/
def Expr.links (root : UInt32) : Expr → List Node
  | .lit loc value _ => [.of (placed root loc) (.literal value)]
  | .here _ => []
  | .self loc _ => [.of (placed root loc) .self]
  | .read s _ => s.links root
  | .const loc by_ m _ => by_.links root loc m.name
  | .field loc e name _ => e.links root ++ [.of (placed root loc) (.member (text name))]
  | .array loc items _ => [.of (placed root loc) .array (Into.nodes root items)]
  | .dict loc entries _ => [.of (placed root loc) .dict (Entry.nodes root entries)]
  | .unary loc op e _ => [.of (placed root loc) (.unary op) [e.node root]]
  | .binary loc op l r _ => [binaryNode root loc op (l.node root) (r.node root)]
  | .logic loc isOr l r =>
    [binaryNode root loc (if isOr then .or else .and) (.chain 0 (l.links root)) (.chain 0 (r.links root))]
  | .call loc f args _ => f.links root ++ [.of (placed root loc) .call (Into.nodes root args)]
  -- Outside of the slice as yet, so no source of it has this node.
  | .await loc .. => [.of (placed root loc) .broken]
  | .method loc e link args _ =>
    dotted (placed root link.loc) (text link.id) (e.links root) ++ [.of (placed root loc) .call (Into.nodes root args)]
  | .change loc p link args _ =>
    p.links root ++ [.of (placed root link.loc) (.member (text link.id)), .of (placed root loc) .call (Into.nodes root args)]
  | .new loc path link _ args config _ =>
    Path.links text root path ++ [.of (placed root link.loc) (.member (text link.id)),
      .of (placed root loc) .call (Into.nodes root args ++ Named.nodes root config)]
  | .make loc path _ fields _ => Path.links text root path ++ [.of (placed root loc) .call (Named.nodes root fields)]
  | .print loc callee args | .text loc callee _ args =>
    [.of (placed root callee.loc) (.name (text callee.id)), .of (placed root loc) .call (Expr.nodes root args)]
  | .packed loc callee items _ =>
    [.of (placed root callee.loc) (.name (text callee.id)), .of (placed root loc) .call [.chain 0 (items.links root)]]

/-- §1.4.2 -/
def Expr.nodes (root : UInt32) : List Expr → List Node
  | [] => []
  | e :: es => .chain 0 (e.links root) :: Expr.nodes root es

/-- §1.4.2 -/
def Into.node (root : UInt32) : Into → Node
  | .mk e _ _ => .chain 0 (e.links root)

/-- §1.4.2 -/
def Into.nodes (root : UInt32) : List Into → List Node
  | [] => []
  | e :: es => e.node root :: Into.nodes root es

/-- §1.4.2 -/
def Slot.links (root : UInt32) : Slot → List Node
  | .local loc _ name => [.of (placed root loc) (.name (text name))]
  | .member loc e m => dotted (placed root loc) (text m.name) (e.links root)
  | .static loc by_ m => by_.links root loc m.name
  | .prop loc e name => dotted (placed root loc) (text name) (e.links root)
  | .item loc e i => e.links root ++ [.of (placed root loc) .index [i.node root]]
  | .entry loc e k => e.links root ++ [.of (placed root loc) .index [k.node root]]
  | .key loc e name _ _ => e.links root ++ [.of (placed root loc) (.member (text name))]

/-- §2.3.5a2 §2.3.5d -/
def Owner.links (root : UInt32) (loc : At) (name : NameId) : Owner → List Node
  | .bare => [.of (placed root loc) (.name (text name))]
  | .named path => Path.links text root path ++ [.of (placed root loc) (.member (text name))]
  | .through e => e.links root ++ [.of (placed root loc) (.member (text name))]

/-- §1.4.2 -/
def Callee.links (root : UInt32) : Callee → List Node
  | .static loc by_ m => by_.links root loc m.name
  | .method loc e m => dotted (placed root loc) (text m.name) (e.links root)
  | .super loc none _ => [.of (placed root loc) .super]
  | .super loc (some link) m => [.of (placed root loc) .super, .of (placed root link) (.member (text m.name))]

/-- §1.4.2b -/
def Entry.nodes (root : UInt32) : List Entry → List Node
  | [] => []
  | .pair loc k v :: es => .of (placed root loc) .pair [k.node root, v.node root] :: Entry.nodes root es
  | .named loc key _ _ v :: es => .of (placed root loc) (.key key) [v.node root] :: Entry.nodes root es

/-- §1.4.2e -/
def Named.nodes (root : UInt32) : List Named → List Node
  | [] => []
  | .mk loc name v :: es => .of (placed root loc) (.named (text name)) [v.node root] :: Named.nodes root es

/-- §1.4.2 -/
def Place.links (root : UInt32) : Place → List Node
  | .mk slot _ steps => slot.links root ++ Step.links root steps

/-- §1.4.2 -/
def Step.links (root : UInt32) : List Step → List Node
  | [] => []
  | .field loc name _ :: ss => .of (placed root loc) (.member (text name)) :: Step.links root ss
  | .index loc i _ :: ss => .of (placed root loc) .index [i.node root] :: Step.links root ss

end

/-- §1.4.2 §4.3.2.1 The source has the place first. -/
def Stmt.node (root : UInt32) : Stmt → Node
  | .var loc _ name type _ init =>
    .of (placed root loc) (.local (text name) type.isSome init.isSome)
      ((type.map (Written.node text root)).toList ++ (init.map (Into.node text root)).toList)
  | .assign loc p e => .of (placed root loc) (.assign none) [.chain 0 (p.links text root), e.node text root]
  | .update loc op p _ _ e _ _ => .of (placed root loc) (.assign (some op)) [.chain 0 (p.links text root), e.node text root]
  | .expr loc e => .of (placed root loc) .expr [.chain 0 (e.links text root)]
  | .ret loc e => .of (placed root loc) .ret (e.map (Into.node text root)).toList
  | .loop loc .. => .of (placed root loc) .broken   -- As for `await`.
  | .pass loc => .of (placed root loc) .pass

/-- §2.5 -/
def notes (names : List Name) : List Node := names.map fun n => .of (placed 0 n.loc) (.annotation (text n.id))

/-- §1.4.1 A variable, constant or field with what it says. -/
def Var.node (v : Var) (says : String → Bool → Nat → Bool → Bool → Says) : Node :=
  .of (placed 0 v.head.loc)
    (says (text v.head.name) v.head.pub v.head.annotations.length v.type.isSome v.init.isSome)
    (notes text v.head.annotations ++ (v.type.map (Written.node text 0)).toList
      ++ (v.init.map fun (root, e) => e.node text root).toList)

/-- §1.4.1 -/
def Func.node (f : Func) : Node :=
  .of (placed 0 f.head.loc)
    (.func (text f.head.name) f.head.pub f.static f.head.annotations.length f.params.length f.type.isSome)
    (notes text f.head.annotations
      ++ f.params.map (fun p => .of (placed 0 p.loc) (.param (text p.name) p.type.isSome) (p.type.map (Written.node text 0)).toList)
      ++ (f.type.map (Written.node text 0)).toList ++ [.of f.root .block (f.body.map (Stmt.node text f.root))])

/-- §2.1.2.1 -/
def Struct.node (s : Struct) : Node :=
  .of (placed 0 s.head.loc) (.struct (text s.head.name) s.head.pub s.head.annotations.length)
    (notes text s.head.annotations
      ++ s.fields.map (Var.node text · fun name _ notes typed init => .field name notes typed init))

/-- §1.4.1 -/
def Node.id : Node → UInt32
  | .mk id .. => id

/-- §2.1.1.1 §2.1.1.4 A class with all that stands in it, in the order of the file. `depth` is at least the number
of classes. -/
def Class.node (file : File) : Nat → Class → Node
  | 0, c => .of (placed 0 c.loc) .broken
  | depth + 1, c =>
    let extends_ := c.extends_.toList.map fun e => Node.of (placed 0 e.loc) .extends_ [e.type.node text 0]
    let members :=
      c.vars.map (Var.node text · fun name pub notes typed init => .var name pub false notes typed init)
      ++ c.statics.map (Var.node text · fun name pub notes typed init => .var name pub true notes typed init)
      ++ c.consts.map (Var.node text · fun name pub notes typed _ => .const name pub notes typed)
      ++ c.funcs.map (Func.node text)
      ++ (file.structs.filter (·.outer == c.id)).map (Struct.node text)
      ++ (file.classes.filter (·.outer == some c.id)).map (Class.node file depth)
      ++ (file.outside.filter (·.outer == c.id)).map fun o => .of (placed 0 o.loc) .leftOut
    let inOrder (nodes : List Node) := nodes.mergeSort fun a b => a.id ≤ b.id
    -- Nothing that is a name (`isName`) stands for a class without one.
    let name := (c.name.map text).getD ""
    match c.outer with
    -- The tree does not know the number of the `class_name` line.
    | none => .of (placed 0 c.loc) .file
        ((c.name.map fun _ => Node.mk 0 false (.className name) []).toList ++ inOrder (extends_ ++ members))
    | some _ => .of (placed 0 c.loc) (.class_ name c.pub c.annotations.length)
        (notes text c.annotations ++ inOrder (extends_ ++ members))

/-- §2.1.1.1 -/
def File.node (file : File) : Node :=
  match file.classes with
  | [] => .of 0 .broken
  | c :: _ => c.node text file file.classes.length

end

/-- §2.1.1.1 The parser's tree of a whole file, with its own spelling of names. -/
structure Source where
  root : Syntax.Root
  text : NameId → String

/-- §2.1.1.1 -/
def Source.node (s : Source) : Node := rootNode s.text s.root

end Meaning
