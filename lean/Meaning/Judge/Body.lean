/-
The source as the rules that are functions fill it in: written types, expressions, statements and bodies.

Without a reading these forms alone have an answer: literals, variables of the function, operators, calls of the functions that the class
itself declares, arrays and dictionaries, `print`, `return`, first values and assignments of these variables. Every other form is
`unsettled`, also where only one meaning is left: which forms are worked out was decided by the owner. With a reading every form that
the tree has is filled in, where the reading says what the names stand for.
-/
import Meaning.Judge.Said

namespace Meaning
open Types (Ty NameId DeclId)
open SyntaxKinds (BinaryOp UnaryOp AssignOp)

/-- §1.3.1a What a piece of the source is filled in with. -/
structure Fill where
  /-- The spelling of a name of the source, and the number that the program has for one. -/
  text : NameId → String
  id : String → NameId
  /-- §2.3.3c The names of the types that the class of the file declares, and whether a base is not known, which could have more of them. -/
  types : List String := []
  open_ : Bool := false
  said : Option Said := none

/-- §1.3.1a -/
def Fill.name (f : Fill) (n : NameId) : NameId := f.id (f.text n)

/-- §2.3.4 What the reading says of a name. -/
def Fill.meant (f : Fill) (first stop : UInt32) : Option Meant := f.said.bind fun s =>
  let (first, stop) := bareWords s.parens first stop
  Said.at_ s.means first stop

namespace Judge

/-! ## Written types -/

/-- §2.6.1a §2.6.1b §2.6.1c §2.6.1g -/
def isLanguage : TypeName → Bool
  | .void | .variant | .builtin _ => true
  | _ => false

/-- §2.3.3c What a name of a type means: what the reading says or a lookup of the name `found`. Without a reading that is a type of the language
that nothing near hides. -/
def typeName (f : Fill) (c : Ctx) (id first stop : UInt32) (x : String) (found : Option TypeDecl) : J TypeName :=
  match f.meant first stop, f.said, found with
  | some (.type t), _, _ | _, some _, some ⟨t, _, _⟩ => .is t
  | _, some _, none => .unsettled s!"the type {x}" id
  | _, none, _ =>
    let hidden := f.open_ || f.types.contains x || !(reservedNames.contains x || engineHas "builtins" x) || c.P.text (f.id x) != x
    match hidden, found with
    | false, some ⟨means, none, true⟩ => if isLanguage means then .is means else .unsettled s!"the type {x}" id
    | _, _ => .unsettled s!"the type {x}" id

mutual

/-- §1.4.1.4 -/
def written (f : Fill) (c : Ctx) : Syntax.TypeExpr → J Written
  | .path (.mk loc root members cut) options => match cut with
    | none => (part f c loc.first (fun x => c.P.typeNamed (c.P.scopes c.cls) x) root).bind fun r =>
        (parts f c loc.first r.means members).map fun ms => .path (at_ c loc.id) r ms options.toNat
    | some cut => .unsettled "a type that breaks off" cut.id   -- No source of chapter 1 has one.
  | .paren loc inner options => (written f c inner).map fun w => .paren (at_ c loc.id) w options.toNat
  | .func loc .. => .unsettled "a function type" loc.id
  | .hole loc _ => .unsettled "a type that is missing" loc.id

/-- §1.4.1.4 -/
def writtens (f : Fill) (c : Ctx) : List Syntax.TypeExpr → J (List Written)
  | [] => .is []
  | t :: ts => ((written f c t).both (writtens f c ts)).map fun (w, ws) => w :: ws

/-- §1.4.1.4c `first`: the first word of the whole path. `look`: where the name is looked for. -/
def part (f : Fill) (c : Ctx) (first : UInt32) (look : NameId → Option TypeDecl) : Syntax.TypeSegment → J Part
  | .mk loc name args => ((typeName f c loc.id first loc.stop (f.text name) (look (f.name name))).both (writtens f c args)).map fun (means, ws) =>
      .mk (at_ c loc.id) (f.name name) ws means

/-- §1.4.1.4c §2.3.4 The names behind the type `before`. -/
def parts (f : Fill) (c : Ctx) (first : UInt32) (before : TypeName) : List Syntax.TypeSegment → J (List Part)
  | [] => .is []
  | s :: ss => match f.said with
    | none => .unsettled "a type in another one" (match s with | .mk loc .. => loc.id)
    | some _ => (part f c first (c.P.typeIn before) s).bind fun p => (parts f c first p.means ss).map (p :: ·)

end

/-- §1.4.1.4 -/
def typeId : Syntax.TypeExpr → UInt32
  | .path (.mk loc ..) _ | .paren loc .. | .func loc .. | .hole loc _ => loc.id

/-- §1.4.1.4 §2.6.1g1 §2.7.2.1a A written type and what it is. -/
def typed (f : Fill) (c : Ctx) (t : Syntax.TypeExpr) : J (Written × Ty) :=
  (written f c t).bind fun w => match w.ty with
    | some ty => .is (w, ty)
    | none => .refused §"1.4.1.4" (typeId t)

/-- §1.4.1.4 -/
def typed? (f : Fill) (c : Ctx) : Option Syntax.TypeExpr → J (Option (Written × Ty))
  | none => .is none
  | some t => (typed f c t).map some

/-! ## Expressions -/

/-- §1.4.2 A form without an answer. -/
def absent (form : String) (id : UInt32) : Term := .valued fun _ => .unsettled form id

/-- §2.3.4 A link with its parts. -/
inductive LinkTerm where
  | member (loc : Syntax.Loc) (name : Option NameId)
  | call (loc : Syntax.Loc) (args : List ArgTerm)
  | index (loc : Syntax.Loc) (at_ : UInt32) (i : Term)
  | other (loc : Syntax.Loc) (form : String)

/-- §1.4.2 The number of an expression, without its parentheses. -/
def exprId : Syntax.Expr → UInt32
  | .paren _ e => exprId e
  | .name l _ | .super l | .self l | .literal l _ | .getNode l _ | .array l _ | .dict l _ | .lambda l .. | .postfix l .. | .binary l ..
  | .unary l .. | .await l _ | .cast l .. | .typeTest l .. | .ternary l .. | .type l _ | .hole l _ => l.id

/-- §2.3.3a §2.3.3b §3.3.1a A call of a bare name without a reading: `print`, or a function that the class itself declares. -/
def bareCall (f : Fill) (c : Ctx) (id name : UInt32) (n : NameId) (args : List ArgTerm) : J Expr :=
  let x := f.text n
  if c.P.text (f.name n) != x then .unsettled s!"the name {x}" name else
  if x == "print" then (values args).bind (print c id name (f.name n)) else
  match c.bare (f.name n) with
  | .member _ (.func g) => (values args).bind (ownCall c id name g)
  | _ => .unsettled s!"the function {x}" name

/-- §2.3.3b A bare name: what the reading says, a variable of the function, or `print` before its call. -/
def nameTerm (f : Fill) (c : Ctx) (l : Syntax.Loc) (n : NameId) : Term :=
  let x := f.text n
  let own := (local? c x).map (localValue l.id (at_ c l.id))
  { Term.valued fun _ => match own with
      | some e => e
      | none => match (f.meant l.first l.stop).orElse fun _ => if f.said.isSome then lookedUp c (f.name n) false else none with
        | some m => (bareName c l.id (f.name n) m).bind (Before.value l.id)
        | none => .unsettled s!"the name {x}" l.id with
    head := fun _ => match own, (f.meant l.first l.stop).orElse fun _ => lookedUp c (f.name n) false with
      | some e, _ => e.map .value
      | none, some m => bareName c l.id (f.name n) m
      | none, none => .unsettled s!"the name {x}" l.id }

/-- §2.3.4 The links behind a first part, one after the other. `first`: the first word of the chain. -/
def along (f : Fill) (c : Ctx) (first : UInt32) : J Before → List LinkTerm → J Before
  | b, [] => b
  | b, l :: ls => along f c first (b.bind fun before => match l with
      | .member loc (some x) => memberLink c loc.id x before ((f.meant first loc.stop).orElse fun _ => lookedUpOn c x before)
      | .member loc none => .unsettled "a name that is missing" loc.id
      | .call loc args => callLink c loc.id before args
      | .index loc at_ i => indexLink c loc.id before at_ i
      | .other loc form => .unsettled form loc.id) ls

/-- §3.3.1a §2.3.4 A chain. Without a reading only the call of a bare name has an answer. -/
def chain (f : Fill) (c : Ctx) (l : Syntax.Loc) (base : Syntax.Expr) (first : Term) (links : List LinkTerm) : Term :=
  match f.said, base, links with
  | none, .name name n, [.call loc args] => .valued fun _ => bareCall f c loc.id name.id n args
  | none, _, _ => absent "a chain" l.id
  | some _, _, _ =>
    -- §2.3.3a: what is called right away can be a function of the language, whatever else has the name.
    let start := fun _ => match base, links with
      | .name k n, .call .. :: _ => match (f.meant k.first k.stop).orElse fun _ => lookedUp c (f.name n) true with
        | some (.function x) => bareName c k.id (f.name n) (.function x)
        | _ => first.head ()
      | _, _ => first.head ()
    let head := fun _ => along f c l.first (start ()) links
    { Term.valued fun _ => (head ()).bind (Before.value l.id) with head }

/-- §3.5.1 The operators of a chain from the left: `l` is what stands before them. -/
def operators (c : Ctx) (id : UInt32) : UInt32 → Term → List (BinaryOp × Term) → J Expr
  | _, l, [] => l.build none
  | i, l, [(op, r)] => operands c id i op l r
  | i, l, (op, r) :: rest => (operands c id i op l r).bind fun e => operators c id (i + 1) (.settled e) rest

/-- §3.5.1a §1.3.2c `2^63` is a number only right behind a minus. -/
def unaryTerm (c : Ctx) (id : UInt32) (op : UnaryOp) (operand : Syntax.Expr) (p : Term) : Term :=
  .valued fun _ => match op, operand with
    | .negate, .literal k .twoTo63 => .is (.unary (at_ c id) .negate (.mk (.lit (at_ c k.id) .twoTo63 (.builtin .int)) .same (.builtin .int)) (.builtin .int))
    | _, _ => (p.build none).bind (unary c id op)

mutual

/-- §3.2.1 -/
def term (f : Fill) (c : Ctx) : Syntax.Expr → Term
  | .literal l v =>
    { Term.valued fun _ => literal c l.id v none with
      none := v matches .none | .null
      src := fun _ => if v matches .none | .null then .is .none else (literal c l.id v none).map fun e => .val {} e.ty
      build := literal c l.id v }
  | .name l n => nameTerm f c l n
  | .paren _ e => term f c e
  | .array l es =>
    let items := terms f c es
    { new := true, src := fun _ => sources items, build := array c l.id items, head := fun _ => (array c l.id items none).map .value }
  | .dict l es =>
    let entries := entryTerms f c es
    { new := true, src := fun _ => entrySources entries, build := dict c l.id entries, head := fun _ => (dict c l.id entries none).map .value }
  | .unary l op e => unaryTerm c l.id op e (term f c e)
  | .binary l a rest =>
    let first := term f c a
    let rest := operandTerms f c rest
    .valued fun _ => operators c l.id 0 first rest
  | .postfix l b ls => chain f c l b (term f c b) (linkTerms f c ls)
  | .self l => match f.said with
    | some _ => .valued fun _ => if c.self then .is (.self (at_ c l.id) (self c)) else .refused §"2.3.3b" l.id
    | none => absent "`self`" l.id
  | .super l =>
    { absent "`super`" l.id with
      head := fun _ => match f.meant l.first l.stop with
        | some (.member m) => match (c.P.class? m.of).bind (·.member? m.name) with
          | some (.func g) => .is (.func (.super (at_ c l.id) none m) g)
          | _ => .refused §"2.6.3.3b" l.id
        | _ => .is (.super (at_ c l.id)) }
  | .getNode l _ => absent "a node path" l.id
  | .lambda l .. => absent "a lambda" l.id
  | .await l _ => absent "`await`" l.id
  | .cast l .. => absent "`as`" l.id
  | .typeTest l .. => absent "`is`" l.id
  | .ternary l .. => absent "a conditional expression" l.id
  | .type l _ => absent "a function type" l.id
  | .hole l _ => absent "an expression that is missing" l.id

/-- §3.2.1 -/
def terms (f : Fill) (c : Ctx) : List Syntax.Expr → List (UInt32 × Term)
  | [] => []
  | e :: es => (exprId e, term f c e) :: terms f c es

/-- §1.5 -/
def operandTerms (f : Fill) (c : Ctx) : List (BinaryOp × Syntax.Expr) → List (BinaryOp × Term)
  | [] => []
  | (op, e) :: es => (op, term f c e) :: operandTerms f c es

/-- §1.4.2b -/
def entryTerms (f : Fill) (c : Ctx) : List Syntax.DictEntry → List EntryTerm
  | [] => []
  | .entry l k v :: es => .pair l.id (exprId k) (exprId v) (term f c k) (term f c v) :: entryTerms f c es
  | .named l key v :: es => .named l.id (exprId v) key (term f c v) :: entryTerms f c es
  | .missing l :: es => .named l.id l.id "" (absent "an entry that is missing" l.id) :: entryTerms f c es

/-- §1.5a -/
def linkTerms (f : Fill) (c : Ctx) : List Syntax.Link → List LinkTerm
  | [] => []
  | .member l x :: ls => .member l (x.map (f.name ·.name)) :: linkTerms f c ls
  | .call l as :: ls => .call l (argTerms f c as) :: linkTerms f c ls
  | .subscript l i :: ls => .index l (exprId i) (term f c i) :: linkTerms f c ls
  | .typeArgs l _ :: ls => .other l "type arguments" :: linkTerms f c ls
  | .try_ l :: ls => .other l "`?`" :: linkTerms f c ls

/-- §1.4.2e -/
def argTerms (f : Fill) (c : Ctx) : List Syntax.Arg → List ArgTerm
  | [] => []
  | .value e :: as => .value (exprId e) (term f c e) :: argTerms f c as
  | .named l x e :: as => .named l.id (f.name x.name) (exprId e) (term f c e) :: argTerms f c as

end

/-- §3.2.1 An expression with the number at which its conversion is refused. -/
def numbered (f : Fill) (c : Ctx) (e : Syntax.Expr) : UInt32 × Term := (exprId e, term f c e)

/-! ## Statements -/

/-- §4.3.2.1 §3.5.5.1 What an assignment writes. Without a reading only a variable of the function has an answer. -/
def target (f : Fill) (c : Ctx) (e : Syntax.Expr) : J Place :=
  match f.said, e with
  | none, .name l n => match local? c (f.text n) with
    | some (i, x, t, _) => .is (.mk (.local (at_ c l.id) i x) t [])
    | none => .unsettled s!"the name {f.text n}" l.id
  | none, e => .unsettled "an assignment to something else than a variable" (exprId e)
  | some _, e =>
    -- What is only written need not have a value.
    let all := { c with locals := c.locals.map fun (n, t, _) => (n, t, true) }
    ((term f all e).build none).bind fun e' => match place? e' with
      | some p => .is p
      | none => .refused §"3.5.5.1" (exprId e)

/-- §4.3 §1.4.2 A statement, and what the next one sees. -/
def statement (f : Fill) (c : Ctx) : Syntax.Stmt → J (Stmt × Ctx)
  | .var l (some x) type _ init => (typed? f c type).bind fun t => declare c l.id (f.name x.name) t (init.map (numbered f c))
  | .var l none .. => .unsettled "a name that is missing" l.id
  | .expr l e => ((term f c e).build none).map fun e => (.expr (at_ c l.id) e, c)
  | .assign l op p e => (target f c p).bind fun place => match operatorOf op with
    | none => assign c l.id (exprId e) place (term f c e)
    | some op => update c l.id op place (term f c e)
  | .return_ l e => (give c l.id (e.map (numbered f c))).map (·, c)
  | .pass l => .is (.pass (at_ c l.id), c)
  | .const l .. => .unsettled "a local constant" l.id
  | .if_ l .. => .unsettled "`if`" l.id
  | .while_ l .. => .unsettled "`while`" l.id
  | .for_ l .. => .unsettled "`for`" l.id
  | .match_ l .. => .unsettled "`match`" l.id
  | .assert l .. => .unsettled "`assert`" l.id
  | .break_ l | .continue_ l => .unsettled "a jump" l.id
  | .breakpoint l => .unsettled "`breakpoint`" l.id
  | .annotation (.mk l ..) => .unsettled "an annotation" l.id
  | .skipped l | .hole l _ => .unsettled "a statement that is missing" l.id

/-- §3.7.1.1 The statements up to the first one without an answer: what the next one sees rests on it. -/
def body (f : Fill) (c : Ctx) : List Syntax.Stmt → J (List Stmt)
  | [] => .is []
  | s :: ss => (statement f c s).bind fun (s, c) => (body f c ss).map (s :: ·)

end Judge
end Meaning
