module

public import Front.Check.Decl.Annotation
public import Front.Check.Legal

public section

/-
The arguments of annotations (§2.5, §6.6.2 point 3). They belong to the body of the annotation
(`CoreK.Role.annotation`) and are checked after its expressions, as they need the values of
these: `value` gives one, or fails for a reason that has been reported.
-/

namespace Check
open Out Types
open Front (DeclView Decl ConstVal Item Part Written)
open Syntax (Expr)

section
variable {σ : Type}

/-! ## What each takes -/

inductive ArgKind where
  /-- A part of a list that the engine joins with commas, so it has none itself and is not empty. -/
  | entry
  | text
  | number
  | int
  /-- `name` or `name:value`, of a flag. -/
  | flag
  /-- The name of a class below `Node`. -/
  | node

/-- How many of `kinds` have to be there, and what every further one is. -/
structure Takes where
  kinds : List ArgKind := []
  least : Nat := 0
  rest  : Option ArgKind := none

/-- Engine 6b1d992 modules/gdscript/gdscript_parser.cpp:146-187. `@icon` is the parser's, `@rpc` has a
rule of its own, and `@parent` and `@owner` take a type. What is not here takes nothing. -/
def takes : List (String × Takes) :=
  let list : Takes := { rest := some .entry }
  [("export_enum", { kinds := [.entry], least := 1, rest := some .entry }),
   ("export_file", list), ("export_file_path", list), ("export_global_file", list), ("export_multiline", list),
   ("export_exp_easing", list), ("export_placeholder", { kinds := [.text], least := 1 }),
   ("export_range", { kinds := [.number, .number, .number], least := 2, rest := some .entry }),
   ("export_node_path", { rest := some .node }),
   ("export_flags", { kinds := [.flag], least := 1, rest := some .flag }),
   ("export_custom", { kinds := [.int, .text, .int], least := 2 }),
   ("export_tool_button", { kinds := [.text, .text], least := 1 }),
   ("export_category", { kinds := [.text], least := 1 }),
   ("export_group", { kinds := [.text, .text], least := 1 }),
   ("export_subgroup", { kinds := [.text, .text], least := 1 }),
   ("warning_ignore", { kinds := [.text], least := 1, rest := some .text }),
   ("warning_ignore_start", { kinds := [.text], least := 1, rest := some .text }),
   ("warning_ignore_restore", { kinds := [.text], least := 1, rest := some .text })]

/-- The value of a flag is a number of 32 bits that is not 0; from the 33rd on it has to be
written. -/
def isFlag (i : Nat) (s : String) : Bool :=
  match s.splitOn ":" with
  | [name] => name != "" && i < 32
  | name :: rest => name != "" && match (":".intercalate rest).toInt? with
    | some n => 1 ≤ n && n < 4294967296
    | none => false
  | [] => false

/-- The value fits. One that only loading the script gives is no value that the engine could have
been told before, and has the error of `constant`. `at_`: where the argument stands. -/
def ArgKind.fits (k : ArgKind) (at_ : Place) (i : Nat) : ConstVal → J σ Bool
  | .later => pure true
  | .string s => match k with
    | .text => pure true
    | .entry => pure (s != "" && !s.contains ',')
    | .flag => pure (isFlag i s && !s.contains ',')
    | .node => isNode s
    | .number | .int => pure false
  | .int _ | .enum_ _ _ => pure (k matches .number | .int)
  | .float _ => pure (k matches .number)
  | _ => pure false
where
  isNode (s : String) : J σ Bool := do
    let node : Ty := .cls (.engine Front.Word.Node) []
    for g in ← .fact (.global (← .fact (.name s))) do
      match g with
      | .decl d => if (← decl? d).any (·.kind == .cls) then
          return ← below (← scopeEnv d) (.cls (.script d) ((← paramsAt d).map .param)) node
      | .host c => return ← below [] (.cls c []) node
      -- It can be one below `Node`.
      | .unsupplied .script => .refuse (.internal Front.Unsupplied.script.text) at_
      | _ => pure ()
    return false

/-! ## Rules -/

/-- Godot 6b1d992, modules/gdscript/gdscript_parser.cpp:5259-5310. -/
def rpcModes : List (String × UInt32) := [("authority", 2), ("any_peer", 1)]
def rpcCalls : List (String × Bool) := [("call_remote", false), ("call_local", true)]
def rpcTransfers : List (String × UInt32) := [("reliable", 2), ("unreliable", 0), ("unreliable_ordered", 1)]

/-- §2.5: the number of arguments, their kinds, and what the engine wants of their texts. `at_` is the
name of the annotation. -/
def args_2_5 (at_ : Place) (n : NameId) (args : List Expr) (value : Expr → J σ ConstVal) : J σ Unit := do
  let s ← text n
  if ["parent", "owner", "icon"].contains s then return
  let wrong {α : Type} : J σ α := .refuse (.annotation n .args) at_
  if s == "rpc" then
    if args.length > 4 then wrong
    let mut met : List Nat := []
    for (x, i) in args.zipIdx do
      match ← value x with
      | .string t =>
        let some g := groups.findIdx? (·.contains t) | wrong
        if i ≥ 3 || met.contains g then wrong
        met := g :: met
      -- The engine keeps the channel in 32 bits (§6.2.2).
      | .int k | .enum_ _ k => if i != 3 || k.toInt32.toInt64 != k then wrong
      | .later => pure ()
      | _ => wrong
    return
  let t := (takes.lookup s).getD {}
  if args.length < t.least || t.rest.isNone && args.length > t.kinds.length then wrong
  for (x, i) in args.zipIdx do
    let some k := t.kinds[i]? <|> t.rest | wrong
    if !(← k.fits ⟨at_.piece, .node x.raw.loc.id⟩ i (← value x)) then wrong
where
  /-- Of each at most one, in any order, before the number of the channel. -/
  groups : List (List String) :=
    [rpcModes.map Prod.fst, rpcCalls.map Prod.fst, rpcTransfers.map Prod.fst]

/-- What `@parent` or `@owner`, by its part and its name, says on the class `c` at `args`, or on the
nearest one above that has it, with the place of the annotation. -/
def marked (p : Part) (s : String) (k : Nat) (c : DeclId) (args : List View) : J σ (Option (Ty × Place)) :=
  ascend (fun args c e => do
      let some (_, _, j) := (← notes e).find? (·.1 == s) | return .on args
      match ← .item (.type c p) with
      | none => .stop (.item (.type c p))
      | some t => return .done (some ((t.subst ((← paramsAt c).zip args)).ty, noteAt c j)))
    baseArgs (fun _ _ => pure none) k args (.script c) []

/-- §2.5, §6.6.2.3: what `@parent(T)` and `@owner(T)` name can be a node, and is below what the classes
above name there. -/
def nodeOf_2_5 (d : DeclId) (i : Nat) (p : Part) (s : String) (arg : Expr) : J σ Unit := do
  let w := Written.ofArg Front.Word.preload arg
  let at_ : Place := ⟨.body ⟨d, .annotation i⟩, .node w.at_⟩
  let node : Ty := .cls (.engine Front.Word.Node) []
  let Δ ← scopeEnv d
  match ← .item (.type d p) with
  | none => .stop (.item (.type d p))
  | some t =>
    .each (spelt { piece := at_.piece, scope := { decl := d }, why := .item (.type d p) } Δ w)
    let t := t.ty
    match t with
    | .cls .. => if !(← below Δ t node) then .refuse (.notTestable node t) at_
    | .iface .. => .demand (Front.mayMeet Δ node t) (.notTestable node t) at_
    | _ => .refuse (.notTestable node t) at_
    match ← above with
    | some (u, there) => if !(← below Δ t u) then .refuse (.notBelow t u) at_ [.code there]
    | none => return
where
  above : J σ (Option (Ty × Place)) := do
    match ← .item (.base d) with
    | none => .stop (.item (.base d))
    | some ⟨.engine _, _⟩ => return none
    | some ⟨.script b, as⟩ => marked p s (← walkBound) b (as.map plain)

/-- Only these annotations take a type instead of a constant (§1.4.1). -/
def nodeArgument (d : DeclId) (i : Nat) (n : NameId) (name : String) (args : List Expr) : Option (J σ Unit) := do
  let p ← match name with
    | "parent" => some Part.parent
    | "owner" => some Part.owner
    | _ => none
  return match args with
    | [x] => nodeOf_2_5 d i p name x
    | _ => misused d n i .args

end

end Check
