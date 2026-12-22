import Front.Naming
import Front.Written

/-
Types as text, which has this one place: C++ gets types by their structure and
asks for the text when a tool shows one.

`shown` is for reading. It names a declaration in full, as the running program does
(§4.1.3): by the `class_name`, or the path of the file that has none, and then by the
way to it. Only what is said of the file `near` has its inner types as the file writes
them.

`writeAt` is for writing a type into the source, as the repairs for a missing type
and the inlay types do. There a name means what the place makes of it, so it takes
the shortest one that means the type there, and gives nothing else: what it gives
resolves to that very type (`writeAt_ok`). A type that has no name at the place, or
that cannot be written at all (§2.6.1), gives none.
-/

namespace Front
open Types

def commas (ss : List String) : String := ", ".intercalate ss

def args (ss : List String) : String := if ss.isEmpty then "" else s!"[{commas ss}]"

/-- A function type binds looser than the `?` behind it (§1.4.1). -/
def optional (isFunc : Bool) (s : String) : String := if isFunc then s!"({s})?" else s!"{s}?"

namespace DeclView
variable (v : DeclView)

/-! ## For reading -/

/-- The name is that of a type outside every file too. -/
def isGlobalType (n : NameId) : Bool :=
  (languageTypeOf n).isSome || (v.fact (.global n)).any fun | .const .. | .utility _ => false | _ => true

/-- In the file `near`, `d` can stand without the class of the file, which is `d.file`'s first
declaration and has the type arguments `as` first (§4.1.3). -/
def isNear (near : Option UInt32) (d : DeclId) (as : List String) : Bool :=
  near == some d.file &&
  match (v.around d).reverse with
  | file :: inner :: _ =>
    let own := ((v.decl? file).map (·.typeParams.map v.text)).getD []
    as.take own.length == own && !((v.decl? inner).bind (·.name)).any v.isGlobalType
  | _ => false

/-- A declaration with its type arguments, those of the ones around it first. -/
def shownDecl (near : Option UInt32) (d : DeclId) (as : List String) : String :=
  let level (at_ : String × List String) (e : DeclId) : String × List String :=
    let (own, rest) := at_.2.splitAt (v.arity e)
    let name := match (v.decl? e).bind (·.name) with
      | some n => v.text n
      | none =>
        if e.path == 0 then v.fact (.path e.file)
        else
          -- An enum without a name, by the first of its cases.
          let first := (v.membersOf e .case).head?.elim "" fun c => v.text c.1 ++ ", "
          s!"enum \{ {first}... }"
    let name := name ++ args own
    (if at_.1 == "" then name else s!"{at_.1}.{name}", rest)
  let ds := (v.around d).reverse
  if v.isNear near d as then (ds.tail.foldl level ("", as.drop (ds.head?.elim 0 v.arity))).1
  else (ds.foldl level ("", as)).1

def builtinText : Builtin → String
  | .bareArray => "Array"
  | .bareDict => "Dictionary"
  | b => ((languageType.builtins.find? (·.2 == b)).map (·.1)).getD ""

mutual

/-- A type as a message has it, about the file `near` if it is of one. -/
def shown (near : Option UInt32) : View → String
  | .void => "void"
  | .variant => "Variant"
  | .builtin b => builtinText b
  | .cls (.engine n) _ => v.text n
  | .cls (.script d) ts => if (v.decl? d).isSome then v.shownDecl near d (shownAll near ts) else v.fact (.path d.file)
  | .iface d ts | .struct_ d ts | .enum_ (.script d) ts => v.shownDecl near d (shownAll near ts)
  | .enum_ (.engine none n) _ => v.text n
  | .enum_ (.engine (some o) n) _ => s!"{v.text o}.{v.text n}"
  | .packedScene t => s!"PackedScene[{shown near t}]"
  | .option t => optional (t matches .func ..) (shown near t)
  | .result t e => s!"Result[{shown near t}, {shown near e}]"
  | .task t => s!"Task[{shown near t}]"
  | .settled t => s!"Settled[{shown near t}]"
  | .array t => s!"Array[{shown near t}]"
  | .dict k t => s!"Dictionary[{shown near k}, {shown near t}]"
  | .func async req opt rest ret =>
    let ps := shownAll near req ++ (shownAll near opt).map (s!"{·} = ...") ++ shownRest near rest
    s!"{if async then "async " else ""}func({commas ps}) -> {shown near ret}"
  -- Neither can be written. They look like what declares or reads them.
  | .signal names ts =>
    let ts := shownAll near ts
    s!"signal({commas (match names with
      | some ns => (ns.zip ts).map fun (n, t) => s!"{v.text n}: {t}"
      | none => ts)})"
  | .record names ts => s!"({commas ((names.zip (shownAll near ts)).map fun (n, t) => s!"{v.text n}: {t}")})"
  | .param p => (((v.decl? p.owner).bind (·.typeParams[p.idx]?)).map v.text).getD ""

def shownAll (near : Option UInt32) : List View → List String
  | [] => []
  | t :: ts => shown near t :: shownAll near ts

def shownRest (near : Option UInt32) : Option View → List String
  | none => []
  | some t => [s!"...Array[{shown near t}]"]

end

def shownTy (near : Option UInt32) (t : Ty) : String := v.shown near t.unnamed

/-! ## For writing -/

/-- `w` stands for the type `t` at `sc`. -/
def means (sc : Scope) (w : Written) (t : Ty) : Bool :=
  match v.typeAt sc true w with
  | .ok u => u == t
  | .error _ => false

/-- The declarations around one with the arguments that each takes itself. -/
def withArgs (as : List Written) : List DeclId → List (Option NameId × List Written)
  | [] => []
  | e :: es => ((v.decl? e).bind (·.name), as.take (v.arity e)) :: withArgs (as.drop (v.arity e)) es

/-- `A[int].B` from its names. None if one of the declarations has none. -/
def way (of : Option Written) : List (Option NameId × List Written) → Option Written
  | [] => of
  | (none, _) :: _ => none
  | (some n, own) :: rest =>
    let w := match of with | none => Written.name 0 n | some w => .member 0 w n
    way (some (if own.isEmpty then w else .apply 0 w own)) rest

/-- The type `t`, which is `d` with the arguments `as`, by the names on the way
to `d`: the last alone if that means it, else with those before. -/
def writeDecl (sc : Scope) (t : Ty) (d : DeclId) (as : List Written) : Option Written :=
  let levels := v.withArgs as (v.around d).reverse
  (List.range levels.length).reverse.findSome? fun i =>
    (way none (levels.drop i)).filter (v.means sc · t)

mutual

/-- `t` as it could be written at `sc`. -/
def write (sc : Scope) : Ty → Option Written
  | .void => name "void"
  | .variant => name "Variant"
  | .builtin b => name (builtinText b)
  | .cls (.engine n) _ | .enum_ (.engine none n) _ => some (.name 0 n)
  | .enum_ (.engine (some o) n) _ => some (.member 0 (.name 0 o) n)
  | .cls (.script d) ts => do v.writeDecl sc (.cls (.script d) ts) d (← writeAll sc ts)
  | .iface d ts => do v.writeDecl sc (.iface d ts) d (← writeAll sc ts)
  | .struct_ d ts => do v.writeDecl sc (.struct_ d ts) d (← writeAll sc ts)
  | .enum_ (.script d) ts => do v.writeDecl sc (.enum_ (.script d) ts) d (← writeAll sc ts)
  | .packedScene t => do apply "PackedScene" [← write sc t]
  | .option t => do return .option 0 (← write sc t)
  | .result t e => do apply "Result" [← write sc t, ← write sc e]
  | .task t => do apply "Task" [← write sc t]
  | .settled t => do apply "Settled" [← write sc t]
  | .array t => do apply "Array" [← write sc t]
  | .dict k t => do apply "Dictionary" [← write sc k, ← write sc t]
  | .func async req opt rest ret => do
    return .func 0 async (← writeAll sc req) (← writeAll sc opt) (← writeRest sc rest) (← write sc ret)
  | .signal .. | .record .. => none
  | .param p => (((v.decl? p.owner).bind (·.typeParams[p.idx]?))).map (.name 0)
where
  name (s : String) : Option Written := some (.name 0 (v.name s))
  apply (s : String) (ws : List Written) : Option Written := some (.apply 0 (.name 0 (v.name s)) ws)

def writeAll (sc : Scope) : List Ty → Option (List Written)
  | [] => some []
  | t :: ts => do return (← write sc t) :: (← writeAll sc ts)

/-- The type after `...` is that of the array. -/
def writeRest (sc : Scope) : Option Ty → Option (Option Written)
  | none => some none
  | some t => do return some (.apply 0 (.name 0 (v.name "Array")) [← write sc t])

end

/-- `t` written so that it means `t` at `sc`. -/
def writeAt (sc : Scope) (t : Ty) : Option Written :=
  (v.write sc t).filter (v.means sc · t)

theorem writeAt_ok {sc : Scope} {t : Ty} {w : Written} (h : v.writeAt sc t = some w) :
    v.typeAt sc true w = .ok t := by
  have m := (Option.filter_eq_some_iff.mp h).2
  unfold means at m
  split at m
  · rename_i u e; rw [e, eq_of_beq m]
  · cases m

mutual

/-- The source text of a written type. -/
def source : Written → String
  | .name _ n => v.text n
  | .preload _ path => s!"preload({path.quote})"
  | .member _ w n => s!"{source w}.{v.text n}"
  | .apply _ w ws => s!"{source w}{args (sourceAll ws)}"
  | .option _ w => optional (w matches .func ..) (source w)
  | .func _ async req opt rest ret =>
    let ps := sourceAll req ++ (sourceAll opt).map (s!"{·} = ...") ++ (sourceOpt rest).toList.map (s!"...{·}")
    s!"{if async then "async " else ""}func({commas ps}) -> {(sourceOpt ret).getD "void"}"
  | .value _ | .hole _ => ""

def sourceAll : List Written → List String
  | [] => []
  | w :: ws => source w :: sourceAll ws

def sourceOpt : Option Written → Option String
  | none => none
  | some w => some (source w)

end

end DeclView
end Front
