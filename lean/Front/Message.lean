import Front.Issue
import Front.Text

/-
What a user reads of an error, warning or hint. The parser has the texts of its
own errors.

The reader sees one line under a red mark. They know GDScript, and none of our
words. So a text

- says what is wrong at the mark, and what to write if one repair is likely;
- names the thing instead of "this" or "it", where the mark alone does not show it;
- has code in quotes: names, types and pieces of source. Annotations have their
  `@`, and `pub`, `static` and `async` stand without quotes where they say what
  something is;
- says "base class", "extends", "implements" and "overrides", never "above",
  "below" or "stands for"; "function" and not "method"; "string" and not "text";
- names a type as `Front.DeclView.shown` does: one of the file with the error as
  that file writes it, all others like an error of the running program (§4.1.3).

`Diag.pointsTo` has the other places, each with `Diag.alsoText`, so no text
describes where something else is.

The call that finds an error makes its text, so what the text asks of the view costs
only calls with a report. It may ask any fact, but no item other than those that its
check has had: one more could wait for this very call, and be reported as a cycle.

tests/front/texts.txt has every text once, with a line of code that gets it
(`python tests/front/texts.py`).
-/

namespace Out
open Front (DeclView)
open SyntaxKinds Types

/-- What a text is made from: the view, and the file with the error, whose own types are named as
the file writes them (§4.1.3). A scene has none. -/
structure About extends DeclView where
  near : Option UInt32

/-! ## Pieces of texts -/

/-- Code as it stands in a text. -/
def quoted (s : String) : String := s!"\"{s}\""

/-- `"a", "b" and "c"`. -/
def listed : List String → String
  | [] => ""
  | [a] => quoted a
  | [a, b] => s!"{quoted a} and {quoted b}"
  | a :: rest => s!"{quoted a}, {listed rest}"

def counted (n : Nat) (what : String) : String :=
  if n == 0 then s!"no {what}s" else if n == 1 then s!"1 {what}" else s!"{n} {what}s"

def operatorText : BinaryOp → String
  | .or => "or" | .and => "and" | .in_ => "in" | .notIn => "not in"
  | .equal => "==" | .notEqual => "!=" | .less => "<" | .lessEqual => "<=" | .greater => ">" | .greaterEqual => ">="
  | .bitOr => "|" | .bitXor => "^" | .bitAnd => "&" | .shiftLeft => "<<" | .shiftRight => ">>"
  | .add => "+" | .subtract => "-" | .multiply => "*" | .divide => "/" | .modulo => "%" | .power => "**"

def unaryText : UnaryOp → String
  | .negate => "-" | .plus => "+" | .bitNot => "~" | .not => "not"

/-- What a user calls the value that a declaration is, or none for a type. -/
def valueKind (e : Front.Decl) : Option String :=
  match e.kind with
  | .const => some "a constant"
  | .var | .field => some "a variable"
  | .func => some "a function"
  | .signal => some "a signal"
  | .case => some "an enum value"
  | .cls | .struct_ | .iface | .enum_ => none

def hostKind : Front.HostMember → Option String
  | .method _ => some "a function"
  | .prop .. => some "a property"
  | .signal _ => some "a signal"
  | .const .. => some "a constant"
  | .enum_ _ | .cls _ => none

section
variable (v : About)

def nameOf (n : NameId) : String := quoted (v.text n)
def typeOf (t : Ty) : String := quoted (v.shownTy v.near t)

/-- The name of a declaration, or the file of a class without one. -/
def declOf (d : DeclId) : String :=
  match (v.decl? d).bind (·.name) with
  | some n => nameOf v n
  | none => quoted (((v.fact (.path d.file)).splitOn "/").getLastD "")

/-- The class, interface, struct or enum in which something is declared, by its full name. -/
def homeOf (d : DeclId) : Option String := ((v.decl? d).bind (·.parent)).map fun p => v.shownDecl v.near p []

/-- The declarations that a report points to. -/
def pointed (also : List Stand) : List DeclId :=
  also.filterMap fun | .code p => some p.piece.owner | _ => none

/-- What the declarations that a report points to are declared in, each once. -/
def homesOf (also : List Stand) : List String := ((pointed also).filterMap (homeOf v)).eraseDups

/-- The value that has the name `n` for code in the declaration `d`, and where it is declared
if the project does that. A name that is no type can still be one of these, and then a text
says so. As in the search for the type (`Front.DeclView.meaning`), `under` is the class whose
`extends` is read: its base is what the call has to find. -/
def valueNamed (under : Option DeclId) (d : DeclId) (n : NameId) : Option (String × Option DeclId) :=
  let own (c : DeclId) :=
    ((v.fact (.named c n)).findSome? fun m => ((v.decl? m).bind valueKind).map (·, some m)) <|>
    if under == some c then none
    else match v.item (.base c) with
    | some ⟨.engine h, _⟩ => ((v.fact (.hostMember (.cls (.engine h)) n)).bind fun (_, m) => hostKind m).map (·, none)
    | _ => none
  let classes := (v.around d).filter fun c => (v.decl? c).any (·.kind == .cls)
  (classes.findSome? fun c => (v.chain under v.walkBound c).findSome? own) <|>
  (v.fact (.global n)).findSome? fun
    | .const .. => some ("a constant", none)
    | .utility _ => some ("a function", none)
    | _ => none

/-- The class of the engine that declares `n` and that `c` extends, over how many ever. -/
def engineHome (c : DeclId) (n : NameId) : Option String :=
  (v.chain none v.walkBound c).findSome? fun b =>
    match v.item (.base b) with
    | some ⟨.engine h, _⟩ =>
      (v.fact (.hostMember (.cls (.engine h)) n)).bind fun
        | (some (.engine o), _) => some (v.text o)
        | _ => none
    | _ => none

end

/-! ## The parts of one issue -/

def Ability.lacking (t : String) : Ability → String
  | .default => s!"{t} has no default value."
  | .ord => s!"Two values of type {t} cannot be compared with \"<\"."
  | .native => s!"The engine has no type for {t}, so it cannot use this."
  | .data => s!"{t} cannot be converted to \"Variant\"."
  | .nativeKey => s!"{t} cannot be the key of a dictionary that the engine uses too."
  | .finite => s!"No value of type {t} can ever be complete, because it always holds another one."
  | .exported => s!"The inspector cannot edit {t}, so it cannot be exported."

/-- What the arguments of an annotation are, and an example. None if it takes none. -/
def argumentsOf : String → Option (String × String)
  | "export_range" => some ("a smallest and a largest number", "@export_range(0, 10)")
  | "export_enum" => some ("the names of the values", "@export_enum(\"Small\", \"Large\")")
  | "export_flags" => some ("the names of the flags", "@export_flags(\"Fire\", \"Water\")")
  | "export_node_path" => some ("classes that extend \"Node\"", "@export_node_path(\"Button\")")
  | "export_file" => some ("kinds of files", "@export_file(\"*.png\")")
  | "export_file_path" => some ("kinds of files", "@export_file_path(\"*.png\")")
  | "export_global_file" => some ("kinds of files", "@export_global_file(\"*.png\")")
  | "export_exp_easing" => some ("words of its own", "@export_exp_easing(\"attenuation\")")
  | "export_multiline" => some ("words of its own", "@export_multiline(\"monospace\")")
  | "export_placeholder" => some ("a string", "@export_placeholder(\"Name\")")
  | "export_custom" => some ("a hint and its string", "@export_custom(PROPERTY_HINT_RANGE, \"0,10\")")
  | "export_tool_button" => some ("the label of the button", "@export_tool_button(\"Run\")")
  | "export_category" => some ("a name", "@export_category(\"Movement\")")
  | "export_group" => some ("a name", "@export_group(\"Movement\")")
  | "export_subgroup" => some ("a name", "@export_subgroup(\"Movement\")")
  | "rpc" => some ("at most one word of each kind", "@rpc(\"any_peer\", \"call_local\", \"reliable\")")
  | "warning_ignore" => some ("names of warnings", "@warning_ignore(\"onready_export\")")
  | "warning_ignore_start" => some ("names of warnings", "@warning_ignore_start(\"onready_export\")")
  | "warning_ignore_restore" => some ("names of warnings", "@warning_ignore_restore(\"onready_export\")")
  | _ => none

/-- For which variables an annotation is. -/
def fitting : String → String
  | "export_enum" => "\"int\" and \"String\""
  | "export_color_no_alpha" => "\"Color\""
  | "export_node_path" => "\"NodePath\""
  | "export_tool_button" => "a function that takes no arguments"
  | "export_multiline" => "\"String\" and \"Dictionary\""
  | "export_file" | "export_file_path" | "export_dir" | "export_global_file" | "export_global_dir"
  | "export_placeholder" => "\"String\""
  | _ => "numbers"

/-- `d` is the declaration that has the annotation `n`, and `also` leads to another one on it. -/
def Misuse.text (v : About) (d : DeclId) (also : List Stand) (n : NameId) : Misuse → String
  | .kind => s!"@{name} cannot stand here."
  | .clash =>
    let other := also.findSome? fun
      | .code ⟨.body ⟨o, .annotation i⟩, _⟩ => (v.decl? o).bind (·.annotations[i]?)
      | _ => none
    if other.any (· != n) then s!"@{name} and @{(other.map v.text).getD ""} exclude each other."
    else s!"@{name} is written twice."
  | .node => s!"@{name} needs a class that extends \"Node\"."
  | .tool => s!"@{name} needs @tool at the top of the file."
  | .value =>
    if name == "late" then "A variable with @late gets its value later, so it takes none here."
    else s!"A variable with @{name} needs an initial value."
  | .args =>
    match argumentsOf name with
    | some (what, sample) => s!"@{name} takes {what}, as in {quoted sample}."
    | none => s!"@{name} takes no arguments."
  | .type =>
    match (v.decl? d).bind (·.name), v.item (.type d .value) with
    | some x, some t => s!"@{name} is for {fitting name}, and {nameOf v x} has the type {typeOf v t.ty}."
    | _, _ => s!"@{name} is for {fitting name}."
  | .generic =>
    let own := ((v.decl? d).map (·.typeParams)).getD []
    s!"The engine cannot say what {listed (own.map v.text)} is when it calls this function. Remove @{name} or the type parameter."
where
  name := v.text n

/-- `d` is the function at the mark, or the property whose `get` or `set` names it there. -/
def Modifier.text (v : About) (d : DeclId) (missing : Bool) (m : Modifier) : String :=
  let what := match m with
    | .static => "static" | .async => "async" | .abstract => "@abstract" | .typeParams => ""
  match v.decl? d with
  | none => s!"This function cannot be {what}."
  | some e =>
    let name := declOf v d
    let shown := e.annotations.find? fun a => v.text a == "reflect" || v.text a == "rpc"
    if e.kind != .func then
      if m matches .async then
        "The function that reads or sets a property cannot be async. Move the part that waits into a function of its own."
      else if missing then s!"{name} is static, so the function that reads or sets it must be static too."
      else s!"{name} is not static, so the function that reads or sets it cannot be static."
    else if m matches .typeParams then s!"{name} cannot have type parameters."
    else if missing then s!"{name} must be {what}."
    else match shown with
      | some a => s!"A function with @{v.text a} cannot be {what}. Move the part that waits into a function of its own."
      | none => s!"{name} cannot be {what}."

/-- §2.2.2, §2.2.4: `_init` and `_static_init` have a fixed signature, and the function that `d`
names for a property has one that follows from its type. -/
def signatureText (v : About) (d : DeclId) (is wants : Ty) : String :=
  let plain := s!"Expected {typeOf v wants}, found {typeOf v is}."
  match v.decl? d with
  | none => plain
  | some e =>
    let name := declOf v d
    if e.kind == .func then
      match is with
      | .func _ [] [] none ret | ret =>
        if ret matches .func .. then s!"{name} takes no arguments."
        else s!"{name} returns nothing. Remove \"-> {v.shownTy v.near ret}\"."
    else
      match wants, is with
      | .func _ [] _ _ value, .func _ [] _ _ ret => s!"{name} has the type {typeOf v value}, but {by_ e.getter} returns {typeOf v ret}."
      | .func _ [] _ _ _, _ => s!"{by_ e.getter} needs arguments, so it cannot read {name}."
      | .func _ [value] _ _ _, .func _ [t] _ _ .void => s!"{name} has the type {typeOf v value}, but {by_ e.setter} takes {typeOf v t}."
      | .func _ [_] _ _ _, .func _ [_] _ _ ret => s!"{by_ e.setter} sets {name}, so it returns nothing. Remove \"-> {v.shownTy v.near ret}\"."
      | .func _ [_] _ _ _, _ => s!"{by_ e.setter} must take 1 argument, the new value of {name}."
      | _, _ => plain
where
  by_ (a : Option Front.Accessor) : String :=
    match a with | some (.named n) => nameOf v n | _ => "the function"

def Mismatch.text (name : String) : Mismatch → String
  | .kind => s!"{name} is not of the same kind as what it overrides or implements."
  | .async => s!"{name} must be async if the function that it overrides or implements is, and only then."
  | .count => s!"{name} cannot take every number of arguments that the function it overrides or implements takes."
  | .param i => s!"Parameter {i + 1} of {name} does not take everything that the function it overrides or implements takes."
  | .result => s!"{name} can return something that the function it overrides or implements does not promise."
  | .type => s!"{name} must have the type of what it overrides or implements."
  | .typeParams =>
    s!"{name} must have the type parameters of the function that it overrides or implements, and ask no more of them."
  | .pub => s!"{name} must be pub, because an interface asks for it."
  | .write => s!"{name} must be writable, because an interface asks for it."

/-- Of a connection or an animation in a file (§7.1.2). -/
def Mismatch.savedText (name : String) : Mismatch → String
  | .param i => s!"Parameter {i + 1} of {name} does not take what it is given here."
  | _ => s!"{name} takes another number of arguments than it is given here."

def Fixed.text : Fixed → String
  | .const => "A constant cannot be changed."
  | .captured => "A lambda has a copy of the variables around it, so it cannot change them."
  | .structSelf => "A function of a struct cannot change its fields. Return a changed copy instead."
  | .readonly => "This property cannot be written."
  | .temporary => "This is a copy that nothing keeps, so a change to it would be lost."
  | .string => "The characters of a string cannot be changed. Build a new one."

def Mount.text (v : About) : Mount → String
  | .abstract => "The class of this script is @abstract, so no object can have it."
  | .generic => "The class of this script needs type arguments, which cannot be given here."
  | .base => "The script extends another class than that of this object."
  | .init => "\"_init\" of this script needs arguments, which cannot be given here."
  | .owner => "The class of this script is marked @owner, but the root of a scene has no owner."
  | .clash names =>
    s!"The object already has {listed (names.map v.text)}, and so does the script. Rename the one in the script."

/-- A circle from `d` on and back to it: `: "A", "B", "A"`. Nothing if `d` is alone. -/
def pathOf (v : About) (d : DeclId) (through : List DeclId) : String :=
  let ds := through.eraseDups
  let i := (ds.idxOf? d).getD 0
  match ds.drop i ++ ds.take i with
  | [] | [_] => ""
  | a :: rest => ": " ++ ", ".intercalate ((a :: rest ++ [a]).map (declOf v))

def cycleText (v : About) (d : DeclId) (through : List Front.Item) : String :=
  let over := pathOf v d (through.map (·.owner))
  match through with
  | .alias .. :: _ => s!"{declOf v d} is defined by itself{over}."
  | .base _ :: _ | .cls _ :: _ | .iface _ :: _ => s!"{declOf v d} extends itself{over}."
  | .const _ :: _ => s!"The value of {declOf v d} depends on itself{over}."
  | .loaded _ :: _ => s!"These files preload each other, so none can be first{over}."
  | _ => s!"The type of {declOf v d} depends on itself{over}. Write one of the types."

/-- §2.1.1.2: who has the name of a `class_name` already. `d` is the class at the mark. -/
def takenText (v : About) (d : DeclId) (n : NameId) : String :=
  let who := (v.fact (.global n)).findSome? fun
    | .decl o =>
      if o == d then none
      else if v.fact (.path o.file) == "" then some s!"The language already has a type {nameOf v n}."
      else some s!"{quoted (((v.fact (.path o.file)).splitOn "/").getLastD "")} already has the class_name {nameOf v n}."
    | .autoload _ => some s!"An autoload already has the name {nameOf v n}."
    | .host _ => some s!"Godot already has a class {nameOf v n}."
    | _ => none
  let ofLanguage := s!"{nameOf v n} already means something in the language."
  s!"{if (Front.languageTypeOf n).isSome then ofLanguage else who.getD ofLanguage} Choose another class_name."

/-- §2.2.2: a name that the class `c` has from a base class, which `also` leads to. -/
def inheritedText (v : About) (d : DeclId) (also : List Stand) (n : NameId) : String :=
  let from_ := (homesOf v also).head? <|> ((v.decl? d).bind (·.parent)).bind fun c => engineHome v c n
  match from_ with
  | some c => s!"{quoted c}, which this class extends, already has {nameOf v n}. Choose another name."
  | none => s!"Every object already has {nameOf v n}. Choose another name."

/-- §3.2.2: what to write where a type is missing. `n` is the name at the mark in the declaration
`d`: that of `d`, or of one of its parameters. -/
def needsTypeText (v : About) (d : DeclId) (n : NameId) : String :=
  match v.decl? d with
  | some e =>
    match e.params.find? (·.name == some n) with
    | some p =>
      if p.rest then s!"Write the type of {nameOf v n}, as in \"...{v.text n}: Array[int]\"."
      else s!"Write the type of {nameOf v n}, as in \"{v.text n}: int\"."
    | none => s!"Write the type of {nameOf v n}, as in \"var {v.text n}: int\", or give it a value."
  | none => s!"Write the type of {nameOf v n}."

/-- §3.1.1, §3.5: a value of the type `is` where one of the type `wants` is asked for. In a scene
nobody can write a conversion. -/
def mismatchText (v : About) (inCode : Bool) (d : DeclId) (is wants : Ty) : String :=
  let plain := s!"Expected {typeOf v wants}, found {typeOf v is}."
  if !inCode then plain
  else
    let also := match is, wants with
      | .builtin .float, .builtin .int => some "Write \"int(...)\" to cut off the fraction."
      | .builtin .int, .enum_ .. => (v.writeAt { decl := d } wants).map fun w => s!"Write \"{v.source w}(...)\" to convert it."
      | .array (.builtin .int), .array (.builtin .float) | .array (.builtin .float), .array (.builtin .int) =>
        some "Copy the items with assign() to convert them."
      | _, _ => none
    match also with | some s => s!"{plain} {s}" | none => plain

/-! ## All of them -/

/-- `d` is the declaration at the mark, or that has the body at the mark. -/
def Issue.text (v : About) (d : DeclId) (also : List Stand) : Issue → String
  | .undeclared n => s!"{nameOf v n} is not declared here."
  | .undeclaredType n under =>
    match valueNamed v under d n with
    | some (what, _) => s!"{nameOf v n} is {what}, not a type."
    | none => s!"There is no type {nameOf v n} here."
  | .noMember n (some t) => s!"{typeOf v t} has no {nameOf v n}."
  | .noMember n none => s!"There is no {nameOf v n} in it."
  | .ambiguousMember n => s!"Several constraints have a different {nameOf v n}, so it is not clear which is meant."
  | .notPub n => s!"{nameOf v n} is not pub, so only the class that declares it can use it."
  | .noSelf => "There is no object here. Static functions, constants and the defaults of a struct's fields have no \"self\"."
  | .superValue => "\"super\" can only be called, as in \"super()\" or \"super.step()\"."
  | .initCall => "\"_init\" runs when an object is created. Only \"_init\" of a class that extends this one can call it, with \"super()\"."
  | .noBody n => s!"{nameOf v n} of the base class has no body, so it cannot be called."
  | .duplicate n => s!"{nameOf v n} is already declared here."
  | .inherited n => inheritedText v d also n
  | .taken n => takenText v d n
  | .reserved n => s!"{nameOf v n} creates an object, as in \"Unit.{v.text n}()\", so no function can have this name."
  | .noFile path => s!"There is no file {quoted path}."
  | .notType => "This is not a type."
  | .typeArgs 0 _ => "This takes no type arguments."
  | .typeArgs want got => s!"This takes {counted want "type argument"}, not {got}."
  | .voidPlace => "\"void\" can only be the result of a function, or stand in \"Task[void]\" and \"Settled[void]\"."
  | .notBase =>
    "This type cannot stand here. A class extends a class and implements interfaces, and an interface extends interfaces."
  | .notBound =>
    "A type parameter can ask for a class, an interface, \"Default\", \"Ord\", \"Native\", \"ToVariant\" or \"NativeKey\", but not for this."
  | .boundsExclude => "No type meets this constraint together with the others."
  | .notBelow is wants =>
    let does := if wants matches .iface .. then "implement" else "extend"
    s!"{typeOf v is} does not {does} {typeOf v wants}."
  | .lacks t what => what.lacking (typeOf v t)
  | .twoMeanings n =>
    s!"{nameOf v n} is another type in \"extends\" than elsewhere in this class, because the class inherits a type of that name. Rename one of them."
  | .cycle through => cycleText v d through
  | .needsType n => needsTypeText v d n
  | .leaks n =>
    s!"This is pub, but the type {nameOf v n} is not, so other scripts could not use it. Mark {nameOf v n} as pub too."
  | .annotation n why => why.text v d also n
  | .modifier what missing => what.text v d missing
  | .signature is wants => signatureText v d is wants
  | .mismatch is wants => mismatchText v true d is wants
  | .override n why => why.text (nameOf v n)
  | .unimplemented ns =>
    let names := listed (ns.map v.text)
    let repair := s!"Write {if ns.length == 1 then "it" else "them"} here, or mark the class @abstract."
    match homesOf v also with
    | [a] => s!"{quoted a} asks for {names}. {repair}"
    | _ => s!"This class lacks {names}. {repair}"
  | .parentsClash n =>
    let who := homesOf v also
    s!"{listed who} each ask for another {nameOf v n}. Declare one here that fits {if who.length == 2 then "both" else "all of them"}."
  | .enumOverflow => "The number before this one is the largest \"int\". Give this value a number."
  | .laterCase n => s!"{nameOf v n} comes later in this enum. A number can only use the values before it."
  | .noValue => "This gives no value."
  | .untyped => "Nothing here tells what type this has. Write the type where it is stored."
  | .noCommonType ts => s!"{listed (ts.map (v.shownTy v.near))} have no type in common. Write the type that is meant."
  | .noOperator op l r => s!"{quoted (operatorText op)} does not take {typeOf v l} and {typeOf v r}."
  | .noUnary op t => s!"{quoted (unaryText op)} does not take {typeOf v t}."
  | .notTestable is target => s!"{typeOf v is} can never be {typeOf v target}."
  | .badTarget t =>
    s!"\"is\" and \"as\" cannot test for {typeOf v t}. They take a class, an interface or another type without \"?\"."
  | .notCallable t => s!"{typeOf v t} cannot be called."
  | .argCount min none got => s!"This takes at least {counted min "argument"}, not {got}."
  | .argCount min (some max) got =>
    let takes := if min == max then counted min "argument" else s!"{min} to {counted max "argument"}"
    s!"This takes {takes}, not {got}."
  | .namedArg n => s!"{nameOf v n} cannot be given by name here."
  | .unnamedField ns => s!"Write which field this is for: {listed (ns.map v.text)}, as in \"field = value\"."
  | .missingFields ns => s!"A value is missing for {listed (ns.map v.text)}."
  | .overload ts true => s!"Several forms of this take {listed (ts.map (v.shownTy v.near))} equally well."
  | .overload ts false => s!"No form of this takes {listed (ts.map (v.shownTy v.near))}."
  | .needsTypeArgs ns => s!"Nothing here tells {listed (ns.map v.text)}. Write the type arguments, as in \"make[int]()\"."
  | .abstractNew n => s!"{nameOf v n} is @abstract, so no object of it can be created."
  | .bindLengths =>
    "After this bind, the rest can take several numbers of arguments. Write the function type that is meant, or use a lambda."
  | .awaitPlace => "\"await\" can only stand in an async function."
  | .notAwaitable t => s!"{typeOf v t} cannot be awaited."
  | .tryPlace => "\"?\" can only stand in the body of a function."
  | .notTryable t => s!"\"?\" needs a value that may be null, or a \"Result\". This is {typeOf v t}."
  | .tryResult is result => s!"\"?\" would return {typeOf v is} from here, but the function returns {typeOf v result}."
  | .dropped (.task _) => "Nothing uses this task. Await it, store it, or let it run on its own with \".detach()\"."
  | .dropped _ => "Nothing uses this result. Handle its error, or ignore it with \".ok()\"."
  | .unassigned n => s!"{nameOf v n} may have no value yet."
  | .emptySlot n => s!"{nameOf v n} has no value yet."
  | .notWritable why => why.text
  | .returnsValue => "The function returns \"void\", so \"return\" takes no value."
  | .returnsNothing t => s!"The function returns {typeOf v t}, so \"return\" needs a value."
  | .noReturn t => s!"The function returns {typeOf v t}, but its end can be reached without a \"return\"."
  | .outsideLoop => "\"break\" and \"continue\" can only stand in a loop."
  | .notIterable t => s!"\"for\" cannot go through {typeOf v t}."
  | .loopTypes ns => s!"The type of {listed (ns.map v.text)} changes with every round of this loop. Write its type."
  | .notConst => "This must be a constant."
  | .constFails => "This always fails."
  | .notExhaustive [] => "This \"match\" needs a branch for everything else, such as \"_\"."
  | .notExhaustive ns => s!"This \"match\" has no branch for {listed (ns.map v.text)}."
  | .badPattern t => s!"This pattern can never match {typeOf v t}."
  | .alternatives n => s!"Every alternative of this branch must bind {nameOf v n}, with the same type."
  | .noNode path => s!"A scene that uses this class has no node {quoted path}."
  | .notByName n => s!"The engine finds {nameOf v n} by its name only if it is marked @reflect."
  | .mount why => why.text v
  | .internal what =>
    s!"This is a defect of the compiler, not of your code: it could not compile {what}. Please report it with this file."
  | .onreadyExport => "@onready overwrites the value from the inspector. Use only one of @export and @onready."
  | .sharedResource => "Other objects use this resource too, so they change with it."
  | .textConversion =>
    "This converts the string each time it runs. A literal of the wanted kind does not, such as &\"jump\" or ^\"Arm/Hand\"."
  | .nodeNowhere path => s!"No scene that uses this class has a node {quoted path}."
  | .rootPath n => s!"This finds whatever node is called {nameOf v n} when it runs. The autoload is {nameOf v n}."
  | .orphanFields ns =>
    s!"{listed (ns.map v.text)} {if ns.length == 1 then "has" else "have"} no value yet. Set {if ns.length == 1 then "it" else "them"} before you use this scene."
  | .animationTarget => "An animation finds no node there in this scene."

/-- What a scene or a resource names is in a script, and is repaired there or in the inspector. -/
def Issue.savedText (v : About) (at_ : Stand) (also : List Stand) (i : Issue) : String :=
  match at_, i with
  | _, .override n why => why.savedText (nameOf v n)
  | _, .mismatch is wants => mismatchText v false ⟨0, 0⟩ is wants
  | _, .missingFields ns =>
    s!"{listed (ns.map v.text)} {if ns.length == 1 then "has no value here. Set it" else "have no value here. Set them"} in the inspector."
  | .saved _ (.given ..), .notByName n => shown "set a variable" "@export" n
  | .saved _ (.signal _), .notByName n => shown "connect a signal" "@reflect" n
  | .saved _ (.method _), .notByName n => shown "connect to a function" "@reflect" n
  | .saved _ (.use _), .notByName n => (shown "use a member" "@reflect" n).replace "A scene" "An animation"
  | .saved _ (.method _), .noNode _ => "The node that this connection leads to is not there."
  | _, .noNode path => s!"There is no node {quoted path} here."
  | _, i => i.text v ⟨0, 0⟩ also
where
  shown (does what : String) (n : NameId) : String :=
    let home := match homesOf v also with | c :: _ => s!" in {quoted c}" | [] => ""
    s!"A scene can only {does} marked {what}. Add {what} to {nameOf v n}{home}."

def Diag.about (view : DeclView) (d : Diag) : About :=
  { toDeclView := view, near := match d.at_ with | .code p => some p.piece.owner.file | _ => none }

def Diag.text (view : DeclView) (d : Diag) : String :=
  let v := d.about view
  match d.at_, d.issue with
  | .code ⟨.body ⟨_, .annotation _⟩, .name 0⟩, .undeclared n => s!"There is no annotation @{v.text n}."
  | .code ⟨.decl p, _⟩, .undeclared n =>
    let does := match v.decl? p with
      | some e => if e.getter == some (Front.Accessor.named n) then "read" else "set"
      | none => "set"
    s!"The class has no function {nameOf v n} to {does} this property with."
  | .code ⟨.decl p, _⟩, .mismatch _ (.builtin .bareArray) =>
    match (v.decl? p).bind fun e => (e.params.find? (·.rest)).bind (·.name) with
    | some n => s!"\"...{v.text n}\" is the array of all further arguments, so write \"...{v.text n}: Array[int]\"."
    | none => d.issue.text v p d.also
  | .code p, i => i.text v p.piece.owner d.also
  | at_, i => i.savedText v at_ d.also

/-- The other places that a report points to: those that its call has given, and the value of
a name that is no type. -/
def Diag.pointsTo (view : DeclView) (d : Diag) : List Stand :=
  let v := d.about view
  match d.at_, d.issue with
  | .code p, .undeclaredType n under =>
    d.also ++ ((valueNamed v under p.piece.owner n).bind (·.2)).toList.map fun m => .code (declPlace view m)
  | _, _ => d.also

/-- What stands at the places of `Diag.pointsTo`. -/
def Issue.alsoText : Issue → String
  | .ambiguousMember _ | .parentsClash _ | .twoMeanings _ => "One of them."
  | .duplicate _ => "The first one."
  | .override .. => "It has to fit this."
  | .taken _ => "The other one."
  | .boundsExclude => "The other constraint."
  | .notBelow .. | .lacks .. => "This has the name of the constraint, and hides it."
  | .cycle _ => "The next one."
  | .annotation .. => "The other annotation."
  | .unimplemented _ => "It is asked for here."
  | .loopTypes _ => "The type changes here."
  | .alternatives _ => "The other alternative."
  | .noNode _ => "This scene does not have it."
  | .sharedResource => "This uses it too."
  | .rootPath _ => "The autoload."
  | _ => "Declared here."

def Diag.alsoText (d : Diag) : String :=
  match d.at_, d.issue with
  | .saved .., .override .. => "Declared here."
  | .saved .., .noNode _ => "Declared here."
  | .saved .., .notBelow .. | .autoload _, .notBelow .. | .code ⟨.body ⟨_, .annotation _⟩, _⟩, .notBelow .. =>
    "This asks for it."
  | _, i => i.alsoText

end Out
