import Front.Issue
import Front.Text

/-
What a user reads of an error, warning or hint. The parser has the texts of its
own errors.

A text says what is wrong at the place where it stands and, where there is one
answer, what to do. `Diag.also` has the other places, each with
`Issue.alsoText`, so no text describes where something else is.
-/

namespace Out
open Front (DeclView commas)
open SyntaxKinds Types

/-- `"a", "b" and "c"`. -/
def listed : List String → String
  | [] => ""
  | [a] => s!"\"{a}\""
  | [a, b] => s!"\"{a}\" and \"{b}\""
  | a :: rest => s!"\"{a}\", {listed rest}"

def counted (n : Nat) (what : String) : String :=
  if n == 0 then s!"no {what}s" else if n == 1 then s!"1 {what}" else s!"{n} {what}s"

def operatorText : BinaryOp → String
  | .or => "or" | .and => "and" | .in_ => "in" | .notIn => "not in"
  | .equal => "==" | .notEqual => "!=" | .less => "<" | .lessEqual => "<=" | .greater => ">" | .greaterEqual => ">="
  | .bitOr => "|" | .bitXor => "^" | .bitAnd => "&" | .shiftLeft => "<<" | .shiftRight => ">>"
  | .add => "+" | .subtract => "-" | .multiply => "*" | .divide => "/" | .modulo => "%" | .power => "**"

def unaryText : UnaryOp → String
  | .negate => "-" | .plus => "+" | .bitNot => "~" | .not => "not"

def Ability.lacking (t : String) : Ability → String
  | .default => s!"{t} has no default value."
  | .ord => s!"Values of type {t} have no order."
  | .native => s!"{t} cannot be passed to the engine as it is."
  | .data => s!"{t} cannot be converted to a Variant."
  | .nativeKey => s!"{t} cannot be the key of a dictionary that the engine uses too."
  | .finite => s!"No value of type {t} can ever be complete, because it always holds another one."
  | .exported => s!"{t} cannot be exported."

def Misuse.text (name : String) : Misuse → String
  | .kind => s!"@{name} cannot stand here."
  | .clash => s!"@{name} is here twice, or excludes another annotation of this declaration."
  | .node => s!"@{name} needs a class that extends Node."
  | .tool => s!"@{name} needs @tool at the top of the file."
  | .value =>
    if name == "late" then "A variable with @late gets its value later, so it takes none here."
    else s!"A variable with @{name} needs an initial value."
  | .args => s!"@{name} does not take these arguments."
  | .type => s!"@{name} does not fit the type of this declaration."
  | .generic => s!"@{name} cannot open this function to calls by name, because the values do not tell its type arguments."

def Modifier.text (missing : Bool) (m : Modifier) : String :=
  let what := match m with
    | .static => "be static"
    | .async => "be async"
    | .abstract => "be @abstract"
    | .typeParams => "have type parameters"
  s!"This function {if missing then "must" else "cannot"} {what}."

def Mismatch.text (name : String) : Mismatch → String
  | .kind => s!"\"{name}\" is not of the same kind as the member that it stands for."
  | .async => s!"\"{name}\" must be async if the method that it stands for is, and only then."
  | .count => s!"\"{name}\" cannot take every number of arguments that the method it stands for takes."
  | .param i => s!"Parameter {i + 1} of \"{name}\" does not take everything that the method it stands for takes."
  | .result => s!"\"{name}\" can return something that the method it stands for does not promise."
  | .type => s!"\"{name}\" must have the type of the member that it stands for."
  | .typeParams => s!"\"{name}\" must have the type parameters of the method that it stands for, and ask no more of them."
  | .pub => s!"\"{name}\" must be pub, because an interface asks for it."
  | .write => s!"\"{name}\" must be writable, because an interface asks for it."

/-- Of a connection or an animation in a file (§7.1.2). -/
def Mismatch.savedText (name : String) : Mismatch → String
  | .param i => s!"Parameter {i + 1} of \"{name}\" does not take what it is given here."
  | _ => s!"\"{name}\" takes another number of arguments than it is given here."

def Fixed.text : Fixed → String
  | .const => "A constant cannot be changed."
  | .captured => "A lambda has a copy of the variables around it, so it cannot change them."
  | .structSelf => "A method of a struct cannot change its fields. Return a changed copy instead."
  | .readonly => "This property cannot be written."
  | .temporary => "This is a copy that nothing keeps, so a change to it would be lost."
  | .string => "The characters of a text cannot be changed. Build a new one."

def Mount.text (v : DeclView) : Mount → String
  | .abstract => "The class of this script is @abstract, so no object can have it."
  | .generic => "The class of this script needs type arguments, which cannot be given here."
  | .base => "The script extends another class than that of this object."
  | .init => "The _init of this script needs arguments, which cannot be given here."
  | .owner => "The class of this script is marked @owner, but the root of a scene has no owner."
  | .clash names =>
    s!"This object already has {listed (names.map v.text)}, and the script opens a member of that name to the engine."

def cycleText : List Front.Item → String
  | .alias .. :: _ => "This alias leads back to itself."
  | .base _ :: _ | .cls _ :: _ => "This class extends itself, through the classes above it."
  | .iface _ :: _ => "This interface extends itself, through the interfaces above it."
  | .const _ :: _ => "This constant needs its own value."
  | .loaded _ :: _ => "This file cannot be loaded: the files that it needs wait for it."
  | _ => "This type follows from itself. Write one of the types."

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

/-- The value that has the name `n` for code in the declaration `d`, and where it is declared
if the project does that. A name that is no type can still be one of these, and then a text
says so. As in the search for the type (`Front.DeclView.meaning`), `under` is the class whose
`extends` is read: its base is what the call has to find. -/
def valueNamed (v : DeclView) (under : Option DeclId) (d : DeclId) (n : NameId) : Option (String × Option DeclId) :=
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

def Issue.text (v : DeclView) : Issue → String
  | .undeclared n => s!"\"{v.text n}\" is not declared here."
  | .undeclaredType n _ => s!"There is no type \"{v.text n}\" here."
  | .noMember n (some t) => s!"{v.shownTy t} has no \"{v.text n}\"."
  | .noMember n none => s!"There is no \"{v.text n}\" in it."
  | .ambiguousMember n => s!"Several constraints have a different \"{v.text n}\", so it is not clear which is meant."
  | .notPub n => s!"\"{v.text n}\" is not pub, so only the class that declares it can use it."
  | .noSelf => "There is no object here. Static functions, constants and the defaults of a struct's fields have no self."
  | .superValue => "super can only be called, as in super() or super.step()."
  | .initCall => "_init runs when an object is created. Only the _init of a class below can call it, with super()."
  | .noBody n => s!"The \"{v.text n}\" of the class above has no body to call."
  | .duplicate n => s!"There is another \"{v.text n}\" here already."
  | .inherited n => s!"The class already has a \"{v.text n}\" from above, which this does not override."
  | .taken n => s!"\"{v.text n}\" already means something else in the whole project. Choose another class_name."
  | .reserved n => s!"\"{v.text n}\" creates an object, as in Unit.{v.text n}(), so no method can have this name."
  | .noFile path => s!"There is no file \"{path}\"."
  | .notType => "This is not a type."
  | .typeArgs 0 _ => "This takes no type arguments."
  | .typeArgs want got => s!"This takes {counted want "type argument"}, not {got}."
  | .voidPlace => "void can only be the result of a function, or stand in Task[void] and Settled[void]."
  | .notBase =>
    "This type cannot stand here. A class extends a class and implements interfaces, and an interface extends interfaces."
  | .notBound =>
    "This type is no constraint. One is a class, an interface, or Default, Ord, Native, ToVariant or NativeKey."
  | .boundsExclude => "No type meets this constraint together with the others."
  | .notBelow is wants => s!"{v.shownTy is} is not {v.shownTy wants} or anything below it."
  | .lacks t what => what.lacking (v.shownTy t)
  | .twoMeanings n =>
    s!"\"{v.text n}\" means another type in the extends of this class than elsewhere, because the class inherits a type of the same name."
  | .cycle through => cycleText through
  | .needsType n => s!"\"{v.text n}\" needs a type, because nothing here tells it."
  | .leaks n => s!"\"{v.text n}\" is not pub, but this declaration is."
  | .annotation n why => why.text (v.text n)
  | .modifier what missing => what.text missing
  | .signature is wants | .mismatch is wants => s!"Expected {v.shownTy wants}, found {v.shownTy is}."
  | .override n why => why.text (v.text n)
  | .unimplemented ns =>
    s!"The class does not implement {listed (ns.map v.text)}. Implement what is missing, or mark the class @abstract."
  | .parentsClash n =>
    s!"The interfaces above ask for a different \"{v.text n}\" each. Declare one here that serves them all."
  | .enumOverflow => "The number before this one is the largest int. Give this case a number."
  | .laterCase n => s!"\"{v.text n}\" does not stand before this case. A number can only use the cases before it."
  | .noValue => "This gives no value."
  | .untyped => "Nothing here tells what type this has. Write the type where it is stored."
  | .noCommonType ts => s!"These have no type in common: {commas (ts.map v.shownTy)}. Write the type that is meant."
  | .noOperator op l r => s!"{operatorText op} does not take {v.shownTy l} and {v.shownTy r}."
  | .noUnary op t => s!"{unaryText op} does not take {v.shownTy t}."
  | .notTestable is target => s!"{v.shownTy is} can never be {v.shownTy target}."
  | .badTarget t =>
    s!"is and as cannot test for {v.shownTy t}. They take a class, an interface or another type without ?."
  | .notCallable t => s!"{v.shownTy t} cannot be called."
  | .argCount min none got => s!"This takes at least {counted min "argument"}, not {got}."
  | .argCount min (some max) got =>
    let takes := if min == max then counted min "argument" else s!"{min} to {counted max "argument"}"
    s!"This takes {takes}, not {got}."
  | .namedArg n => s!"\"{v.text n}\" cannot be given by name here."
  | .unnamedField ns => s!"Write which field this is for: {listed (ns.map v.text)}, as in field = value."
  | .missingFields ns => s!"A value is missing for {listed (ns.map v.text)}."
  | .overload ts true => s!"Several forms of this take ({commas (ts.map v.shownTy)}) equally well."
  | .overload ts false => s!"No form of this takes ({commas (ts.map v.shownTy)})."
  | .needsTypeArgs ns => s!"Nothing here tells {listed (ns.map v.text)}. Write the type arguments, as in make[int]()."
  | .abstractNew n => s!"\"{v.text n}\" is @abstract, so no object of it can be created."
  | .bindLengths =>
    "After this bind, the rest can take several numbers of arguments. Write the function type that is meant, or use a lambda."
  | .awaitPlace => "await can only stand in an async function."
  | .notAwaitable t => s!"{v.shownTy t} cannot be awaited."
  | .tryPlace => "? can only stand in the body of a function."
  | .notTryable t => s!"? needs a value that may be None, or a Result. This is {v.shownTy t}."
  | .tryResult is result => s!"? would return {v.shownTy is} from here, but the function returns {v.shownTy result}."
  | .dropped (.task _) => "Nothing uses this task. Await it, store it, or let it run on its own with .detach()."
  | .dropped _ => "Nothing uses this result. Handle its error, or ignore it with .ok()."
  | .unassigned n => s!"\"{v.text n}\" may have no value yet."
  | .emptySlot n => s!"\"{v.text n}\" has no value yet."
  | .notWritable why => why.text
  | .returnsValue => "The function returns void, so return takes no value."
  | .returnsNothing t => s!"The function returns {v.shownTy t}, so return needs a value."
  | .noReturn t => s!"The function returns {v.shownTy t}, but its end can be reached without a return."
  | .outsideLoop => "break and continue can only stand in a loop."
  | .notIterable t => s!"for cannot go through {v.shownTy t}."
  | .loopTypes ns => s!"The type of {listed (ns.map v.text)} changes with every round of this loop. Write its type."
  | .notConst => "This must be a constant."
  | .constFails => "This always fails."
  | .notExhaustive [] => "This match needs a branch for everything else, such as _."
  | .notExhaustive ns => s!"This match has no branch for {listed (ns.map v.text)}."
  | .badPattern t => s!"This pattern can never match {v.shownTy t}."
  | .alternatives n => s!"Every alternative of this branch must bind \"{v.text n}\", with the same type."
  | .noNode path => s!"A scene that uses this class has no node \"{path}\"."
  | .notByName n => s!"The engine cannot find \"{v.text n}\" by its name. Mark it @reflect."
  | .mount why => why.text v
  | .internal what =>
    s!"This is a defect of the compiler, not of your code: it could not compile {what}. Please report it with this file."
  | .onreadyExport => "@onready sets this variable after the scene has, so the value that the scene stores is lost."
  | .sharedResource => "Other objects use this resource too, so they change with it."
  | .textConversion =>
    "This converts the text each time it runs. A literal of the wanted kind does not, such as &\"jump\" or ^\"Arm/Hand\"."
  | .nodeNowhere path => s!"No scene that uses this class has a node \"{path}\"."
  | .rootPath n => s!"This finds whatever node is called \"{v.text n}\" when it runs. The autoload is {v.text n}."
  | .orphanFields ns => s!"A value is missing for {listed (ns.map v.text)}. Nothing uses this scene yet."
  | .animationTarget => "An animation finds no node there in this scene."

/-- What stands at the places of `Diag.also`. -/
def Issue.alsoText : Issue → String
  | .ambiguousMember _ | .parentsClash _ | .twoMeanings _ => "One of them."
  | .duplicate _ => "The first one."
  | .inherited _ | .override .. => "The member above."
  | .taken _ => "The other meaning."
  | .boundsExclude => "The other constraint."
  | .notBelow .. | .lacks .. => "This has the name of the constraint, and hides it."
  | .cycle _ => "This leads on."
  | .annotation .. => "The other annotation."
  | .unimplemented _ => "This is not implemented."
  | .loopTypes _ => "The type changes here."
  | .alternatives _ => "The other alternative."
  | .noNode _ => "This scene does not have it."
  | .sharedResource => "This uses it too."
  | .rootPath _ => "The autoload."
  | _ => "Declared here."

/-- Where a scene or a resource names a member, there is no method above, and what it stores needs
another annotation. -/
def Diag.text (v : DeclView) (d : Diag) : String :=
  match d.at_, d.issue with
  | .code p, .undeclaredType n under =>
    match valueNamed v under p.piece.owner n with
    | some (what, _) => s!"\"{v.text n}\" is {what}, not a type."
    | none => d.issue.text v
  | .saved .., .override n why => why.savedText (v.text n)
  | .saved _ (.given ..), .notByName n => s!"The engine cannot find \"{v.text n}\" by its name. Mark it @export."
  | .saved _ (.method _), .noNode _ => "The node that this connection leads to is not there."
  | .saved .., .noNode path => s!"There is no node \"{path}\" here."
  | _, i => i.text v

/-- The other places that a report points to: those that its call has given, and the value of
a name that is no type. -/
def Diag.pointsTo (v : DeclView) (d : Diag) : List Stand :=
  match d.at_, d.issue with
  | .code p, .undeclaredType n under =>
    d.also ++ ((valueNamed v under p.piece.owner n).bind (·.2)).toList.map fun m => .code (declPlace v m)
  | _, _ => d.also

def Diag.alsoText (d : Diag) : String :=
  match d.at_, d.issue with
  | .saved .., .override .. => "Declared here."
  | .saved .., .noNode _ => "Declared here."
  | .saved .., .notBelow .. | .autoload _, .notBelow .. | .code ⟨.body ⟨_, .annotation _⟩, _⟩, .notBelow .. =>
    "This asks for it."
  | _, i => i.alsoText

end Out
