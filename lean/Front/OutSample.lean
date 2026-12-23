import Front.Out
import Front.Sample

/-
What the calls give for two versions of a method of `Front.Sample`, and for the
headers around it. File 2 has

    class D extends Base implements Holder[S]:
        pub func get() -> S: ...
    class Broken extends Nowhere:

`right` is the body `return S(a = 1)`. `wrong` has an error of each origin:

    var k = Nowhere.new()     # reported here
    var m := Broken.new()     # Broken has no base: reported at its header
    k                         # rests on the first one
    return S(a = )            # reported by the parser

`Front/Proof/OutSample.lean` proves that both meet the conditions of `Front.Out`,
with the answers of `Front.Resolve` for the headers and in the same view, so that
the conditions can hold together. The Core-E here is a stand-in: no condition
looks into it.
-/

namespace Out.Sample
open Syntax SyntaxKinds Types
open Front.Sample
open Front (DeclView)

def view : DeclView := legal

def at_ (id first stop : UInt32) : Loc := ⟨id, first, stop, false⟩

def ident (name : String) (token : UInt32) : Ident := ⟨nameOf name, token⟩

/-- `get`, whose body this is. -/
def code : Front.BodyId := ⟨dGet, .func⟩

/-! ## `return S(a = 1)` -/

def rightCode : Block :=
  .present (at_ 0 0 11)
    [.return_ (at_ 1 0 10) (some (.postfix (at_ 2 2 10) (.name (at_ 3 2 3) (nameOf "S"))
      [.call (at_ 4 3 10) [.named (at_ 5 4 9) (ident "a" 4) (.literal (at_ 6 8 9) (.int 1))]]))]

def rightOut : BodyOut where
  uses := [⟨⟨3, none⟩, .decl s, none⟩, ⟨⟨5, none⟩, .decl sA, some (.builtin .int)⟩]

def entry (body : Code) : DraftEntry :=
  { name := "script.Main.D.func.get", params := [], outputs := [0], body, vars := #["k", "m"], labels := #[] }

def rightDraft : Draft where
  sigma := { (default : CoreK.Program) with typeDecls := #[.data "script.Main.S" #[] 0] }
  entries := [entry (.scope "body" (.ret [.op (.make 0 "") [.atom (.lit (.int 1))] (.code "Main.D.get" (some .func) (.node 4))]))]
  names := [s]

/-! ## The body with errors -/

def wrongCode : Block :=
  .present (at_ 0 0 40)
    [.var (at_ 1 0 9) (some (ident "k" 1)) none false
       (some (.postfix (at_ 2 4 9) (.name (at_ 3 4 5) (nameOf "Nowhere"))
         [.member (at_ 4 5 7) (some (ident "new" 6)), .call (at_ 5 7 9) []])),
     .var (at_ 6 10 19) (some (ident "m" 11)) none true
       (some (.postfix (at_ 7 14 19) (.name (at_ 8 14 15) (nameOf "Broken"))
         [.member (at_ 9 15 17) (some (ident "new" 16)), .call (at_ 10 17 19) []])),
     .expr (at_ 11 20 21) (.name (at_ 12 20 21) (nameOf "k")),
     .return_ (at_ 13 22 30) (some (.postfix (at_ 14 24 30) (.name (at_ 15 24 25) (nameOf "S"))
       [.call (at_ 16 25 30) [.named (at_ 17 26 28) (ident "a" 26) (.hole (at_ 18 28 28) .missing)]]))]

/-- `Nowhere` in the body. -/
def nowhere : Place := ⟨.body code, .name 3⟩

def wrongOut : BodyOut where
  diags := [⟨.undeclared (nameOf "Nowhere"), .code nowhere, []⟩]
  uses :=
    [⟨⟨8, none⟩, .decl broken, none⟩, ⟨⟨12, none⟩, .local 1, none⟩, ⟨⟨15, none⟩, .decl s, none⟩,
     ⟨⟨17, none⟩, .decl sA, some (.builtin .int)⟩]

def wrongDraft : Draft where
  sigma := default
  entries :=
    [entry (.scope "body" (.let_ [0] (.gap (.here nowhere) [])
      (.let_ [1] (.gap (.item (.cls broken)) [])
        (.seq (.gap (.here nowhere) [])
          (.ret [.op (.make 0 "") [.gap (.syntax 2) []] (.code "Main.D.get" (some .func) (.node 16))])))))]
  names := [s, broken]

/-! ## Headers -/

/-- `class Broken extends Nowhere:` -/
def brokenClass : Syntax.Item :=
  .class_ (at_ 0 0 12) none false (some (ident "Broken" 2)) none
    (some ⟨at_ 1 4 7, .path (.mk (at_ 2 6 7) (.mk (at_ 3 6 7) (nameOf "Nowhere") []) [] none)⟩) none
    (.block (at_ 4 9 12) [.pass (at_ 5 10 11)])

/-- What `Front.Resolve` answers and reports for the base, which stands at node 3. -/
def brokenBase : Answer (.base broken) :=
  let (ans, r) := view.solveBase broken (some (.name 3 (nameOf "Nowhere")))
  { ans, diags := r.errors.map fun (at_, why) => ofWhy (.decl broken) none at_ why, because := r.because }

/-- The class above it reports nothing. Its answer rests on that of the base. -/
def brokenCls : Answer (.cls broken) :=
  let (ans, r) := view.solveCls broken []
  { ans, diags := r.errors.map fun (at_, why) => ofWhy (.decl broken) none at_ why, because := r.because }

/-- `class D extends Base implements Holder[S]:`, without the method, whose tree
is its own. -/
def dClass : Syntax.Item :=
  .class_ (at_ 0 0 20) none false (some (ident "D" 2)) none
    (some ⟨at_ 1 4 7, .path (.mk (at_ 2 6 7) (.mk (at_ 3 6 7) (nameOf "Base") []) [] none)⟩)
    (some ⟨at_ 4 8 14, [.path (.mk (at_ 5 10 14) (.mk (at_ 6 10 14) (nameOf "Holder")
      [.path (.mk (at_ 7 12 13) (.mk (at_ 8 12 13) (nameOf "S") []) [] none) 0]) [] none) 0]⟩)
    (.block (at_ 9 15 20) [.pass (at_ 10 16 17)])

def dOut : DeclOut where
  uses := [⟨⟨3, none⟩, .decl base, none⟩, ⟨⟨6, none⟩, .decl holder, none⟩, ⟨⟨8, none⟩, .decl s, none⟩]
  same := [(.decl dGet, .decl holderGet)]

/-! ## Files -/

/-- The file with `D` alone, and `get` its only code. -/
def rightFile : FileOut where
  decls := [(d, dOut)]
  bodies := [(code, rightOut)]
  program := match rightDraft.program? with | some p => .ok p | none => .error []

def wrongFile : FileOut where
  decls := [(d, dOut)]
  bodies := [(code, wrongOut)]
  program := .error wrongDraft.gaps.eraseDups

end Out.Sample
