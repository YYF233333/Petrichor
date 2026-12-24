/-
Sources filled in from their text and a reading: what is taken, what is refused, and that a wrong reading never counts against the source.
-/
import Meaning.Judge.Claims

namespace Meaning.Filled
open Judge

/-- What became of a source with a reading, or with none. A line is one of the reading. -/
inductive Became where
  | taken
  /-- The verifier or chapter 1 refuses it by this clause. -/
  | breaks (rule : String)
  | lacks (why : Why) (what : String)
  /-- The verifier has no rules for something that the program needs. -/
  | beyond (why : String)
  /-- The reading does not fit the source or its declarations. -/
  | unfit (line : Nat)
  /-- The trees say something else than these lines. -/
  | differs (lines : List Nat)
  deriving BEq, Repr

def become (source : String) (reading : Option String := none) : Became := Id.run do
  let bytes := source.toUTF8
  let .ok s := Grammar.read bytes | return .breaks "1"
  let text (n : Types.NameId) := (s.names[n.toNat]?).getD "?"   -- Every name of the source is in its list.
  let n := Names.of s.names.toList
  let plain : Input := { path := "t.pet", root := s.root, text }
  let places := Places.of bytes s
  let mut told := []
  let mut input := plain
  if let some reading := reading then
    let r ← match Reading.read reading with
      | .ok r => r
      | .error e => return .unfit e.1
    let all ← match Reading.attach (Reading.Lines.of bytes s) r with
      | .ok all => all
      | .error e => return .unfit e.1
    let P := outline n [shellsOf n 0 { plain with said := some {} }]
    let some own := P.files.head?.bind (·.classes.head?) | return .breaks "1"
    let names := (rootItems s.root).filterMap fun
      | .var _ _ _ _ (some x) .. | .const _ _ _ (some x) .. | .func _ _ _ _ _ (some x) .. => some (text x.name)
      | _ => none
    told ← match ({ P, id := n.id, own, names } : Scope).claims places.parens all with
      | .ok all => all
      | .error e => return .unfit e.1
    input := { plain with said := some (said places.parens told) }
  let r := fill n [input]
  if let some l := r.lacks.find? (·.why == .refused) <|> r.lacks.head? then return .lacks l.why l.what
  let report := r.program.report [input.source]
  if let b :: _ := report.breaches then return .breaks b.rule
  if let o :: _ := report.outside then return .beyond o.why
  match disagreements r.program places (r.program.files.flatMap File.shows) told with
  | [] => return .taken
  | wrong => return .differs (wrong.map (·.1))

def hits := "var hp: int = 3\n\nfunc hit(n: int) -> int:\n\thp -= n\n\tvar k := (n + 1) * 2.0\n\treturn hp\n"
def right := "4: hp -= n\n  `hp` is hp : int\n6: return hp\n  `hp` is hp : int\n"
/-- With claims about the line between the two. -/
def more (claims : String) : String := right.replace "6:" ("5: var k := (n + 1) * 2.0\n" ++ claims ++ "6:")

#guard become hits (some right) == .taken
#guard become hits (some (more "  `k` : float\n  `n` is n at 3 : int\n  `n + 1` : int => float\n")) == .taken
-- What the trees do not say.
#guard become hits (some (right.replace "`hp` is hp : int\n6" "`hp` is hp : float\n6")) == .differs [2]
#guard become hits (some (more "  `n + 1` : int\n")) == .differs [4] && become hits (some (more "  `n` is n at 4\n")) == .differs [4]
-- What is not about this source, by the line of the reading.
#guard become hits (some "4: hp -= k\n") == .unfit 1 && become hits (some (right.replace "is hp" "is mp")) == .unfit 2
-- A name need not be said: it is looked up. Without a reading the functions answer for fewer forms.
#guard become hits (some "") == .taken && become hits == .lacks .unsettled "a member that is no function"
def points := "struct P:\n\tvar x: int\n\tvar at: Inner.Q\n\nclass Inner:\n\tstruct Q:\n\t\tvar n: float = 1.0\n\tvar ps: Array[P] = []\n\tfunc add(p: P) -> int:\n\t\tps.append(p)\n\t\treturn ps[0].x + ps.size()\n\nfunc go(i: Inner) -> void:\n\tvar d := {a = 1}\n\tprint(i.add(P(x = 1, at = Inner.Q())), str(d.a), len(i.ps))\n"
#guard become points (some "") == .taken
#guard become points (some "15: print(i.add(P(x = 1, at = Inner.Q())), str(d.a), len(i.ps))\n  `P` is type P\n  `Inner.Q` is type Inner.Q\n  `P(x = 1, at = Inner.Q())` : P\n  `i.add` is Inner.add\n  `d.a` is key a : int\n  `len` is len\n  `i.ps` is Inner.ps : Array[P]\n") == .taken
#guard become points (some "15: print(i.add(P(x = 1, at = Inner.Q())), str(d.a), len(i.ps))\n  `len` is str\n") matches .lacks .misread _
-- What has to be said: the type of a variable of the class that has none.
def count := "var n := 1\n\nfunc go() -> int:\n\treturn n\n"
#guard become count (some "") == .lacks .unsettled "the type of n" && become count (some "1: var n := 1\n  `n` : int\n") == .taken

-- §2.1.1.3 A base that the slice does not have: the verifier refuses nothing and leaves the class out.
def farBase := "extends Sprite2D\n\nfunc f() -> void:\n\tpass\n"
#guard become farBase (some "1: extends Sprite2D\n  `Sprite2D` is type Sprite2D\n") matches .beyond _

-- §3.5.1a The same source with a reading and without. Only without one it is the source that is refused.
def adds := "func f() -> int:\n\treturn 1 + \"a\"\n"
#guard become adds == .lacks .refused "3.5.1a" && become adds (some "") == .lacks .misread "3.5.1a"
-- A reading that makes a legal source wrong.
def twice := "func f(xs: Array[int]) -> int:\n\treturn xs.size() + 1\n"
#guard become twice (some "2: return xs.size() + 1\n  `xs.size` is Array.size\n") == .taken
#guard become twice (some "2: return xs.size() + 1\n  `xs.size` is Array.append\n") == .differs [2]

-- §3.2.1h1 §3.5.1 What was refused once and runs: a new array behind `in` or `%` is not built for what stands before it.
#guard ["2 == 2 in [true]", "\"%d-%s\" % [1, \"a\"]", "1 in [2]"].all fun e => become s!"func f() -> void:\n\tprint({e})\n" matches .lacks .unsettled _
#guard become "func f(s: String) -> void:\n\ts %= [1]\n" matches .lacks .unsettled _

end Meaning.Filled
