import Basis.Form

/-
Which of two operators Godot applies first, for each two of them (01 §1.5). A question writes them behind each other
without parentheses, and with parentheses in the two ways, and says which of these gives the same. The values are such that the
two ways differ; they were found by trying all of `pool`.
-/

namespace Basis.Order

/-- An operator beside another one. -/
inductive Op where
  /-- `a op b` -/
  | between (sign : String)
  /-- `op a` -/
  | before (sign : String)
  | is (type : String) | isNot (type : String) | as (type : String)
  /-- `a if c else 9`, of which the second operator stands before the `if`. -/
  | if_
  /-- `a if b else c`, of which the second operator stands behind the `else`. -/
  | else_
  deriving DecidableEq, Repr

/-- What the operands are, by their numbers. -/
def pool : List String := ["0", "1", "2", "3", "7", "-3", "2.5", "1e16", "0.1", "true", "false", "[1]", "[true, 5]", "[false, 2]", "\"a\"", "[[1], 1]", "\"%s\"",
  "\"%d\"", "[\"a\"]", "[]", "\"\"", "{1: 2}", "\"ab\"", "[1, 1]", "1e300", "-1"]

/-- An operator behind the value `left`. -/
def Op.behind (left : String) : Op → String
  | .between sign => left ++ " " ++ sign ++ " c"
  | .is type => left ++ " is " ++ type
  | .isNot type => left ++ " is not " ++ type
  | .as type => left ++ " as " ++ type
  | .if_ => left ++ " if c else 9"
  | .before _ | .else_ => ""

/-- Two operators behind each other: as they stand, the first one in parentheses, and the second one. -/
def groupings (first second : Op) : List String :=
  match first with
  | .between sign => let left := "a " ++ sign ++ " "
    [second.behind (left ++ "b"), second.behind ("(" ++ left ++ "b)"), left ++ "(" ++ second.behind "b" ++ ")"]
  | .before sign => [second.behind (sign ++ " b"), second.behind ("(" ++ sign ++ " b)"), sign ++ " (" ++ second.behind "b" ++ ")"]
  | .else_ => let last := if second matches .between _ | .if_ then "5" else "c"
    [second.behind ("a if b else " ++ last), second.behind ("(a if b else " ++ last ++ ")"), "a if b else (" ++ second.behind last ++ ")"]
  | _ => []

/-- `a op before b second c`, where `before` stands before an operand: as it stands, `before` only for `b`, which with the ranks of the
two others makes `out`, and for all behind it. -/
def prefixed (op before second : String) (left : Bool) : List String :=
  let inner := before ++ " b"
  ["a " ++ op ++ " " ++ inner ++ " " ++ second ++ " c",
   if left then "(a " ++ op ++ " (" ++ inner ++ ")) " ++ second ++ " c" else "a " ++ op ++ " ((" ++ inner ++ ") " ++ second ++ " c)",
   "a " ++ op ++ " (" ++ before ++ " (b " ++ second ++ " c))"]

/-- One line of a script: which of the last two of three expressions gives what the first one gives. -/
def lineOf (texts : List String) (values : List Nat) : String :=
  let args := ", ".intercalate (values.map fun n => (pool[n]?).getD "")
  "\tout += which([" ++ ", ".intercalate (texts.map fun t => "func(a, b, c): return " ++ t) ++ "], [" ++ args ++ "])\n"

/-- `1` where the first operator is applied first, `2` where the second one is. -/
def whichScript (lines : List String) : String :=
  "static func which(all: Array, values: Array) -> String:\n\tvar got := all.map(func(one): return var_to_str(one.callv(values)))\n" ++
  "\treturn \"?\" if got[1] == got[2] else \"1\" if got[0] == got[1] else \"2\" if got[0] == got[2] else \"?\"\n" ++
  "static func f():\n\tvar out := \"\"\n" ++ String.join lines ++ "\treturn out\n"

/-- A first operator, and each second one with the numbers of three values. -/
abbrev Beside := Op × List (Op × List Nat)

/-- Two operators for which the two ways give two values. -/
def beside : List Beside := [
  (.between "**", [
    (.between "**", [0, 0, 0]), (.between "*", [0, 0, 0]), (.between "/", [0, 0, 2]), (.between "%", [0, 0, 1]), (.between "+", [0, 0, 1]),
    (.between "-", [0, 0, 1]), (.between "<<", [0, 0, 1]), (.between ">>", [0, 0, 1]), (.between "&", [0, 0, 0]), (.between "^", [0, 0, 2]),
    (.between "|", [0, 0, 1]), (.as "int", [0, 8, 0]), (.if_, [0, 0, 0])]),
  (.between "*", [
    (.between "**", [0, 0, 0]), (.between "*", [0, 7, 24]), (.between "/", [2, 1, 2]), (.between "%", [2, 1, 2]), (.between "+", [0, 0, 1]),
    (.between "-", [0, 0, 1]), (.between ">>", [2, 1, 1]), (.between "&", [2, 1, 1]), (.between "^", [0, 0, 1]), (.between "|", [0, 0, 1]),
    (.as "int", [2, 6, 0]), (.if_, [0, 0, 0])]),
  (.between "/", [
    (.between "**", [0, 1, 0]), (.between "*", [0, 6, 0]), (.between "/", [0, 6, 0]), (.between "%", [1, 3, 2]), (.between "+", [0, 1, 1]),
    (.between "-", [0, 1, 2]), (.between "<<", [1, 1, 1]), (.between ">>", [1, 2, 1]), (.between "&", [1, 3, 1]), (.between "^", [0, 1, 2]),
    (.between "|", [0, 1, 1]), (.as "int", [2, 6, 0]), (.if_, [0, 0, 0])]),
  (.between "%", [
    (.between "**", [0, 1, 0]), (.between "*", [1, 1, 2]), (.between "/", [1, 2, 25]), (.between "%", [1, 3, 2]), (.between "+", [0, 1, 1]),
    (.between "-", [0, 1, 2]), (.between "<<", [1, 1, 1]), (.between ">>", [1, 4, 1]), (.between "&", [1, 2, 2]), (.between "^", [0, 1, 2]),
    (.between "|", [0, 1, 1]), (.between "==", [16, 14, 14]), (.between "!=", [16, 14, 14]), (.between "<", [16, 14, 14]), (.between "<=", [16, 14, 14]),
    (.between ">", [16, 14, 14]), (.between ">=", [16, 14, 14]), (.between "in", [16, 0, 11]), (.between "not in", [16, 0, 11]), (.between "and", [16, 0, 0]),
    (.between "&&", [16, 0, 0]), (.between "or", [16, 0, 0]), (.between "||", [16, 0, 0]), (.as "int", [16, 0, 0]), (.is "bool", [16, 0, 0]), (.if_, [0, 0, 0]),
    (.isNot "bool", [16, 0, 0])]),
  (.between "+", [
    (.between "**", [1, 0, 0]), (.between "*", [1, 0, 0]), (.between "/", [1, 0, 2]), (.between "%", [1, 0, 1]), (.between "+", [1, 1, 7]),
    (.between "-", [1, 1, 7]), (.between "<<", [1, 0, 1]), (.between ">>", [1, 0, 1]), (.between "&", [1, 0, 0]), (.between "^", [1, 0, 1]),
    (.between "|", [1, 0, 1]), (.if_, [1, 0, 0]), (.as "int", [1, 7, 0])]),
  (.between "-", [
    (.between "**", [0, 0, 0]), (.between "*", [1, 0, 0]), (.between "/", [1, 0, 2]), (.between "%", [1, 0, 1]), (.between "+", [0, 0, 1]),
    (.between "-", [0, 0, 1]), (.between "<<", [1, 0, 1]), (.between ">>", [0, 1, 1]), (.between "&", [0, 1, 1]), (.between "^", [0, 0, 1]),
    (.between "|", [0, 0, 1]), (.as "int", [1, 7, 0]), (.if_, [0, 0, 0])]),
  (.between "<<", [
    (.between "**", [0, 0, 0]), (.between "*", [1, 0, 0]), (.between "/", [1, 0, 2]), (.between "%", [1, 0, 1]), (.between "+", [0, 0, 1]),
    (.between "-", [0, 0, 1]), (.between "<<", [1, 0, 1]), (.between ">>", [1, 0, 1]), (.between "&", [1, 0, 0]), (.between "^", [0, 0, 1]),
    (.between "|", [0, 0, 1]), (.if_, [0, 0, 0])]),
  (.between ">>", [
    (.between "**", [0, 0, 0]), (.between "*", [1, 0, 0]), (.between "/", [1, 0, 2]), (.between "%", [1, 0, 1]), (.between "+", [0, 0, 1]),
    (.between "-", [0, 0, 1]), (.between "<<", [1, 0, 1]), (.between ">>", [1, 0, 1]), (.between "&", [1, 0, 0]), (.between "^", [0, 0, 1]),
    (.between "|", [0, 0, 1]), (.if_, [0, 0, 0])]),
  (.between "&", [
    (.between "**", [0, 0, 0]), (.between "*", [1, 1, 2]), (.between "/", [1, 1, 25]), (.between "%", [1, 3, 3]), (.between "+", [0, 0, 1]),
    (.between "-", [0, 0, 1]), (.between "<<", [1, 1, 1]), (.between ">>", [1, 2, 1]), (.between "^", [0, 0, 1]), (.between "|", [0, 0, 1]), (.if_, [0, 0, 0])]),
  (.between "^", [
    (.between "**", [1, 0, 0]), (.between "*", [1, 0, 0]), (.between "/", [1, 0, 2]), (.between "%", [1, 0, 1]), (.between "+", [1, 0, 1]),
    (.between "-", [1, 0, 1]), (.between "<<", [1, 0, 1]), (.between ">>", [1, 0, 1]), (.between "&", [1, 0, 0]), (.between "|", [1, 0, 1]), (.if_, [1, 0, 0])]),
  (.between "|", [
    (.between "**", [1, 0, 5]), (.between "*", [1, 0, 0]), (.between "/", [1, 0, 2]), (.between "%", [1, 0, 1]), (.between "+", [1, 0, 1]),
    (.between "-", [1, 0, 1]), (.between "<<", [1, 0, 1]), (.between ">>", [1, 0, 1]), (.between "&", [1, 0, 0]), (.between "^", [1, 0, 1]), (.if_, [2, 0, 0])]),
  (.between "==", [
    (.between "<", [10, 9, 10]), (.between "<=", [10, 9, 9]), (.between ">", [10, 9, 9]), (.between ">=", [10, 9, 10]), (.between "in", [10, 9, 11]),
    (.between "not in", [10, 9, 11]), (.between "and", [10, 9, 0]), (.between "&&", [10, 9, 0]), (.between "or", [10, 9, 1]), (.between "||", [10, 9, 1]),
    (.isNot "bool", [10, 9, 0]), (.as "int", [0, 0, 0]), (.is "int", [10, 9, 0]), (.if_, [0, 0, 0])]),
  (.between "!=", [
    (.between "<", [9, 9, 10]), (.between "<=", [9, 9, 9]), (.between ">", [9, 9, 9]), (.between ">=", [9, 9, 10]), (.between "in", [9, 9, 11]),
    (.between "not in", [9, 9, 11]), (.between "and", [9, 9, 0]), (.between "&&", [9, 9, 0]), (.between "or", [9, 9, 1]), (.between "||", [9, 9, 1]),
    (.as "int", [0, 0, 0]), (.is "int", [9, 9, 0]), (.isNot "int", [9, 9, 0]), (.if_, [0, 0, 0])]),
  (.between "<", [
    (.between "==", [9, 9, 10]), (.between "!=", [9, 9, 9]), (.between "<", [9, 9, 9]), (.between "<=", [9, 9, 9]), (.between ">=", [9, 9, 10]),
    (.between "in", [9, 9, 13]), (.between "not in", [9, 9, 11]), (.between "or", [9, 9, 1]), (.between "||", [9, 9, 1]), (.is "bool", [9, 9, 0]),
    (.isNot "int", [9, 9, 0]), (.as "int", [0, 0, 0]), (.if_, [0, 0, 0])]),
  (.between "<=", [
    (.between "==", [10, 9, 10]), (.between "!=", [10, 9, 9]), (.between "<", [10, 9, 9]), (.between "<=", [10, 9, 10]), (.between ">", [10, 9, 9]),
    (.between "in", [10, 9, 11]), (.between "not in", [10, 9, 12]), (.between "and", [10, 9, 0]), (.between "&&", [10, 9, 0]), (.isNot "bool", [10, 9, 0]),
    (.as "int", [0, 0, 0]), (.is "String", [10, 9, 0]), (.if_, [0, 0, 0])]),
  (.between ">", [
    (.between "==", [10, 9, 10]), (.between "!=", [10, 9, 9]), (.between "<", [9, 9, 10]), (.between "<=", [9, 9, 9]), (.between ">", [9, 9, 9]),
    (.between ">=", [9, 9, 10]), (.between "in", [9, 9, 11]), (.between "not in", [9, 9, 11]), (.between "and", [9, 9, 0]), (.between "&&", [9, 9, 0]),
    (.between "or", [9, 9, 1]), (.between "||", [9, 9, 1]), (.as "int", [0, 0, 0]), (.is "bool", [9, 9, 0]), (.if_, [0, 0, 0]), (.isNot "bool", [9, 9, 0])]),
  (.between ">=", [
    (.between "==", [9, 9, 10]), (.between "!=", [9, 9, 9]), (.between "<", [9, 9, 9]), (.between "<=", [9, 9, 10]), (.between ">", [9, 9, 9]),
    (.between ">=", [10, 9, 10]), (.between "in", [9, 9, 11]), (.between "not in", [9, 9, 12]), (.between "and", [9, 9, 0]), (.between "&&", [9, 9, 0]),
    (.between "or", [10, 9, 1]), (.between "||", [10, 9, 1]), (.is "bool", [10, 9, 0]), (.if_, [0, 0, 0]), (.isNot "bool", [9, 9, 0]), (.as "int", [0, 0, 0])]),
  (.between "and", [
    (.between "==", [0, 0, 10]), (.between "!=", [0, 0, 9]), (.between "<", [0, 0, 9]), (.between "<=", [0, 0, 9]), (.between ">=", [0, 0, 10]),
    (.between "in", [0, 0, 13]), (.between "not in", [0, 0, 11]), (.between "or", [0, 0, 1]), (.between "||", [0, 0, 1]), (.is "int", [1, 0, 0]),
    (.isNot "int", [0, 0, 0]), (.as "int", [0, 0, 0]), (.if_, [0, 0, 0])]),
  (.between "&&", [
    (.between "==", [0, 0, 10]), (.between "!=", [0, 0, 9]), (.between "<", [0, 0, 9]), (.between "<=", [0, 0, 9]), (.between ">=", [0, 0, 10]),
    (.between "in", [0, 0, 13]), (.between "not in", [0, 0, 11]), (.between "or", [0, 0, 1]), (.between "||", [0, 0, 1]), (.isNot "int", [0, 0, 0]),
    (.as "int", [0, 0, 0]), (.is "bool", [0, 0, 0]), (.if_, [0, 0, 0])]),
  (.between "or", [
    (.between "==", [1, 0, 10]), (.between "!=", [1, 0, 9]), (.between "<", [1, 0, 9]), (.between "<=", [1, 0, 10]), (.between ">", [1, 0, 9]),
    (.between "in", [0, 0, 13]), (.between "not in", [0, 0, 13]), (.between "and", [1, 0, 0]), (.between "&&", [1, 0, 0]), (.as "int", [0, 0, 0]),
    (.is "bool", [0, 0, 0]), (.if_, [0, 0, 0]), (.isNot "bool", [0, 0, 0])]),
  (.between "||", [
    (.between "==", [1, 0, 10]), (.between "!=", [1, 0, 9]), (.between "<", [1, 0, 9]), (.between "<=", [1, 0, 10]), (.between ">", [1, 0, 9]),
    (.between "in", [0, 0, 13]), (.between "not in", [0, 0, 13]), (.between "and", [1, 0, 0]), (.between "&&", [1, 0, 0]), (.is "bool", [0, 0, 0]),
    (.if_, [0, 0, 0]), (.isNot "bool", [0, 0, 0]), (.as "int", [0, 0, 0])]),
  (.else_, [
    (.between "**", [0, 1, 0]), (.between "*", [0, 1, 6]), (.between "/", [0, 1, 6]), (.between "%", [1, 1, 1]), (.between "+", [0, 1, 1]),
    (.between "-", [0, 1, 1]), (.between "<<", [1, 1, 1]), (.between ">>", [1, 1, 1]), (.between "&", [1, 1, 0]), (.between "^", [0, 1, 1]),
    (.between "|", [0, 1, 1]), (.between "==", [0, 1, 0]), (.between "!=", [0, 1, 0]), (.between "<", [0, 1, 0]), (.between "<=", [0, 1, 0]),
    (.between ">", [0, 1, 0]), (.between ">=", [0, 1, 0]), (.between "in", [0, 1, 11]), (.between "not in", [0, 1, 11]), (.between "and", [0, 1, 0]),
    (.between "&&", [0, 1, 0]), (.between "or", [0, 1, 0]), (.between "||", [0, 1, 0]), (.is "int", [0, 1, 0]), (.as "bool", [0, 1, 0]), (.if_, [0, 1, 0]),
    (.isNot "int", [0, 1, 0])]),
  (.before "-", [
    (.between "**", [0, 0, 0]), (.between "+", [0, 0, 1]), (.between "-", [0, 0, 1]), (.between ">>", [0, 1, 1]), (.between "&", [0, 1, 1]),
    (.between "^", [0, 0, 1]), (.between "|", [0, 0, 1]), (.if_, [0, 0, 0])]),
  (.before "~", [
    (.between "**", [0, 0, 0]), (.between "*", [0, 0, 0]), (.between "/", [0, 0, 2]), (.between "%", [0, 0, 1]), (.between "+", [0, 0, 1]),
    (.between "-", [0, 0, 1]), (.between "<<", [0, 0, 1]), (.between "&", [0, 0, 0]), (.between "|", [0, 0, 1]), (.if_, [0, 0, 0])]),
  (.before "not", [
    (.between "<", [0, 9, 10]), (.between "<=", [0, 9, 9]), (.between ">", [0, 9, 9]), (.between ">=", [0, 9, 10]), (.between "in", [0, 0, 11]),
    (.between "not in", [0, 0, 11]), (.between "and", [0, 0, 0]), (.between "&&", [0, 0, 0]), (.between "or", [0, 0, 1]), (.between "||", [0, 0, 1]),
    (.as "int", [0, 0, 0]), (.is "bool", [0, 9, 0]), (.if_, [0, 0, 0]), (.isNot "bool", [0, 9, 0])]),
  (.before "!", [
    (.between "<", [0, 9, 10]), (.between "<=", [0, 9, 9]), (.between ">", [0, 9, 9]), (.between ">=", [0, 9, 10]), (.between "in", [0, 0, 11]),
    (.between "not in", [0, 0, 11]), (.between "and", [0, 0, 0]), (.between "&&", [0, 0, 0]), (.between "or", [0, 0, 1]), (.between "||", [0, 0, 1]),
    (.as "int", [0, 0, 0]), (.is "int", [0, 6, 0]), (.isNot "int", [0, 6, 0]), (.if_, [0, 0, 0])])]

/-- An operator, and each second one with the numbers of three values and with how many of the three expressions stop with an error. -/
abbrev Stops := Op × List (Op × List Nat × Nat)

/-- Two for which no values were found that do so, and one of the two ways stops with an error. -/
def besideStops : List Stops := [
  (.between "**", [
    (.between "==", [0, 0, 0], 1), (.between "!=", [0, 0, 0], 1), (.between "<", [0, 0, 0], 1), (.between "<=", [0, 0, 0], 1), (.between ">", [0, 0, 0], 1),
    (.between ">=", [0, 0, 0], 1), (.between "in", [0, 0, 11], 1), (.between "not in", [0, 0, 11], 1), (.between "and", [0, 0, 0], 1),
    (.between "&&", [0, 0, 0], 1), (.between "or", [0, 0, 0], 1), (.between "||", [0, 0, 0], 1), (.is "int", [0, 0, 0], 2), (.isNot "int", [0, 0, 0], 2)]),
  (.between "*", [
    (.between "<<", [6, 0, 0], 2), (.between "==", [0, 0, 0], 1), (.between "!=", [0, 0, 0], 1), (.between "<", [0, 0, 0], 1), (.between "<=", [0, 0, 0], 1),
    (.between ">", [0, 0, 0], 1), (.between ">=", [0, 0, 0], 1), (.between "in", [0, 0, 11], 1), (.between "not in", [0, 0, 11], 1),
    (.between "and", [0, 0, 0], 1), (.between "&&", [0, 0, 0], 1), (.between "or", [0, 0, 0], 1), (.between "||", [0, 0, 0], 1), (.is "int", [0, 0, 0], 2),
    (.isNot "int", [0, 0, 0], 2)]),
  (.between "/", [
    (.between "==", [0, 1, 0], 1), (.between "!=", [0, 1, 0], 1), (.between "<", [0, 1, 0], 1), (.between "<=", [0, 1, 0], 1), (.between ">", [0, 1, 0], 1),
    (.between ">=", [0, 1, 0], 1), (.between "in", [0, 1, 11], 1), (.between "not in", [0, 1, 11], 1), (.between "and", [0, 1, 0], 1),
    (.between "&&", [0, 1, 0], 1), (.between "or", [0, 1, 0], 1), (.between "||", [0, 1, 0], 1), (.isNot "int", [0, 1, 0], 2), (.is "bool", [0, 1, 0], 2)]),
  (.between "+", [
    (.between "==", [0, 0, 0], 1), (.between "!=", [0, 0, 0], 1), (.between "<", [0, 0, 0], 1), (.between "<=", [0, 0, 0], 1), (.between ">", [0, 0, 0], 1),
    (.between ">=", [0, 0, 0], 1), (.between "in", [0, 0, 11], 1), (.between "not in", [0, 0, 11], 1), (.between "and", [0, 0, 0], 1),
    (.between "&&", [0, 0, 0], 1), (.between "or", [0, 0, 0], 1), (.between "||", [0, 0, 0], 1), (.is "bool", [0, 0, 0], 2), (.isNot "bool", [0, 0, 0], 2)]),
  (.between "-", [
    (.between "==", [0, 0, 0], 1), (.between "!=", [0, 0, 0], 1), (.between "<", [0, 0, 0], 1), (.between "<=", [0, 0, 0], 1), (.between ">", [0, 0, 0], 1),
    (.between ">=", [0, 0, 0], 1), (.between "in", [0, 0, 11], 1), (.between "not in", [0, 0, 11], 1), (.between "and", [0, 0, 0], 1),
    (.between "&&", [0, 0, 0], 1), (.between "or", [0, 0, 0], 1), (.between "||", [0, 0, 0], 1), (.isNot "bool", [0, 0, 0], 2), (.is "int", [0, 0, 0], 2)]),
  (.between "<<", [
    (.between "==", [0, 0, 0], 1), (.between "!=", [0, 0, 0], 1), (.between "<", [0, 0, 0], 1), (.between "<=", [0, 0, 0], 1), (.between ">", [0, 0, 0], 1),
    (.between ">=", [0, 0, 0], 1), (.between "in", [0, 0, 11], 1), (.between "not in", [0, 0, 11], 1), (.between "and", [0, 0, 0], 1),
    (.between "&&", [0, 0, 0], 1), (.between "or", [0, 0, 0], 1), (.between "||", [0, 0, 0], 1), (.as "bool", [0, 0, 0], 1), (.is "int", [0, 0, 0], 2),
    (.isNot "int", [0, 0, 0], 2)]),
  (.between ">>", [
    (.between "==", [0, 0, 0], 1), (.between "!=", [0, 0, 0], 1), (.between "<", [0, 0, 0], 1), (.between "<=", [0, 0, 0], 1), (.between ">", [0, 0, 0], 1),
    (.between ">=", [0, 0, 0], 1), (.between "in", [0, 0, 11], 1), (.between "not in", [0, 0, 11], 1), (.between "and", [0, 0, 0], 1),
    (.between "&&", [0, 0, 0], 1), (.between "or", [0, 0, 0], 1), (.between "||", [0, 0, 0], 1), (.as "float", [0, 0, 0], 1), (.is "int", [0, 0, 0], 2),
    (.isNot "int", [0, 0, 0], 2)]),
  (.between "&", [
    (.between "==", [0, 0, 0], 1), (.between "!=", [0, 0, 0], 1), (.between "<", [0, 0, 0], 1), (.between "<=", [0, 0, 0], 1), (.between ">", [0, 0, 0], 1),
    (.between ">=", [0, 0, 0], 1), (.between "in", [0, 0, 11], 1), (.between "not in", [0, 0, 11], 1), (.between "and", [0, 0, 0], 1),
    (.between "&&", [0, 0, 0], 1), (.between "or", [0, 0, 0], 1), (.between "||", [0, 0, 0], 1), (.as "float", [0, 0, 0], 1), (.isNot "int", [0, 0, 0], 2),
    (.is "bool", [0, 0, 0], 2)]),
  (.between "^", [
    (.between "==", [0, 0, 0], 1), (.between "!=", [0, 0, 0], 1), (.between "<", [0, 0, 0], 1), (.between "<=", [0, 0, 0], 1), (.between ">", [0, 0, 0], 1),
    (.between ">=", [0, 0, 0], 1), (.between "in", [0, 0, 11], 1), (.between "not in", [0, 0, 11], 1), (.between "and", [0, 0, 0], 1),
    (.between "&&", [0, 0, 0], 1), (.between "or", [0, 0, 0], 1), (.between "||", [0, 0, 0], 1), (.as "float", [0, 0, 0], 1), (.is "bool", [0, 0, 0], 2),
    (.isNot "bool", [0, 0, 0], 2)]),
  (.between "|", [
    (.between "==", [0, 0, 0], 1), (.between "!=", [0, 0, 0], 1), (.between "<", [0, 0, 0], 1), (.between "<=", [0, 0, 0], 1), (.between ">", [0, 0, 0], 1),
    (.between ">=", [0, 0, 0], 1), (.between "in", [0, 0, 11], 1), (.between "not in", [0, 0, 11], 1), (.between "and", [0, 0, 0], 1),
    (.between "&&", [0, 0, 0], 1), (.between "or", [0, 0, 0], 1), (.between "||", [0, 0, 0], 1), (.as "bool", [0, 0, 0], 1), (.is "bool", [0, 0, 0], 2),
    (.isNot "bool", [0, 0, 0], 2)]),
  (.between "==", [
    (.between "**", [0, 0, 0], 1), (.between "*", [0, 0, 0], 1), (.between "/", [0, 0, 1], 1), (.between "%", [0, 0, 1], 1), (.between "+", [0, 0, 0], 1),
    (.between "-", [0, 0, 0], 1), (.between "<<", [0, 0, 0], 1), (.between ">>", [0, 0, 0], 1), (.between "&", [0, 0, 0], 1), (.between "^", [0, 0, 0], 1),
    (.between "|", [0, 0, 0], 1), (.between "==", [0, 0, 9], 1), (.between "!=", [0, 0, 9], 1)]),
  (.between "!=", [
    (.between "**", [0, 0, 0], 1), (.between "*", [0, 0, 0], 1), (.between "/", [0, 0, 1], 1), (.between "%", [0, 0, 1], 1), (.between "+", [0, 0, 0], 1),
    (.between "-", [0, 0, 0], 1), (.between "<<", [0, 0, 0], 1), (.between ">>", [0, 0, 0], 1), (.between "&", [0, 0, 0], 1), (.between "^", [0, 0, 0], 1),
    (.between "|", [0, 0, 0], 1), (.between "==", [0, 0, 9], 1), (.between "!=", [0, 0, 9], 1)]),
  (.between "<", [
    (.between "**", [0, 0, 0], 1), (.between "*", [0, 0, 0], 1), (.between "/", [0, 0, 1], 1), (.between "%", [0, 0, 1], 1), (.between "+", [0, 0, 0], 1),
    (.between "-", [0, 0, 0], 1), (.between "<<", [0, 0, 0], 1), (.between ">>", [0, 0, 0], 1), (.between "&", [0, 0, 0], 1), (.between "^", [0, 0, 0], 1),
    (.between "|", [0, 0, 0], 1), (.between ">", [0, 0, 9], 1), (.between "and", [0, 0, 0], 1), (.between "&&", [0, 0, 0], 1)]),
  (.between "<=", [
    (.between "**", [0, 0, 0], 1), (.between "*", [0, 0, 0], 1), (.between "/", [0, 0, 1], 1), (.between "%", [0, 0, 1], 1), (.between "+", [0, 0, 0], 1),
    (.between "-", [0, 0, 0], 1), (.between "<<", [0, 0, 0], 1), (.between ">>", [0, 0, 0], 1), (.between "&", [0, 0, 0], 1), (.between "^", [0, 0, 0], 1),
    (.between "|", [0, 0, 0], 1), (.between ">=", [0, 0, 9], 1), (.between "or", [0, 0, 0], 1), (.between "||", [0, 0, 0], 1)]),
  (.between ">", [
    (.between "**", [0, 0, 0], 1), (.between "*", [0, 0, 0], 1), (.between "/", [0, 0, 1], 1), (.between "%", [0, 0, 1], 1), (.between "+", [0, 0, 0], 1),
    (.between "-", [0, 0, 0], 1), (.between "<<", [0, 0, 0], 1), (.between ">>", [0, 0, 0], 1), (.between "&", [0, 0, 0], 1), (.between "^", [0, 0, 0], 1),
    (.between "|", [0, 0, 0], 1)]),
  (.between ">=", [
    (.between "**", [0, 0, 0], 1), (.between "*", [0, 0, 0], 1), (.between "/", [0, 0, 1], 1), (.between "%", [0, 0, 1], 1), (.between "+", [0, 0, 0], 1),
    (.between "-", [0, 0, 0], 1), (.between "<<", [0, 0, 0], 1), (.between ">>", [0, 0, 0], 1), (.between "&", [0, 0, 0], 1), (.between "^", [0, 0, 0], 1),
    (.between "|", [0, 0, 0], 1)]),
  (.between "in", [
    (.between "%", [14, 14, 19], 1), (.between "+", [0, 11, 11], 1), (.between "==", [0, 11, 9], 2), (.between "!=", [0, 11, 9], 2),
    (.between "<", [0, 11, 9], 2), (.between "<=", [0, 11, 9], 2), (.between ">", [0, 11, 9], 2), (.between ">=", [0, 11, 9], 2),
    (.between "in", [0, 11, 11], 1), (.between "not in", [0, 11, 11], 1), (.between "and", [0, 11, 0], 1), (.between "&&", [0, 11, 0], 1),
    (.between "or", [0, 11, 0], 1), (.between "||", [0, 11, 0], 1), (.as "int", [14, 14, 0], 1), (.if_, [0, 0, 0], 1), (.isNot "bool", [0, 11, 0], 2),
    (.is "int", [0, 11, 0], 2)]),
  (.between "not in", [
    (.between "%", [14, 14, 19], 1), (.between "+", [0, 11, 11], 1), (.between "==", [0, 11, 9], 2), (.between "!=", [0, 11, 9], 2),
    (.between "<", [0, 11, 9], 2), (.between "<=", [0, 11, 9], 2), (.between ">", [0, 11, 9], 2), (.between ">=", [0, 11, 9], 2),
    (.between "in", [0, 11, 11], 1), (.between "not in", [0, 11, 11], 1), (.between "and", [0, 11, 0], 1), (.between "&&", [0, 11, 0], 1),
    (.between "or", [0, 11, 0], 1), (.between "||", [0, 11, 0], 1), (.as "int", [14, 14, 0], 1), (.if_, [0, 0, 0], 1), (.is "int", [0, 11, 0], 2),
    (.isNot "int", [0, 11, 0], 2)]),
  (.between "and", [
    (.between "**", [0, 0, 0], 1), (.between "*", [0, 0, 0], 1), (.between "/", [0, 0, 0], 1), (.between "%", [0, 0, 0], 1), (.between "+", [0, 0, 0], 1),
    (.between "-", [0, 0, 0], 1), (.between "<<", [0, 0, 0], 1), (.between ">>", [0, 0, 0], 1), (.between "&", [0, 0, 0], 1), (.between "^", [0, 0, 0], 1),
    (.between "|", [0, 0, 0], 1), (.between ">", [0, 0, 0], 1)]),
  (.between "&&", [
    (.between "**", [0, 0, 0], 1), (.between "*", [0, 0, 0], 1), (.between "/", [0, 0, 0], 1), (.between "%", [0, 0, 0], 1), (.between "+", [0, 0, 0], 1),
    (.between "-", [0, 0, 0], 1), (.between "<<", [0, 0, 0], 1), (.between ">>", [0, 0, 0], 1), (.between "&", [0, 0, 0], 1), (.between "^", [0, 0, 0], 1),
    (.between "|", [0, 0, 0], 1), (.between ">", [0, 0, 0], 1)]),
  (.between "or", [
    (.between "**", [0, 0, 0], 1), (.between "*", [0, 0, 0], 1), (.between "/", [0, 0, 1], 1), (.between "%", [0, 0, 1], 1), (.between "+", [0, 0, 0], 1),
    (.between "-", [0, 0, 0], 1), (.between "<<", [0, 0, 0], 1), (.between ">>", [0, 0, 0], 1), (.between "&", [0, 0, 0], 1), (.between "^", [0, 0, 0], 1),
    (.between "|", [0, 0, 0], 1), (.between ">=", [0, 0, 0], 1)]),
  (.between "||", [
    (.between "**", [0, 0, 0], 1), (.between "*", [0, 0, 0], 1), (.between "/", [0, 0, 1], 1), (.between "%", [0, 0, 1], 1), (.between "+", [0, 0, 0], 1),
    (.between "-", [0, 0, 0], 1), (.between "<<", [0, 0, 0], 1), (.between ">>", [0, 0, 0], 1), (.between "&", [0, 0, 0], 1), (.between "^", [0, 0, 0], 1),
    (.between "|", [0, 0, 0], 1), (.between ">=", [0, 0, 0], 1)]),
  (.before "+", [
    (.between "==", [0, 0, 0], 1), (.between "!=", [0, 0, 0], 1), (.between "<", [0, 0, 0], 1), (.between "<=", [0, 0, 0], 1), (.between ">", [0, 0, 0], 1),
    (.between ">=", [0, 0, 0], 1), (.between "in", [0, 0, 11], 1), (.between "not in", [0, 0, 11], 1), (.between "and", [0, 0, 0], 1),
    (.between "&&", [0, 0, 0], 1), (.between "or", [0, 0, 0], 1), (.between "||", [0, 0, 0], 1), (.as "int", [0, 9, 0], 2)]),
  (.before "-", [
    (.between "==", [0, 0, 0], 1), (.between "!=", [0, 0, 0], 1), (.between "<", [0, 0, 0], 1), (.between "<=", [0, 0, 0], 1), (.between ">", [0, 0, 0], 1),
    (.between ">=", [0, 0, 0], 1), (.between "in", [0, 0, 11], 1), (.between "not in", [0, 0, 11], 1), (.between "and", [0, 0, 0], 1),
    (.between "&&", [0, 0, 0], 1), (.between "or", [0, 0, 0], 1), (.between "||", [0, 0, 0], 1), (.as "int", [0, 9, 0], 2)]),
  (.before "~", [
    (.between "==", [0, 0, 0], 1), (.between "!=", [0, 0, 0], 1), (.between "<", [0, 0, 0], 1), (.between "<=", [0, 0, 0], 1), (.between ">", [0, 0, 0], 1),
    (.between ">=", [0, 0, 0], 1), (.between "in", [0, 0, 11], 1), (.between "not in", [0, 0, 11], 1), (.between "and", [0, 0, 0], 1),
    (.between "&&", [0, 0, 0], 1), (.between "or", [0, 0, 0], 1), (.between "||", [0, 0, 0], 1), (.as "int", [0, 6, 0], 2)]),
  (.before "not", [
    (.between "**", [0, 0, 0], 1), (.between "*", [0, 0, 0], 1), (.between "/", [0, 0, 1], 1), (.between "%", [0, 0, 1], 1), (.between "+", [0, 0, 0], 1),
    (.between "-", [0, 0, 0], 1), (.between "<<", [0, 0, 0], 1), (.between ">>", [0, 0, 0], 1), (.between "&", [0, 0, 0], 1), (.between "^", [0, 0, 0], 1),
    (.between "|", [0, 0, 0], 1), (.between "==", [0, 0, 0], 1), (.between "!=", [0, 0, 0], 1)]),
  (.before "!", [
    (.between "**", [0, 0, 0], 1), (.between "*", [0, 0, 0], 1), (.between "/", [0, 0, 1], 1), (.between "%", [0, 0, 1], 1), (.between "+", [0, 0, 0], 1),
    (.between "-", [0, 0, 0], 1), (.between "<<", [0, 0, 0], 1), (.between ">>", [0, 0, 0], 1), (.between "&", [0, 0, 0], 1), (.between "^", [0, 0, 0], 1),
    (.between "|", [0, 0, 0], 1), (.between "==", [0, 0, 0], 1), (.between "!=", [0, 0, 0], 1)])]

/-- The errors of a script whose first line is the sixth, one for each expression that stops. -/
def stops (counts : List Nat) : String :=
  " | ".intercalate (counts.zipIdx.flatMap fun (count, line) => List.replicate count s!"{6 + line}: Invalid operands")

/-- Two for which both ways always give the same, so that no program shows the order. -/
def alike : List (Op × List Op) := [
  (.between "&", [.between "&"]),
  (.between "^", [.between "^"]),
  (.between "|", [.between "|"]),
  (.between "and", [.between "and", .between "&&"]),
  (.between "&&", [.between "and", .between "&&"]),
  (.between "or", [.between "or", .between "||"]),
  (.between "||", [.between "or", .between "||"]),
  (.before "+", [.between "**", .between "*", .between "/", .between "%", .between "+", .between "-", .between "<<", .between ">>", .between "&", .between "^", .between "|", .if_]),
  (.before "-", [.between "*", .between "/", .between "%", .between "<<"]),
  (.before "~", [.between ">>", .between "^"])]

/-- An operator, one that stands before its operand and binds looser, and each third one with three values: where both ways give a value. -/
def third : List (String × String × List (String × List Nat)) := [
  ("**", "+", [
    ("**", [0, 0, 0]), ("*", [0, 0, 0]), ("/", [0, 0, 2]), ("%", [0, 0, 1]), ("+", [0, 0, 1]), ("-", [0, 0, 1]), ("<<", [0, 0, 1]), (">>", [0, 0, 1]),
    ("&", [0, 0, 0]), ("^", [0, 0, 2]), ("|", [0, 0, 1])]),
  ("**", "-", [
    ("**", [0, 0, 0]), ("*", [0, 0, 0]), ("/", [0, 0, 2]), ("%", [0, 0, 1]), ("+", [0, 0, 1]), ("-", [0, 0, 2]), ("<<", [0, 0, 1]), (">>", [0, 0, 1]),
    ("&", [0, 0, 0]), ("^", [0, 0, 1]), ("|", [0, 0, 1])]),
  ("**", "~", [
    ("**", [0, 0, 0]), ("*", [0, 0, 0]), ("/", [0, 0, 2]), ("%", [0, 0, 1]), ("+", [0, 0, 1]), ("-", [0, 0, 1]), ("<<", [0, 0, 1]), (">>", [0, 0, 1]),
    ("&", [0, 0, 0]), ("^", [0, 0, 1]), ("|", [0, 0, 1])]),
  ("==", "not", [
    ("<", [9, 9, 10]), ("<=", [9, 9, 9]), (">", [9, 9, 9]), (">=", [9, 9, 10]), ("in", [9, 0, 11]), ("not in", [9, 0, 11]), ("and", [9, 0, 0]),
    ("&&", [9, 0, 0]), ("or", [9, 0, 1]), ("||", [9, 0, 1])]),
  ("!=", "not", [
    ("<", [10, 9, 10]), ("<=", [10, 9, 9]), (">", [10, 9, 9]), (">=", [10, 9, 10]), ("in", [9, 0, 13]), ("not in", [9, 0, 13]), ("and", [10, 0, 0]),
    ("&&", [10, 0, 0]), ("or", [10, 0, 1]), ("||", [10, 0, 1])]),
  ("<", "not", [
    ("==", [9, 9, 10]), ("!=", [9, 9, 9]), ("<", [9, 9, 9]), ("<=", [9, 9, 9]), (">", [10, 9, 9]), (">=", [9, 9, 10]), ("in", [9, 0, 13]),
    ("not in", [9, 0, 11]), ("and", [10, 0, 0]), ("&&", [10, 0, 0]), ("or", [9, 0, 1]), ("||", [9, 0, 1])]),
  ("<=", "not", [
    ("==", [10, 9, 10]), ("!=", [10, 9, 9]), ("<", [9, 9, 10]), ("<=", [9, 9, 9]), (">", [9, 9, 9]), (">=", [9, 9, 10]), ("in", [9, 0, 11]),
    ("not in", [9, 0, 11]), ("and", [9, 0, 0]), ("&&", [9, 0, 0]), ("or", [9, 0, 1]), ("||", [9, 0, 1])]),
  (">", "not", [
    ("==", [10, 9, 10]), ("!=", [10, 9, 9]), ("<", [10, 9, 9]), ("<=", [10, 9, 9]), (">=", [10, 9, 10]), ("in", [9, 0, 13]), ("not in", [9, 0, 13]),
    ("or", [10, 0, 1]), ("||", [10, 0, 1])]),
  (">=", "not", [
    ("==", [9, 9, 10]), ("!=", [9, 9, 9]), ("<", [9, 9, 9]), ("<=", [9, 9, 10]), (">", [9, 9, 9]), ("in", [9, 0, 11]), ("not in", [9, 0, 12]),
    ("and", [9, 0, 0]), ("&&", [9, 0, 0])]),
  ("==", "!", [
    ("<", [9, 9, 10]), ("<=", [9, 9, 9]), (">", [9, 9, 9]), (">=", [9, 9, 10]), ("in", [9, 0, 11]), ("not in", [9, 0, 11]), ("and", [9, 0, 0]),
    ("&&", [9, 0, 0]), ("or", [9, 0, 1]), ("||", [9, 0, 1])]),
  ("!=", "!", [
    ("<", [10, 9, 10]), ("<=", [10, 9, 9]), (">", [10, 9, 9]), (">=", [10, 9, 10]), ("in", [9, 0, 13]), ("not in", [9, 0, 13]), ("and", [10, 0, 0]),
    ("&&", [10, 0, 0]), ("or", [10, 0, 1]), ("||", [10, 0, 1])]),
  ("<", "!", [
    ("==", [9, 9, 10]), ("!=", [9, 9, 9]), ("<", [9, 9, 9]), ("<=", [9, 9, 9]), (">", [10, 9, 9]), (">=", [9, 9, 10]), ("in", [9, 0, 13]),
    ("not in", [9, 0, 11]), ("and", [10, 0, 0]), ("&&", [10, 0, 0]), ("or", [9, 0, 1]), ("||", [9, 0, 1])]),
  ("<=", "!", [
    ("==", [10, 9, 10]), ("!=", [10, 9, 9]), ("<", [9, 9, 10]), ("<=", [9, 9, 9]), (">", [9, 9, 9]), (">=", [9, 9, 10]), ("in", [9, 0, 11]),
    ("not in", [9, 0, 11]), ("and", [9, 0, 0]), ("&&", [9, 0, 0]), ("or", [9, 0, 1]), ("||", [9, 0, 1])]),
  (">", "!", [
    ("==", [10, 9, 10]), ("!=", [10, 9, 9]), ("<", [10, 9, 9]), ("<=", [10, 9, 9]), (">=", [10, 9, 10]), ("in", [9, 0, 13]), ("not in", [9, 0, 13]),
    ("or", [10, 0, 1]), ("||", [10, 0, 1])]),
  (">=", "!", [
    ("==", [9, 9, 10]), ("!=", [9, 9, 9]), ("<", [9, 9, 9]), ("<=", [9, 9, 10]), (">", [9, 9, 9]), ("in", [9, 0, 11]), ("not in", [9, 0, 12]),
    ("and", [9, 0, 0]), ("&&", [9, 0, 0])])]

/-- And where one of them stops with an error. -/
def thirdStops : List (String × String × List (String × List Nat × Nat)) := [
  ("**", "+", [
    ("==", [0, 0, 0], 1), ("!=", [0, 0, 0], 1), ("<", [0, 0, 0], 1), ("<=", [0, 0, 0], 1), (">", [0, 0, 0], 1), (">=", [0, 0, 0], 1), ("in", [0, 0, 11], 1),
    ("not in", [0, 0, 11], 1), ("and", [0, 0, 0], 1), ("&&", [0, 0, 0], 1), ("or", [0, 0, 0], 1), ("||", [0, 0, 0], 1)]),
  ("**", "-", [
    ("==", [0, 0, 0], 1), ("!=", [0, 0, 0], 1), ("<", [0, 0, 0], 1), ("<=", [0, 0, 0], 1), (">", [0, 0, 0], 1), (">=", [0, 0, 0], 1), ("in", [0, 0, 11], 1),
    ("not in", [0, 0, 11], 1), ("and", [0, 0, 0], 1), ("&&", [0, 0, 0], 1), ("or", [0, 0, 0], 1), ("||", [0, 0, 0], 1)]),
  ("**", "~", [
    ("==", [0, 0, 0], 1), ("!=", [0, 0, 0], 1), ("<", [0, 0, 0], 1), ("<=", [0, 0, 0], 1), (">", [0, 0, 0], 1), (">=", [0, 0, 0], 1), ("in", [0, 0, 11], 1),
    ("not in", [0, 0, 11], 1), ("and", [0, 0, 0], 1), ("&&", [0, 0, 0], 1), ("or", [0, 0, 0], 1), ("||", [0, 0, 0], 1)]),
  ("==", "not", [
    ("**", [9, 0, 0], 1), ("*", [9, 0, 0], 1), ("/", [9, 0, 1], 1), ("%", [9, 0, 1], 1), ("+", [9, 0, 0], 1), ("-", [9, 0, 0], 1), ("<<", [9, 0, 0], 1),
    (">>", [9, 0, 0], 1), ("&", [9, 0, 0], 1), ("^", [9, 0, 0], 1), ("|", [9, 0, 0], 1), ("==", [9, 0, 0], 1), ("!=", [9, 0, 0], 1)]),
  ("!=", "not", [
    ("**", [9, 0, 0], 1), ("*", [9, 0, 0], 1), ("/", [9, 0, 1], 1), ("%", [9, 0, 1], 1), ("+", [9, 0, 0], 1), ("-", [9, 0, 0], 1), ("<<", [9, 0, 0], 1),
    (">>", [9, 0, 0], 1), ("&", [9, 0, 0], 1), ("^", [9, 0, 0], 1), ("|", [9, 0, 0], 1), ("==", [9, 0, 0], 1), ("!=", [9, 0, 0], 1)]),
  ("<", "not", [
    ("**", [9, 0, 0], 1), ("*", [9, 0, 0], 1), ("/", [9, 0, 1], 1), ("%", [9, 0, 1], 1), ("+", [9, 0, 0], 1), ("-", [9, 0, 0], 1), ("<<", [9, 0, 0], 1),
    (">>", [9, 0, 0], 1), ("&", [9, 0, 0], 1), ("^", [9, 0, 0], 1), ("|", [9, 0, 0], 1)]),
  ("<=", "not", [
    ("**", [9, 0, 0], 1), ("*", [9, 0, 0], 1), ("/", [9, 0, 1], 1), ("%", [9, 0, 1], 1), ("+", [9, 0, 0], 1), ("-", [9, 0, 0], 1), ("<<", [9, 0, 0], 1),
    (">>", [9, 0, 0], 1), ("&", [9, 0, 0], 1), ("^", [9, 0, 0], 1), ("|", [9, 0, 0], 1)]),
  (">", "not", [
    ("**", [9, 0, 0], 1), ("*", [9, 0, 0], 1), ("/", [9, 0, 1], 1), ("%", [9, 0, 1], 1), ("+", [9, 0, 0], 1), ("-", [9, 0, 0], 1), ("<<", [9, 0, 0], 1),
    (">>", [9, 0, 0], 1), ("&", [9, 0, 0], 1), ("^", [9, 0, 0], 1), ("|", [9, 0, 0], 1), (">", [9, 0, 0], 1)]),
  (">=", "not", [
    ("**", [9, 0, 0], 1), ("*", [9, 0, 0], 1), ("/", [9, 0, 1], 1), ("%", [9, 0, 1], 1), ("+", [9, 0, 0], 1), ("-", [9, 0, 0], 1), ("<<", [9, 0, 0], 1),
    (">>", [9, 0, 0], 1), ("&", [9, 0, 0], 1), ("^", [9, 0, 0], 1), ("|", [9, 0, 0], 1), (">=", [9, 0, 0], 1)]),
  ("==", "!", [
    ("**", [9, 0, 0], 1), ("*", [9, 0, 0], 1), ("/", [9, 0, 1], 1), ("%", [9, 0, 1], 1), ("+", [9, 0, 0], 1), ("-", [9, 0, 0], 1), ("<<", [9, 0, 0], 1),
    (">>", [9, 0, 0], 1), ("&", [9, 0, 0], 1), ("^", [9, 0, 0], 1), ("|", [9, 0, 0], 1), ("==", [9, 0, 0], 1), ("!=", [9, 0, 0], 1)]),
  ("!=", "!", [
    ("**", [9, 0, 0], 1), ("*", [9, 0, 0], 1), ("/", [9, 0, 1], 1), ("%", [9, 0, 1], 1), ("+", [9, 0, 0], 1), ("-", [9, 0, 0], 1), ("<<", [9, 0, 0], 1),
    (">>", [9, 0, 0], 1), ("&", [9, 0, 0], 1), ("^", [9, 0, 0], 1), ("|", [9, 0, 0], 1), ("==", [9, 0, 0], 1), ("!=", [9, 0, 0], 1)]),
  ("<", "!", [
    ("**", [9, 0, 0], 1), ("*", [9, 0, 0], 1), ("/", [9, 0, 1], 1), ("%", [9, 0, 1], 1), ("+", [9, 0, 0], 1), ("-", [9, 0, 0], 1), ("<<", [9, 0, 0], 1),
    (">>", [9, 0, 0], 1), ("&", [9, 0, 0], 1), ("^", [9, 0, 0], 1), ("|", [9, 0, 0], 1)]),
  ("<=", "!", [
    ("**", [9, 0, 0], 1), ("*", [9, 0, 0], 1), ("/", [9, 0, 1], 1), ("%", [9, 0, 1], 1), ("+", [9, 0, 0], 1), ("-", [9, 0, 0], 1), ("<<", [9, 0, 0], 1),
    (">>", [9, 0, 0], 1), ("&", [9, 0, 0], 1), ("^", [9, 0, 0], 1), ("|", [9, 0, 0], 1)]),
  (">", "!", [
    ("**", [9, 0, 0], 1), ("*", [9, 0, 0], 1), ("/", [9, 0, 1], 1), ("%", [9, 0, 1], 1), ("+", [9, 0, 0], 1), ("-", [9, 0, 0], 1), ("<<", [9, 0, 0], 1),
    (">>", [9, 0, 0], 1), ("&", [9, 0, 0], 1), ("^", [9, 0, 0], 1), ("|", [9, 0, 0], 1), (">", [9, 0, 0], 1)]),
  (">=", "!", [
    ("**", [9, 0, 0], 1), ("*", [9, 0, 0], 1), ("/", [9, 0, 1], 1), ("%", [9, 0, 1], 1), ("+", [9, 0, 0], 1), ("-", [9, 0, 0], 1), ("<<", [9, 0, 0], 1),
    (">>", [9, 0, 0], 1), ("&", [9, 0, 0], 1), ("^", [9, 0, 0], 1), ("|", [9, 0, 0], 1), (">=", [9, 0, 0], 1)])]

/-! ## The ranks that the answers show -/

/-- The smaller one binds tighter. A sign that stands both between two values and before one has two. -/
def Op.rank : Op → Nat
  | .is _ | .isNot _ => 3
  | .before sign => if sign = "not" ∨ sign = "!" then 14 else 5
  | .if_ | .else_ => 17
  | .as _ => 18
  | .between sign =>
    if sign = "**" then 4 else if sign ∈ ["*", "/", "%"] then 6 else if sign ∈ ["+", "-"] then 7 else if sign ∈ ["<<", ">>"] then 8
    else if sign = "&" then 9 else if sign = "^" then 10 else if sign = "|" then 11 else if sign ∈ ["in", "not in"] then 13
    else if sign ∈ ["and", "&&"] then 15 else if sign ∈ ["or", "||"] then 16 else 12

/-- Of two with the same rank the first one is applied first, but for `a if b else c if d else e`. -/
def firstFirst (first second : Op) : Bool :=
  first.rank < second.rank || (first.rank == second.rank && first != .else_)

def besideAnswer (row : Beside) : String :=
  String.join (row.2.map fun (second, _) => if firstFirst row.1 second then "1" else "2")

/-- The script about a first operator and each second one. -/
def besideScript (row : Beside) : String :=
  whichScript (row.2.map fun (second, values) => lineOf (groupings row.1 second) values)

asked EachTwo : (row ∈ beside.zipIdx) (.script (20000 + row.2) (besideScript row.1)) => besideAnswer row.1
/-- The first operator and the values of each second one. -/
def Stops.beside (row : Stops) : Beside := (row.1, row.2.map fun (second, values, _) => (second, values))

asked EachTwoStops : (row ∈ besideStops.zipIdx) (.script (20050 + row.2) (besideScript row.1.beside)) =>
  besideAnswer row.1.beside saying stops (row.1.2.map (·.2.2))

/-- The signs that make a number of what stands behind `in`, so that no order gives a value. -/
def beforeIn : List String := ["**", "*", "/", "-", "<<", ">>", "&", "^", "|"]

/-- What the sign was applied to stands in the error: the array, and not what `in` gives. -/
asked InBefore : (c ∈ (["in", "not in"].flatMap fun word => beforeIn.map (word, ·)).zipIdx)
  (.script (20100 + c.2) ("static func f(): return (func(a, b, c): return a " ++ c.1.1 ++ " b " ++ c.1.2 ++ " c).call(1, [1], 2)\n")) =>
  "fails" saying "1: Invalid operands 'Array' and 'int' in operator '" ++ c.1.2 ++ "'."

def beforeIs : List String := ["+", "-", "~"]

/-- The sign is applied to what `is` gives. With parentheses around it and the value the answer is `true`. -/
asked PrefixBeforeIs : (c ∈ (beforeIs.flatMap fun sign => ["is", "is not"].map (sign, ·)).zipIdx)
  (.script (20120 + c.2) ("static func f(): return (func(a): return " ++ c.1.1 ++ " a " ++ c.1.2 ++ " int).call(1)\n")) =>
  "refused" saying "1: Parse Error: Invalid operand of type \"bool\" for unary operator"

/-- What stands behind `before` belongs to it as far as it binds as tight, whatever the operator before it is. -/
def thirdAnswer (row : String × String × List (String × List Nat)) : String :=
  String.join (row.2.2.map fun (second, _) => if (Op.between second).rank ≤ (Op.before row.2.1).rank then "2" else "1")

def thirdScript (row : String × String × List (String × List Nat)) : String :=
  whichScript (row.2.2.map fun (second, values) =>
    lineOf (prefixed row.1 row.2.1 second ((Op.between row.1).rank ≤ (Op.between second).rank)) values)

/-- An operator that binds looser than the one before it, at the begin of an operand of that one. -/
asked InOperand : (row ∈ third.zipIdx) (.script (20130 + row.2) (thirdScript row.1)) => thirdAnswer row.1
asked InOperandStops : (row ∈ thirdStops.zipIdx) (.script (20200 + row.2) (thirdScript (row.1.1, row.1.2.1, row.1.2.2.map fun (second, values, _) => (second, values)))) =>
  thirdAnswer (row.1.1, row.1.2.1, row.1.2.2.map fun (second, values, _) => (second, values)) saying stops (row.1.2.2.map (·.2.2))

/-! ## Forms beside the table -/

/-- Operators before a value, one after the other. -/
asked PrefixPrefix : "static func f(): return [- -2, ~-2, -~2, -+2, !!true, not not true, not !true, !not true]\n" => "[2, 1, 3, -2, true, true, true, true]"
/-- The condition of `a if c else b` takes no `as`. -/
asked ConditionNoAs : "static func f(): return 1 if true as bool else 2\n" => "refused" saying "1: Parse Error: Expected \"else\" after ternary operator condition."
/-- Neither does the last part: the `as` takes the whole. -/
asked LastNoAs : "static func f(): return [1 if true else 0 as bool, 1 if true else (0 as bool), 1 if (true as bool) else 2]\n" => "[true, 1, 1]"
/-- What `as` gives can be the value of `a if c else b`. -/
asked CastThenChoice : "static func f(): return 1 as bool if true else 2\n" => "true"
asked CastThenCast : "static func f(): return 5 as float as int\n" => "5"
asked CastThenIs : "static func f(): return 5 as float is float\n" => "true"
asked CastThenOperator : "static func f():\n\tvar n = null\n\treturn [5 as int + 1, 5 as int == 5, n as Node == null]\n" => "[6, true, true]"
asked ChoiceInCondition : "static func f(): return 1 if true if false else true else 2\n" => "1"
asked ChoiceFromRight : "static func f(): return [1 if true else 2 if false else 3, (1 if true else 2) if false else 3]\n" => "[1, 3]"

/-- A minus that touches a digit is a part of the number, but not behind a value. -/
asked MinusOfNumber : "static func f(): return [-2 ** 2, - 2 ** 2, -0x2 ** 2, 2.0 ** -1 ** 2, 1 -2 ** 2]\n" => "[4, -4, 4, 0.25, -3]"
/-- Nor before a point. -/
asked MinusOfPoint : "static func f(): return [-.5 ** 2, -0.5 ** 2]\n" => "[-0.25, 0.25]"
asked MinusOfVariable : "static func f():\n\tvar x := 2\n\tvar y := 1\n\treturn [-x ** 2, 2.0 ** -y ** 2]\n" => "[-4, 0.5]"
/-- It is so before every operator that binds tighter. -/
asked MinusIs : (c ∈ [("static func f(): return -1 is int\n", "true", ""),
  ("static func f(): return - 1 is int\n", "refused", "1: Parse Error: Invalid operand of type \"bool\" for unary operator \"unary-\".")].zipIdx)
    (.script (20300 + c.2) c.1.1) => c.1.2.1 saying c.1.2.2
/-- Behind these words Godot does not expect a value, though they are one here. -/
asked MinusBehindWord : (c ∈ [("static func f():\n\tvar when = 1\n\treturn when-2\n",
  "3: Parse Error: Expected end of statement after return statement, found \"Literal\" instead."),
  ("static func f():\n\tvar match = 1\n\treturn match-2\n", "3: Parse Error: Expected end of statement after return statement, found \"Literal\" instead."),
  ("static func f(): return {'if': 4}.if-2\n", "1: Parse Error: Expected end of statement after return statement, found \"Literal\" instead.")].zipIdx)
    (.script (20302 + c.2) c.1.1) => "refused" saying c.1.2
/-- With a blank behind the minus, and behind other names. -/
asked MinusBehindName : "static func f():\n\tvar when = 1\n\tvar get = 1\n\treturn [when - 2, get-2, {'if': 4}.if - 2, {'x': 4}.x-2]\n" => "[-1, -1, 2, 2]"
asked PowerFromLeft : "static func f(): return [2 ** 3 ** 2, (2 ** 3) ** 2, 2 ** (3 ** 2)]\n" => "[64, 64, 512]"

/-- A script that waits for what `code` gives, says how much of it was there before the signal, and what came out. -/
def waits (code : String) : String :=
  "signal s(x: int)\nvar out = []\nfunc me(): return self\nfunc all(): return [s]\nfunc g(): out.append(" ++ code ++ ")\nstatic func f():\n\tvar o := new()\n\to.g()\n" ++
  "\tvar before = o.out.size()\n\to.s.emit(3)\n\treturn [before, o.out.map(func(v): return v if v is int else type_string(typeof(v)))]\n"
/-- It waits for what the names, calls and brackets behind it give. -/
asked AwaitTakesLinks : (c ∈ ["await s", "await self.s", "await me().s", "await all()[0]",
  "await me().all()[0]"].zipIdx) (.script (20305 + c.2) (waits c.1)) => "[0, [3]]"
/-- With parentheses there is nothing to wait for. -/
asked AwaitGrouped : (c ∈ ["(await self).s", "(await all())[0]"].zipIdx) (.script (20310 + c.2) (waits c.1)) => "[1, [\"Signal\"]]"
/-- All other operators come behind it. -/
asked AwaitOther : (c ∈ [("await s ** 2", "[0, [9]]"), ("(await s) ** 2", "[0, [9]]"), ("-await s", "[0, [-3]]"), ("await s + 1", "[0, [4]]"),
  ("await await s", "[0, [3]]"), ("not await s", "[0, [\"bool\"]]"), ("await not s", "[1, [\"bool\"]]")].zipIdx) (.script (20312 + c.2) (waits c.1.1)) => c.1.2
asked AwaitPower : "signal s\nfunc g(): return await (s ** 2)\n" => "refused" saying "2: Parse Error: Invalid operands \"Signal\" and \"int\" for \"**\" operator."
/-- What is not a signal or a coroutine is there at once. -/
asked AwaitValue : "static func f(): return [await 2 ** 2, await not false, await 1]\n" => "[4, true, 1]"

/-- What follows a type is read as a part of it. -/
asked TypeTakesPoint : (c ∈ ["static func f(): return 1 as int.x\n",
  "static func f(): return 1 is int.x\n"].zipIdx) (.script (20319 + c.2) c.1) => "refused" saying "1: Parse Error: Name \"x\" is not a nested type of \"int\"."
asked CastNotCalled : (c ∈ ["static func f(): return 1 as int()\n",
  "static func f(): return 1 is int()\n"].zipIdx) (.script (20321 + c.2) c.1)
    => "refused" saying "1: Parse Error: Cannot call on an expression. Use \".call()\" if it's a Callable."
/-- But not behind the brackets of a container. -/
asked CastContainer : "static func f(): return [1, 2] as Array[int].size()\n" => "2"

end Basis.Order
